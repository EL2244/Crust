//! Merge circuits for the skew system and the control, laid out as in the base system.
use crate::{accumulate as skew, prove::*, verify::verify_in, Front};
use prover::{circuit::*, field::*, hash::*, recursion::*, verify::*};

pub struct System {
    pub fe: Front,
    pub r: Registry,
}
/// What a dishonest merger does, for tests.
#[derive(Default, Clone, Copy)]
pub struct Forge {
    /// a hint for the first child, and the output value solved from the check
    pub hint: Option<F>,
    pub solve: bool,
    /// wrong copies of the powers of gamma, and wrong roots in the down rounds
    pub power: bool,
    pub root: bool,
    /// the height, and the key in the children's headers
    pub height: Option<u64>,
    pub key: Option<Dg>,
    /// proves an invalid witness
    pub insist: bool,
}

impl System {
    pub fn acc_len(&self, d: Dims) -> usize {
        if self.fe == Front::Skew { skew::len(d) } else { d.len() }
    }
    /// Blocks kept for the part of a circuit that its children's verifiers share.
    fn shared_blocks(&self, k: usize) -> usize {
        3 * k + if self.fe == Front::Skew { 128 } else { 96 }
    }

    fn build(&self, c: &mut Cx, live: bool, id: usize, ch: &[&Agg], fg: Forge) -> Agg {
        let (r, fe) = (&self.r, self.fe);
        let (nd, dm) = r.node[id].clone().unwrap();
        let cd = r.node[nd.child].as_ref().map(|x| x.1);
        assert_eq!(ch.len(), nd.k);
        if nd.k > 1 && nd.k.is_power_of_two() {
            c.parallel(self.shared_blocks(nd.k), nd.k);
        }
        let key = c.digest(&r.key);
        let (mut sk, mut cl, mut bind, mut st, mut kinds) = (vec![], vec![], vec![], vec![], Kv::default());
        let ht = if cd.is_some() {
            c.word(fg.height.unwrap_or(1 + ch.iter().map(|a| a.height).max().unwrap()))
        } else {
            c.ck(1)
        };
        for (copy, a) in ch.iter().enumerate() {
            c.copy(copy, |c| {
                c.ok &= a.id == nd.child || (nd.two && a.id == nd.child + 1);
                let b = if nd.two { c.bit(a.id & 1 == 1) } else { Kv::default() };
                kinds.acc_bit(&b, 1 << copy);
                let ci = r.c[a.id].as_ref().unwrap();
                let hint = fg.hint.filter(|_| copy == 0);
                let k = if let Some(d) = cd {
                    let mut h = header(a.acc.len());
                    let w = h.fresh(c, &[&fg.key.unwrap_or(r.key)[..], &a.stmt, &a.acc].concat());
                    for i in 0..4 {
                        c.eqk(&w[i], &key[i]);
                    }
                    let p: Vec<Fv> = w[8..].chunks(3).map(Fv::pack).collect();
                    let hc = c.word(a.height);
                    let l = c.less(&[hc.clone()], &[ht.clone()]);
                    let one = c.ck(1);
                    c.eqk(&l, &one);
                    st.extend_from_slice(&w[4..8]);
                    if fe == Front::Skew {
                        sk.push(skew::Claim::acc(&p, d, copy));
                    } else {
                        let (ng, o) = (d.ng, d.ng + d.nb + 8);
                        cl.push(Cl {
                            row: Row::Eq(p[..ng].to_vec()),
                            sel: Sel::Eq(p[o..o + 5 + d.ib].to_vec()),
                            blk: p[ng..ng + d.nb].to_vec(),
                            word: p[ng + d.nb..o].to_vec(),
                            v: p[o + 5 + d.ib].clone(),
                            mv: vec![],
                            copy,
                        });
                    }
                    let x = [
                        h.st[0].clone(),
                        h.st[1].clone(),
                        h.st[2].clone(),
                        h.st[3].clone(),
                        b.xor(&c.ck(nd.child as u64)),
                        hc,
                        Kv::default(),
                    ];
                    verify_in(fe, c, ci, key.clone(), &x, &a.proof, hint)
                } else {
                    let d = c.digest(&a.stmt);
                    let vk = |i: usize| fe.key(&r.c[i].as_ref().unwrap().vk);
                    let mut k = c.cd(&vk(nd.child));
                    if nd.two {
                        for i in 0..4 {
                            k[i].acc_bit(&b, vk(nd.child)[i] ^ vk(nd.child + 1)[i]);
                        }
                    }
                    st.extend(d.clone());
                    verify_in(
                        fe,
                        c,
                        ci,
                        k,
                        &std::array::from_fn(|i| if i < 4 { d[i].clone() } else { Kv::default() }),
                        &a.proof,
                        hint,
                    )
                };
                let idb: Vec<Fv> = (0..dm.ib)
                    .map(|i| if i == 0 && nd.two { b.f().clone() } else { c.cf(F::k((nd.child >> i & 1) as u64)) })
                    .collect();
                let nu = ci.sh.nb;
                let (xb, xq, cw, cb) =
                    (k.xi[..nu].to_vec(), k.xi[nu + 6..nu + 8].to_vec(), k.col[..8].to_vec(), k.col[8..].to_vec());
                bind.extend(k.st);
                if let Some((rl, v1, mv)) = k.lin {
                    bind.extend(v1.clone());
                    bind.extend(k.v.clone());
                    cl.push(Cl {
                        row: Row::Eq([&k.xi[nu + 6..], &k.xi[nu..nu + 6]].concat()),
                        sel: Sel::Tab(k.sel.to_vec(), vec![]),
                        blk: rl[8..].to_vec(),
                        word: rl[..8].to_vec(),
                        v: Fv::pack(&v1),
                        mv: vec![(0, mv)],
                        copy,
                    });
                    cl.push(Cl {
                        row: Row::Eq([xq, xb].concat()),
                        sel: Sel::Tab(k.coef, idb),
                        blk: cb,
                        word: cw,
                        v: Fv::pack(&k.v),
                        mv: vec![(a.id, k.glue)],
                        copy,
                    });
                } else {
                    bind.extend(k.v.clone());
                    bind.push(Kv::default());
                    sk.push(skew::Claim {
                        kind: skew::Kind::Hint {
                            zone: ci.sh.zk.then_some(ci.sh.k0()),
                            sel: k.sel,
                            xq,
                            coef: k.coef,
                            id: idb,
                            glue: k.glue,
                            m_hat: k.m_hat,
                        },
                        xb,
                        xiw: k.xi[nu..].to_vec(),
                        lam: k.lam,
                        cb,
                        cw,
                        y: Fv::pack(&k.v),
                        copy,
                    });
                }
            });
        }
        let mut tr = Tr::new(key.clone(), T_ACC, (id as u64) << 32);
        tr.wired(c, &bind);
        let acc = if fe == Front::Skew {
            skew::accumulate(c, live.then_some(r), dm, &mut tr, &sk, fg)
        } else {
            accumulate(c, live.then_some(r), dm, &mut tr, &cl)
        };
        // the statement chain, from the zero key over the children's statements and the word of their kind bits
        st.push(kinds);
        let mut cur = vec![Kv::default(); 4];
        for (i, ch) in st.chunks(8).enumerate() {
            cur.extend_from_slice(ch);
            cur = c.hw(tweak(T_ROOT, 15, id as u64, i as u64), &cur).to_vec();
        }
        let mut h = header(acc.len());
        h.wired(c, &[key.to_vec(), cur.clone(), acc.clone()].concat());
        for i in 0..4 {
            c.public(1 + i, &h.st[i]);
        }
        let k = c.ck(id as u64);
        c.public(5, &k);
        c.public(6, &ht);
        c.public(7, &Kv::default());
        Agg {
            proof: vec![],
            stmt: std::array::from_fn(|i| cur[i].v()),
            acc: acc.iter().map(|x| x.v()).collect(),
            id,
            height: ht.v(),
        }
    }

    /// Wallet circuits and merge circuits by id, from 1.
    pub fn new(fe: Front, wallets: Vec<(usize, Circuit)>, nodes: Vec<(usize, Node)>) -> System {
        let mut s = System {
            fe,
            r: Registry { c: vec![None; 16], node: vec![None; 16], key: [0; 4], n: vec![Count::default(); 16] },
        };
        for (i, c) in wallets {
            assert!(i > 0 && s.r.c[i].is_none());
            s.r.c[i] = Some(c);
        }
        for (i, n) in &nodes {
            assert!(*i > 0 && s.r.c[*i].is_none() && n.child > 0 && n.k <= 64 && !n.sh.zk);
            s.r.c[*i] = Some(Circuit::empty(&n.sh));
        }
        for (i, n) in &nodes {
            let nb = s.r.c[..1 << n.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap();
            s.r.node[*i] = Some((n.clone(), Dims { ng: (nb + 2).max(14), ib: n.ib, nb }));
        }
        for (i, n) in &nodes {
            let cd = s.r.node[n.child].as_ref().map(|x| x.1);
            assert!(n.child + (n.two as usize) < 1 << n.ib && cd.map_or(0, |d| d.ib) <= n.ib);
            if n.two {
                assert!(
                    n.child % 2 == 0
                        && s.r.c[n.child].as_ref().unwrap().sh == s.r.c[n.child + 1].as_ref().unwrap().sh
                        && cd == s.r.node[n.child + 1].as_ref().map(|x| x.1)
                );
            }
            let d = Agg {
                proof: vec![],
                stmt: [0; 4],
                acc: vec![0; 3 * cd.map_or(0, |d| s.acc_len(d))],
                id: n.child,
                height: 0,
            };
            let mut c = Cx::new(Mode::Setup, &n.sh);
            s.build(&mut c, false, *i, &vec![&d; n.k], Forge::default());
            s.r.n[*i] = c.n.clone();
            s.r.c[*i] = c.finish().1;
        }
        for a in s.r.c.iter().flatten() {
            for b in s.r.c.iter().flatten() {
                assert!(a.sh == b.sh || a.sh.sid() != b.sh.sid(), "shape id clash");
            }
        }
        let mut key = [0; 4];
        for (i, c) in s.r.c.iter().enumerate() {
            if let Some(c) = c {
                key = h3(tweak(T_SETUP, 14, 0, i as u64), &key, &c.vk, &[0; 4]);
            }
        }
        s.r.key = fe.key(&key);
        s
    }

    pub fn merge(&self, id: usize, ch: &[&Agg], fg: Forge, tr: &mut Trace) -> Option<Agg> {
        self.merge_under(&self.r.key, id, ch, fg, tr)
    }
    /// As merge, with the proof's transcript started from the given key. For tests.
    pub fn merge_under(&self, key: &Dg, id: usize, ch: &[&Agg], fg: Forge, tr: &mut Trace) -> Option<Agg> {
        let (r, t) = (&self.r, std::time::Instant::now());
        let ci = r.c.get(id)?.as_ref()?;
        let nd = &r.node[id].as_ref()?.0;
        if ch.len() != nd.k
            || ch.iter().any(|a| {
                a.id | nd.two as usize != nd.child | nd.two as usize
                    || a.acc.len() != r.node[nd.child].as_ref().map_or(0, |x| 3 * self.acc_len(x.1))
            })
        {
            return None;
        }
        let mut c = Cx::new(Mode::Witness, &ci.sh);
        let mut a = self.build(&mut c, true, id, ch, fg);
        tr.laps.push(("witness", t.elapsed().as_secs_f64()));
        a.proof = if fg.insist { prove_unchecked } else { prove }(self.fe, ci, key, c.finish().0, &[0; 4], tr)?;
        Some(a)
    }

    /// (V accepts the proof, the accumulator is true)
    pub fn verify_parts(&self, a: &Agg, max_height: u64) -> (bool, bool) {
        let r = &self.r;
        let Some(Some((_, d))) = r.node.get(a.id) else { return (false, false) };
        if a.height > max_height || a.acc.len() != 3 * self.acc_len(*d) {
            return (false, false);
        }
        let mut c = Cx::native();
        let key = c.cd(&r.key);
        let mut h = header(a.acc.len());
        h.fresh(&mut c, &[&r.key[..], &a.stmt, &a.acc].concat());
        let x = std::array::from_fn(|i| if i < 4 { h.st[i].clone() } else { c.ck([a.id as u64, a.height, 0][i - 4]) });
        verify_in(self.fe, &mut c, r.c[a.id].as_ref().unwrap(), key, &x, &a.proof, None);
        (c.ok, if self.fe == Front::Skew { skew::decide(r, *d, &a.acc) } else { decide(r, *d, &a.acc) })
    }
    pub fn verify(&self, a: &Agg, max_height: u64) -> bool {
        self.verify_parts(a, max_height) == (true, true)
    }
}
