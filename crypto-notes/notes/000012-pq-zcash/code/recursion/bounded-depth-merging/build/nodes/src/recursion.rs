//! The proof system: proofs, deferred matrix claims folded in circuit; hiding shapes pad the fold's challenges.
use crate::base::A::{N, W};
use crate::*;
use prover::field::*;
use prover::hash::*;
use prover::prove::*;
use prover::verify::*;
use rayon::prelude::*;
use std::sync::OnceLock;
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Dims {
    pub ng: usize,
    pub ib: usize,
    pub nb: usize,
}
impl Dims {
    pub fn pt(&self) -> usize {
        self.ng + 5 + self.ib + self.nb + 8
    }
    pub fn len(&self) -> usize {
        self.pt() + 1
    }
}
pub const IDS: usize = 256;
pub struct Registry {
    pub cfg: Cfg,
    pub c: Vec<Option<Circuit>>,
    pub dm: Vec<Option<Dims>>,
    pub ch: Vec<Vec<Vec<usize>>>,
    pub len: Vec<usize>,
    pub key: Dg,
    pub n: Vec<Count>,
    /// where the words of the compiled constraints come from; advice for Lean's check (parts, recursion)
    plan: Vec<Option<fill::Plan>>,
    pub advice: Vec<[Vec<u64>; 2]>,
    /// per format a true accumulator at a dense point, fixed at set-up
    canary: Vec<(Dims, Vec<u64>)>,
}
include!("fold.rs");
fn header(c: &mut Cx, a: &[A]) -> (Vec<Kv>, Dv) {
    let k = c.cd(&kdom("agg"));
    c.kh7(1, &k, ins(a))
}
fn h7(c: &mut Cx, cl: u64, d: &'static str, a: &[A]) -> (Vec<Kv>, Dv) {
    let k = c.cd(&kdom(d));
    c.kh7(cl, &k, ins(a))
}
fn ge(c: &mut Cx, x: &Kv, y: &Kv) {
    let l = c.less(&[x.clone()], &[y.clone()]);
    c.eqk(&l, &Kv::default());
}
pub fn src() -> Dg {
    static B: OnceLock<Dg> = OnceLock::new();
    *B.get_or_init(|| hb("node.build", &std::fs::read("/proc/self/exe").expect("image")))
}
/// words of fold coins: pads, T (11), shift (4), salt (8)
pub fn coins(dm: Dims) -> usize {
    3 * dm.pt() + 23
}
/// Commits to the pads: d = KH(KH(p) + k + T s, s); returns the pad wires and (T, k, d).
fn pads(c: &mut Cx, z: &[u64]) -> (Vec<Kv>, Vec<Kv>) {
    let (p, z) = z.split_at(z.len() - 23);
    let (pw, a) = h7(c, 2, "fp", &[N(p)]);
    let t: Vec<Kv> = z[..15].iter().map(|x| c.word(*x)).collect();
    let s = &z[15..];
    let a0 = val(&a);
    let y: Vec<u64> = (0..4).map(|q| (0..8).fold(a0[q] ^ z[11 + q], |u, k| u ^ kmul(z[q + k], s[k]))).collect();
    let (w, d) = h7(c, 3, "fc", &[N(&y), N(s)]);
    chk(c, "pad.tie", |c| {
        for q in 0..4 {
            let g: Vec<_> = (0..8).map(|k| (t[q + k].f(), w[4 + k].f())).collect();
            c.dot_is(&g, w[q].xor(&a[q]).xor(&t[11 + q]).f());
        }
    });
    (pw, [t, d.to_vec()].concat())
}
impl Registry {
    /// root: the value to publish, tied to the app's output at the end (the app comes last, so the rest is common to all ids of a geometry)
    pub fn build(&self, c: &mut Cx, live: bool, s: &Spec, rank: u64, ch: &[&Obj], w: &Wit, o: &Opt, root: &Dg, z: &[u64]) -> Obj {
        self.build2(c, live, s, rank, ch, w, o, root, z).0
    }
    fn build2(
        &self,
        c: &mut Cx,
        live: bool,
        s: &Spec,
        rank: u64,
        ch: &[&Obj],
        w: &Wit,
        o: &Opt,
        root: &Dg,
        z: &[u64],
    ) -> (Obj, Option<(fill::Plan, [Vec<u64>; 2])>) {
        let (r, id) = (self, s.id);
        let (dm, zk) = (r.dm[id].unwrap(), r.c[id].as_ref().unwrap().sh.zk);
        assert_eq!(ch.len(), s.ch.len());
        if let (Some((tb, k)), true) = (s.par, c.mode != Mode::Native) {
            c.parallel(tb, k);
        }
        let key = c.digest(&r.key);
        let (mut cl, mut bind, mut st) = (vec![], vec![], vec![]);
        let ht = c.word(rank);
        let (k, one) = (c.word(id as u64), c.ck(1));
        let kc = c.ck(id as u64);
        c.eqk(&k, &kc);
        chk(c, "node.rank.range", |c| {
            let (a, b) = (c.ck(s.rank.0), c.ck(s.rank.1));
            ge(c, &ht, &a);
            ge(c, &b, &ht);
        });
        for (slot, a) in ch.iter().enumerate() {
            let copy = s.par.map_or(slot, |p| slot % p.1);
            c.copy(copy, |c| {
                let (ci, pk) = (r.c[a.id].as_ref().unwrap(), &r.ch[id][slot]);
                let cd = r.dm[pk[0]].unwrap();
                let Dims { ng, ib, nb } = cd;
                let s: Vec<Kv> = if pk.len() == 1 {
                    vec![one.clone()]
                } else {
                    let mut run = Kv::default(); // after the first nonzero word all are zero, and the sum is 1
                    let s = pk
                        .iter()
                        .enumerate()
                        .map(|(j, i)| {
                            let b = c.word((*i == a.id) as u64);
                            if j > 0 {
                                chk(c, "node.pick.one", |c| c.enforce(run.f(), b.f(), &Fv::default()));
                            }
                            run = run.xor(&b);
                            b
                        })
                        .collect();
                    chk(c, "node.pick.some", |c| c.eqk(&run, &one));
                    s
                };
                let mix = |f: &dyn Fn(usize) -> u64| {
                    let mut o = Kv::default();
                    for (b, i) in s.iter().zip(pk) {
                        o.acc_bit(b, f(*i));
                    }
                    o
                };
                let (cid, hc) = (mix(&|i| i as u64), c.word(a.rank));
                // the child's own circuit bounds its rank to its band
                if let Some(t) = r.cfg.by_id(id).filter(|t| t.name == "seal") {
                    let k = c.ck(t.rank.0 - 1);
                    chk(c, "node.rank.top", |c| c.eqk(&hc, &k));
                }
                chk(c, "node.rank.less", |c| {
                    let l = c.less(&[hc.clone()], &[ht.clone()]);
                    c.eqk(&l, &one);
                });
                let (w, h) = header(c, &[W(&[cid.clone(), hc.clone()]), N(&r.key), N(&a.root), N(&a.acc)]);
                chk(c, "node.key", |c| {
                    for i in 0..4 {
                        c.eqk(&w[2 + i], &key[i]);
                    }
                });
                let w = &w[6..];
                let p: Vec<Fv> = w[4..].chunks(3).map(Fv::pack).collect();
                let q = ng + nb + 8;
                st.push(dv(w));
                cl.push(Cl {
                    row: Row::Eq(p[..ng].to_vec()),
                    sel: Sel::Eq(p[q..q + 5 + ib].to_vec()),
                    blk: p[ng..ng + nb].to_vec(),
                    word: p[ng + nb..q].to_vec(),
                    v: p[cd.pt()].clone(),
                    mv: vec![],
                    copy,
                });
                let was = std::mem::replace(&mut c.ok, true);
                let k = verify_in(
                    c,
                    ci,
                    key.clone(),
                    &[h[0].clone(), h[1].clone(), h[2].clone(), h[3].clone(), cid.clone(), hc.clone(), Kv::default()],
                    &a.proof,
                );
                c.ok = was & need("node.child", c.ok);
                let idb: Vec<Fv> = (0..dm.ib).map(|b| mix(&|i| (i >> b & 1) as u64).f().clone()).collect();
                let [m1, m2] = k.mv;
                bind.extend(h.clone());
                bind.push(cid.xor(&hc.scale(256)));
                bind.extend(k.v1.clone());
                bind.extend(k.v2.clone());
                bind.extend(k.raw);
                bind.resize(bind.len().next_multiple_of(4), Kv::default());
                cl.push(Cl {
                    row: if ci.sh.wide() { Row::Eq(k.xw) } else { Row::Skip(k.xw, k.z, k.s6) },
                    sel: Sel::Tab(
                        [
                            vec![Fv::default(); 3 * ci.sh.wide() as usize],
                            vec![k.alpha[0].clone(), k.alpha[1].clone(), c.cf(F::ONE)],
                        ]
                        .concat(),
                        vec![],
                    ),
                    blk: k.s,
                    word: k.rl,
                    v: Fv::pack(&k.v1),
                    mv: vec![(0, m1)],
                    copy,
                });
                cl.push(Cl {
                    row: Row::Eq(k.xg),
                    sel: Sel::Tab(k.coef, idb),
                    blk: k.rw[8..].to_vec(),
                    word: k.rw[..8].to_vec(),
                    v: Fv::pack(&k.v2),
                    mv: vec![(a.id, m2.id(a.id))],
                    copy,
                });
            });
        }
        let acc: Vec<Kv> = if ch.is_empty() {
            let o = |n: usize| vec![F::ZERO; n];
            let y = prover::fast::Pv::at(&o(14), &o(8), &o(6)).all(&[None], &o(5)).val().0;
            (0..3 * dm.pt()).map(|_| Kv::default()).chain(y.into_iter().map(|x| c.ck(x))).collect()
        } else {
            let mut tr = Tr::with_rank(c, key.clone(), T_ACC, 0, &ht.xor(&k.scale(1 << 20)), &ht, (id as u64) << 32, 6);
            let mut pw = vec![];
            if zk {
                let (p, b) = pads(c, z);
                pw = p;
                if on("pad.bind") {
                    bind.extend_from_slice(&b[15..]);
                    bind.extend_from_slice(&b[..15]);
                }
            }
            tr.wired(c, &bind);
            accumulate(c, live.then_some(r), dm, &mut tr, &cl, &pw)
        };
        let (hw, h) = header(c, &[W(&[k.clone(), ht.clone()]), W(&key), N(root), W(&acc)]);
        let ov = dv(&hw[6..]);
        for i in 0..4 {
            c.public(1 + i, &h[i]);
        }
        c.public(5, &k);
        c.public(6, &ht);
        c.public(7, &Kv::default());
        let dw = if zk {
            let d = c.digest(&w.w.out);
            td_in(c, &r.cfg.td, &d, &ov, o.sim);
            d
        } else {
            ov
        };
        let (zone, mut made) = (c.one() & !255, None);
        if s.app.is_empty() {
            chk(c, "node.root", |c| c.eqd(&st[0], &dw));
        }
        if c.mode == Mode::Setup {
            let t: Vec<u64> = c
                .taken
                .iter()
                .enumerate()
                .flat_map(|(i, l)| {
                    [l.len() as u64].into_iter().chain(l.iter().map(move |x| (x - if i == 0 { zone } else { zone >> 8 }) as u64))
                })
                .collect();
            let ports: Vec<u32> = [&dw].into_iter().chain(&st).flatten().map(|k| k.column() - zone).collect();
            let x = compile::compile(&mut compile::Target::new(c), &s.app, &ports);
            made = Some((fill::Plan::new(&x, (u32::MAX, 1)), [advice::write(&s.app, &x, (u32::MAX, 1)), t]));
        }
        if c.mode == Mode::Witness {
            let _ = r.plan[id].as_ref().unwrap().fill(&s.app, w, &mut |i, v| c.set(i + zone, v));
            chk(c, "node.app", |c| c.complete(r.c[id].as_ref().unwrap()));
        }
        (Obj { id, rank, root: *root, acc: acc.iter().map(|x| x.v()).collect(), proof: vec![] }, made)
    }
    pub fn new(cfg: Cfg) -> Registry {
        let mut r = Registry {
            c: vec![None; IDS],
            dm: vec![None; IDS],
            ch: vec![vec![]; IDS],
            len: vec![0; IDS],
            key: Z,
            n: vec![Count::default(); IDS],
            plan: (0..IDS).map(|_| None).collect(),
            advice: vec![Default::default(); IDS],
            canary: vec![],
            cfg: cfg.clone(),
        };
        for s in &cfg.specs {
            assert!(s.id > 0 && r.c[s.id].is_none() && s.rank.1 < 255 && (1..=8).contains(&s.ib) && cfg.get(s.name).id == s.id);
            let ci = Circuit::empty(&Shape::parse(&s.shape));
            assert!(ci.sh.dom > 0 && (!ci.sh.zk || ci.sh.lv[0].t < 64));
            let mut c = Cx::native();
            verify_in(&mut c, &ci, Default::default(), &Default::default(), &[]);
            r.len[s.id] = c.n.read;
            r.c[s.id] = Some(ci);
            r.ch[s.id] = s.ch.iter().map(|v| v.iter().map(|n| cfg.get(n).id).collect()).collect();
        }
        for s in &cfg.specs {
            let nb = r.c[..1 << s.ib].iter().flatten().map(|c| c.sh.nb).max().unwrap_or(6);
            r.dm[s.id] = Some(Dims { ng: (nb + 2).max(14), ib: s.ib, nb });
        }
        for a in r.c.iter().flatten() {
            for b in r.c.iter().flatten() {
                assert!(a.sh == b.sh || a.sh.sid() != b.sh.sid(), "shape id clash");
            }
        }
        for s in &cfg.specs {
            for p in &r.ch[s.id] {
                for (i, j) in p.iter().enumerate() {
                    assert!(
                        *j < 1 << s.ib
                            && r.dm[*j].unwrap().ib <= s.ib
                            && !p[..i].contains(j)
                            && r.c[*j].as_ref().unwrap().sh == r.c[p[0]].as_ref().unwrap().sh
                            && r.dm[*j] == r.dm[p[0]],
                        "{}: slot",
                        s.name
                    );
                }
            }
            let d: Vec<Obj> = r.ch[s.id]
                .iter()
                .map(|p| Obj { acc: vec![0; 3 * r.dm[p[0]].unwrap().len()], id: p[0], ..Default::default() })
                .collect();
            let (d, z): (Vec<&Obj>, _) = (d.iter().collect(), vec![0; coins(r.dm[s.id].unwrap())]);
            let sh = r.c[s.id].as_ref().unwrap().sh.clone();
            let mut c = Cx::new(Mode::Setup, &sh);
            let m = r.build2(&mut c, false, s, 0, &d, &Wit::default(), &Opt::default(), &Z, &z).1.unwrap();
            (r.plan[s.id], r.advice[s.id]) = (Some(m.0), m.1);
            r.n[s.id] = c.n.clone();
            r.c[s.id] = c.finish().1;
        }
        failed();
        let mut w = vec![prover::HOOKS as u64];
        w.extend(kdom("agg"));
        w.extend(prover::wide::digest());
        for s in &cfg.specs {
            w.extend([s.id as u64, s.rank.0, s.rank.1, s.ch.len() as u64, s.ib as u64]);
            w.extend(r.c[s.id].as_ref().unwrap().vk);
        }
        r.key = b2("pqreg", &bytes(&w));
        for c in r.c.iter_mut().flatten() {
            c.vk = r.key;
        }
        prover::fast::share(&mut r.c);
        if strict() {
            assert!(need("reg.bits", r.bits() >= 132.), "registry below the floor");
        }
        for d in r.dm.clone().into_iter().flatten() {
            if r.canary.iter().all(|x| x.0 != d) {
                let mut a = words(&shake("node.canary", &bytes(&r.key), 24 * d.pt()));
                let p: Vec<F> = a.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
                a.extend(tables(&r, &[(d, p)])[0].val().0);
                r.canary.push((d, a));
            }
        }
        r
    }
    /// Start-up test: hiding shapes for what travels, fast tables against the matrices.
    pub fn selftest(&self, released: &[&str]) -> bool {
        need("reg.zk", released.iter().all(|n| self.c[self.cfg.get(n).id].as_ref().unwrap().sh.zk))
            && need("reg.ref", self.canary.iter().all(|x| decide_ref(self, x.0, &x.1)))
            && {
                let p: Vec<F> =
                    words(&shake("node.test", &bytes(&self.key), 24 * 512)).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect();
                let t = |x: &[F]| eq_table(x, F::ONE);
                need(
                    "reg.glue",
                    self.c.par_iter().flatten().all(|c| {
                        let (x, w, b, k) = (&p[..c.sh.ng()], &p[24..32], &p[32..32 + c.sh.nb], &p[64..96]);
                        prover::fast::Pv::at(x, w, b).glue(0, c, k).val() == Mv::glue(c, &t(w), &t(b)).dot(k, &t(x))
                    }),
                ) && need(
                    "reg.many",
                    self.canary.iter().all(|(d, _)| {
                        let q: Vec<_> = p.chunks(64).map(|x| (*d, x[..d.pt()].to_vec())).collect();
                        tables(self, &q).iter().zip(&q).all(|(a, x)| a.val() == tables(self, &[x.clone()])[0].val())
                    }),
                )
            }
    }
    /// Before release: the whole Check, and the tables still give the set-up value (a fault then stops the step whatever the child).
    fn own(&self, a: &Obj, proof: bool) -> bool {
        let d = self.dm[a.id].unwrap();
        let (x, y) =
            rayon::join(|| decide(self, d, &a.acc), || decide(self, d, &self.canary.iter().find(|x| x.0 == d).unwrap().1));
        need("out.canary", y) & need("out.check", x && (!proof || self.verify(a).0))
    }
    pub fn bits(&self) -> f64 {
        self.c.iter().flatten().map(|c| c.sh.bits()).fold(1e9, f64::min)
    }
    fn form(&self, a: &Obj) -> bool {
        self.cfg.by_id(a.id).is_some_and(|s| {
            a.proof.len() == self.len[a.id]
                && a.acc.len() == 3 * self.dm[a.id].unwrap().len()
                && a.rank < 1 << 16
                && need("obj.rank", s.rank.0 <= a.rank && a.rank <= s.rank.1)
        })
    }
    /// the proof alone, and its verifier's counts
    pub fn verify(&self, a: &Obj) -> (bool, Count) {
        let mut c = Cx::native();
        if !self.form(a) {
            return (false, c.n);
        }
        let key = c.cd(&self.key);
        let h = header(&mut c, &[N(&[a.id as u64, a.rank]), N(&self.key), N(&a.root), N(&a.acc)]).1;
        let x = std::array::from_fn(|i| if i < 4 { h[i].clone() } else { c.ck([a.id as u64, a.rank, 0][i - 4]) });
        verify_in(&mut c, self.c[a.id].as_ref().unwrap(), key, &x, &a.proof);
        (c.ok, c.n)
    }
    pub fn check(&self, a: &Obj) -> bool {
        need("obj.proof", self.verify(a).0) && need("obj.decide", decide(self, self.dm[a.id].unwrap(), &a.acc))
    }
    /// A child that fails Check makes the circuit fail (false claims break the fold), so no separate check is run; the output is checked whole.
    pub fn step(&self, name: &str, rank: u64, kids: &[&Obj], w: &Wit, o: &Opt) -> Result<Obj, E> {
        let s = self.cfg.get(name);
        let (ci, dm) = (self.c[s.id].as_ref().unwrap(), self.dm[s.id].unwrap());
        failed();
        assert!(prover::HOOKS || !o.force && o.root.is_none(), "hooks are off");
        if ci.sh.zk && strict() && !need("node.fresh", o.fresh != Z) {
            return Err(failed());
        }
        if kids.len() != s.ch.len()
            || rank >> 16 > 0
            || kids
                .iter()
                .zip(&self.ch[s.id])
                .any(|(a, p)| !self.form(a) || !(p.contains(&a.id) || o.force && self.dm[a.id] == self.dm[p[0]]))
        {
            return Err(vec!["node.form"]);
        }
        let root = o.root.unwrap_or(o.sim.map_or(w.w.out, |x| x.1));
        let mut seed = Z;
        let os = on("coin.os");
        if let Some(mut t) = ci.sh.zk.then(|| w.words()) {
            let (r, mut os) = (os, [0u8; 32]);
            if r {
                std::fs::File::open("/dev/urandom")
                    .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut os))
                    .map_err(|_| vec!["os"])?;
            }
            for k in kids {
                t.extend([k.id as u64, k.rank]);
                t.extend(k.root);
                t.extend(&k.acc);
                t.extend(&k.proof);
            }
            seed = hb(
                "node.coin",
                &[
                    &os[..],
                    &bytes(
                        &[
                            o.fresh,
                            self.key,
                            src(),
                            *src_id(),
                            root,
                            [s.id as u64, rank, o.sim.is_some() as u64, 0],
                            hb("node.view", &bytes(&t)),
                        ]
                        .concat(),
                    ),
                ]
                .concat(),
            );
        }
        let os_ = bytes(&if ci.sh.zk { crate::os() } else { Z });
        for i in 0..8u8 {
            failed();
            let z = if ci.sh.zk { words(&bx(b'F', "node.pad", &bytes(&seed), &[&[i]], 8 * coins(dm) + 32)) } else { vec![0; 4] };
            let mut c = if ci.sh.wide() {
                Cx::compact(&ci.sh, ci.cache.1.lock().unwrap().pop().unwrap_or_default())
            } else {
                Cx::new(Mode::Witness, &ci.sh)
            };
            let mut a = self.build(&mut c, true, s, rank, kids, w, o, &root, &z[4..]);
            let (f, bad) = (failed(), !c.ok);
            if bad && !o.force {
                return Err(f);
            }
            let sd = z[..4].try_into().unwrap();
            if let Some(p) = if bad || !ci.sh.zk || !os {
                prove_dbg(
                    ci,
                    &self.key,
                    c.finish().0,
                    &sd,
                    false,
                    &mut Dbg { att: i as u64 * !ci.sh.zk as u64, ..Default::default() },
                )
            } else {
                let w = c.finish().0;
                let k = words(&bx(
                    b'H',
                    "node.sd",
                    &[],
                    &[&[&os_[..], &bytes(&[seed, sd, ci.vk].concat())][..], &view(ci, &w)[..]].concat(),
                    64,
                ));
                prove_b2(ci, &self.key, w, &k, false)
            } {
                a.proof = p;
                if !o.force && !ci.sh.wide() && !self.own(&a, !ci.sh.zk || !os) {
                    return Err(failed());
                }
                return Ok(a);
            }
        }
        Err(vec!["prover"])
    }
}
