//! capped_merge DIR MODE, with the application constraints DIR/p.ID. All modes but times, block and chain need the feature hooks and PLANT=1.
//! sizes: objects of every id, proved and checked; rules: forced breaches of the rules (DELETE names checks to drop, with commas between); edges: the edge cases of Lemmas 4 and 5;
//! complete N: the zone's columns in the matrices, and N random steps of each id; times, block N: timings; chain: writes DIR/chain for Lean's validator;
//! views: two inputs given equal views by solving for pads and masks, with the commitment to the pads left out of the fold's first message;
//! decode: the decoder on the finish, gather, walk and seal proofs (DECODE = h whole, w worst, l log; controls MORE_ERRORS, KEPT).
use ledger::{bundle::*, chain::*, keys::*, net::Net, scenario::Wallet, Rng};
use nodes::{base::*, host::*, recursion::coins, registry::capped, witness::prefixes, Obj, Opt, Registry};
use prover::{circuit::*, field::*, hash::*, pcs::*, prove::*, verify::*};
use rayon::prelude::*;
use std::time::Instant;
type S = &'static str;
const PRE: Dg = [5; 4];
fn rnd(s: u64, n: usize) -> Vec<u64> {
    prg(&[s, 77, 0, 0], 0, n)
}
/// a step with its pads, and the root that it publishes through the trapdoor
struct View {
    s: S,
    j: Job,
    z: Vec<u64>,
    sim: Option<Dg>,
}
impl View {
    fn build(&self, p: &Registry, c: &mut Cx, root: &Dg, z: &[u64]) -> Obj {
        let o = p.build(
            c,
            true,
            p.cfg.get(self.j.name),
            self.j.rank,
            &self.j.kids.iter().collect::<Vec<_>>(),
            &self.j.wit,
            &Opt { sim: self.sim.map(|x| (PRE, x)), ..Default::default() },
            root,
            z,
        );
        failed();
        o
    }
    fn tell(&self) -> String {
        format!("{} {:?}", self.s, self.j.kids.iter().map(|o| (o.id, o.rank)).collect::<Vec<_>>())
    }
    /// moves the pads until the fold point is t
    fn fit(&mut self, p: &Registry, root: &Dg, t: &[u64]) -> (usize, bool) {
        let mut it = 0;
        loop {
            let mut c = Cx::native();
            let y = self.build(p, &mut c, root, &self.z).acc;
            let Some(i) = (0..y.len() - 3).find(|i| y[*i] != t[*i]) else { return (it, c.ok) };
            for q in i / 3 * 3..i / 3 * 3 + 3 {
                self.z[q] ^= y[q] ^ t[q]
            }
            it += 1;
            assert!(it < 60);
        }
    }
}
/// subset sums over F2
fn solve2(v: &[F], ts: &[F]) -> Option<Vec<Vec<bool>>> {
    let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1);
    let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop {
        let t = top(x)?;
        match &piv[t] {
            Some((y, d)) => {
                *x += *y;
                for (a, b) in c.iter_mut().zip(d) {
                    *a ^= b;
                }
            }
            None => return Some(t),
        }
    };
    for (k, e) in v.iter().enumerate() {
        let (mut x, mut c) = (*e, vec![false; v.len()]);
        c[k] = true;
        if let Some(t) = red(&piv, &mut x, &mut c) {
            piv[t] = Some((x, c));
        }
    }
    ts.iter()
        .map(|t| {
            let (mut x, mut c) = (*t, vec![false; v.len()]);
            red(&piv, &mut x, &mut c).is_none().then_some(c)
        })
        .collect()
}
/// Solves for masks under which job b shows the view of job a; skip leaves one group of masks unsolved (0: none, 7: all). Returns (witness words that differ, view words, view words that differ).
fn equal(p: &Registry, a: &View, b: &View, root: &Dg, skip: usize) -> (usize, usize, usize) {
    let id = p.cfg.get(a.j.name).id;
    let ci = p.c[id].as_ref().unwrap();
    let s = &ci.sh;
    let (st, lo, wd) = (s.stride(), s.lo(), s.words());
    let wit = |j: &View| {
        let mut c = Cx::new(Mode::Witness, s);
        j.build(p, &mut c, root, &j.z);
        assert!(c.ok);
        c.finish().0
    };
    let (wa, wb) = (wit(a), wit(b));
    assert!(wa.x == wb.x);
    let dw = wa.w.iter().zip(&wb.w).filter(|x| x.0 != x.1).count();
    drop((wa, wb));
    let run = |j: &View, r: &(Vec<u64>, Vec<F>), rp: &[u64]| {
        let mut d = Dbg { rnd: Some(r.clone()), replay: rp.to_vec(), ..Default::default() };
        (prove_dbg(ci, &p.key, wit(j), &[rp.len() as u64; 4], false, &mut d).unwrap(), d)
    };
    let f3 = |v: Vec<u64>| v.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect::<Vec<_>>();
    let mut r = (rnd(1, s.zb() * st), f3(rnd(2, 3 << s.m(0))));
    let (q0, d) = run(a, &r, &[]);
    let (df, at) = (
        |q: &[u64], o: usize| F([q0[o] ^ q[o], q0[o + 1] ^ q[o + 1], q0[o + 2] ^ q[o + 2]]),
        |row: usize, pos: usize| (pos >> lo) * st + (row << lo) + (pos & ((1 << lo) - 1)),
    );
    let (span, h): (Vec<F>, _) = (d.comb[..4].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect(), d.pads[0].0);
    let view = |q: &[u64], e: &Dbg| [&q[h..d.open0.0], &q[d.open0.1..], &e.cols.concat()].concat();
    if skip != 1 && skip != 7 {
        let (q, _) = run(b, &r, &q0);
        for (i, c) in solve2(&d.mw, &(0..64).map(|i| df(&q, d.s_off + 3 * i)).collect::<Vec<_>>()).unwrap().iter().enumerate() {
            for (k, &b) in c.iter().enumerate() {
                r.0[((64 >> lo) + k / wd) * st + k % wd] ^= (b as u64) << i;
            }
        }
    }
    if skip != 2 && skip != 7 {
        let (_, e) = run(b, &r, &q0);
        for (k, &b) in solve2(&span, &[(e.inner + d.inner) * d.astar.inv()]).unwrap()[0].iter().enumerate() {
            r.0[at(k / 64, P_STAR)] ^= (b as u64) << (k % 64);
        }
    }
    if skip != 3 && skip != 7 {
        for _ in 0..2 {
            let (q, _) = run(b, &r, &q0);
            for &(o, pos, c) in &d.pads {
                r.1[pos] += df(&q, o) * c.inv();
            }
        }
    }
    if skip != 4 && skip != 7 {
        let (_, e) = run(b, &r, &q0);
        for (i, c) in solve2(&span, &(97..256).map(|i| e.f[i] + d.f[i]).collect::<Vec<_>>()).unwrap().iter().enumerate() {
            for (k, &b) in c.iter().enumerate() {
                r.0[at(k / 64, 97 + i)] ^= (b as u64) << (k % 64);
            }
        }
    }
    if skip != 5 && skip != 7 {
        let ((_, e), t) = (run(b, &r, &q0), d.xs.len());
        let mut m: Vec<Vec<u64>> = (0..t)
            .map(|j| tensor(d.xs[j], 6)[..t].iter().cloned().chain((0..s.rows).map(|q| e.cols[j][q] ^ d.cols[j][q])).collect())
            .collect();
        for i in 0..t {
            let k = (i..t).find(|&k| m[k][i] != 0).unwrap();
            m.swap(i, k);
            let v = kinv(m[i][i]);
            for x in m[i].iter_mut() {
                *x = kmul(*x, v);
            }
            for k in 0..t {
                if k != i {
                    let (u, mi) = (m[k][i], m[i].clone());
                    for (x, y) in m[k].iter_mut().zip(mi) {
                        *x ^= kmul(u, y);
                    }
                }
            }
        }
        for i in 0..t {
            for q in 0..s.rows {
                r.0[at(q, i)] ^= m[i][t + q];
            }
        }
    }
    if skip != 6 && skip != 7 {
        let (_, e) = run(b, &r, &q0);
        for i in 0..r.1.len() {
            r.1[i] += (e.f[i] + d.f[i]) * d.l3.inv();
        }
    }
    let (q, e) = run(b, &r, &q0);
    let (u, v) = (view(&q0, &d), view(&q, &e));
    (dw, u.len(), u.iter().zip(&v).filter(|x| x.0 != x.1).count())
}
/// an approved payment
struct Pay {
    plan: Plan,
    body: Body,
    policy: Policy,
    ok: Vec<Approval>,
}
impl Pay {
    fn prepare(&self, h: &Host, a: &Anchor) -> (Vec<Node>, Vec<ledger::witness::Count>) {
        h.prepare(&self.plan, &self.body, a, &self.policy, &self.ok[1..]).unwrap()
    }
    fn release(&self, h: &Host, a: &Anchor) -> Node {
        h.release(&self.plan, &self.body, a, &self.policy, &self.prepare(h, a), &self.ok[0]).unwrap()
    }
}
type Wallets = std::collections::HashMap<u64, Wallet>;
/// A block that mints two notes for each payment (threshold, payees).
fn mints(net: &Net, rng: &mut Rng, w: &mut Wallets, l: &[(u64, usize)]) -> Block {
    let mut mints = vec![];
    for (t, _) in l {
        let x = w.entry(*t).or_insert_with(|| {
            if *t == 1 {
                Wallet::single(net, 1)
            } else {
                Wallet::shared(net, 10 * *t as u8, *t, *t as u8)
            }
        });
        for _ in 0..2 {
            let id = rng.word();
            let n = Note { pk: x.addr.pk, v: 100_000, psi: Mint::psi(net, &id), rcm: rng.word() };
            x.notes.push(n);
            mints.push(Mint { id, kappa: n.kappa(net), v: n.v });
        }
    }
    Block { packs: vec![], mints }
}
/// The payments, approved for the epoch of the chain's last anchor.
fn approve(net: &Net, rng: &mut Rng, w: &mut Wallets, chain: &Chain, l: &[(u64, usize)]) -> Vec<Pay> {
    let (bob, till) = (Wallet::single(net, 2).addr.pk, chain.len() + 56);
    let plans: Vec<_> = l.iter().map(|(t, n)| (*t, w.get_mut(t).unwrap().plan(net, rng, 2, &vec![bob; *n], 10, till))).collect();
    plans
        .into_par_iter()
        .map(|(t, plan)| {
            let x = &w[&t];
            Pay {
                body: plan.body(net, chain.tip().e, 3),
                policy: x.account.policy.clone(),
                ok: x.devices.par_iter().map(|d| d.approve(net, x.label, &x.account, &plan).unwrap()).collect(),
                plan,
            }
        })
        .collect()
}
fn fixture(net: &Net, l: &[(u64, usize)], idle: u64) -> (Chain, Vec<Pay>) {
    let (mut rng, mut chain, mut w) = (Rng::seeded(1), Chain::genesis(net), Wallets::new());
    chain.push(net, &mints(net, &mut rng, &mut w, l));
    chain.push_empty(net, idle);
    let p = approve(net, &mut rng, &mut w, &chain, l);
    (chain, p)
}
/// the block that a seal proves
fn block(net: &Net, c: &Chain, x: &[Pay], b: &Node) -> Block {
    let body = |e: &Entry| x.iter().find(|y| y.body.head.txid(net) == e.txid).unwrap().body.clone();
    Block {
        packs: vec![Pack {
            bodies: b.list.iter().map(body).collect(),
            anchor: c.height_of(&b.anchor).unwrap(),
            evidence: bytes(&[&b.o.acc[..], &b.o.proof].concat()),
        }],
        mints: vec![],
    }
}
fn refs<T>(v: &[T]) -> Vec<&T> {
    v.iter().collect()
}
fn all(_: &Entry) -> bool {
    true
}
/// a stamp for n random narrow words, through the planted trapdoor, with places i = from, from + step, .. in the order
fn fake(h: &Host, a: &Anchor, g: &Node, rank: u64, n: u64, from: u64, step: u64) -> Node {
    let list: Vec<Entry> = (0..n)
        .map(|i| Entry { txid: [0, 0, 0, from + i * step], word: rnd(from + i * step, 4).try_into().unwrap(), width: 1 })
        .collect();
    let y = prefixes(h.net, &list.iter().map(|e| e.word).collect::<Vec<_>>())[n as usize];
    let j = if rank == 6 {
        h.gather(6, a, &[g])
    } else {
        let x = h.go(h.gather(6, a, &[g]).unwrap()).unwrap();
        h.walk(rank, a, &x, None, x.list.clone())
    };
    Node {
        y,
        list,
        ..h.prove(j.unwrap(), &Opt { fresh: nodes::os(), sim: Some((PRE, h.net.item(&y, &a.word))), ..Default::default() })
            .unwrap()
    }
}
fn tell(h: &Host, s: &str, n: &Node) {
    let st = std::mem::take(&mut *h.steps.lock().unwrap());
    println!(
        "{s}: {} at rank {}, list of {}, {} proofs, Check {}",
        h.reg.cfg.by_id(n.o.id).unwrap().name,
        n.o.rank,
        n.list.len(),
        st.len(),
        h.check(&n.list, &n.anchor, n.o.id == 8, &n.o)
    )
}
/// the median time of n runs, and the last result
fn time<T>(s: &str, n: usize, per: usize, f: impl Fn() -> T) -> T {
    let mut r = None;
    let mut t: Vec<f64> = (0..n)
        .map(|_| {
            let x = Instant::now();
            r = Some(f());
            x.elapsed().as_secs_f64() / per as f64
        })
        .collect();
    t.sort_by(f64::total_cmp);
    println!("{s}: {:.4} s (least {:.4}, most {:.4}, {n} runs)", t[n / 2], t[0], t[n - 1]);
    r.unwrap()
}
fn main() {
    rayon::ThreadPoolBuilder::new().stack_size(64 << 20).use_current_thread().build_global().unwrap();
    let arg: Vec<String> = std::env::args().collect();
    let (md, num) = (&arg[2][..], arg.get(3).map_or(0, |x| x.parse().unwrap()));
    let net = &Net::test();
    let del = if md == "views" { "pad.bind".into() } else { std::env::var("DELETE").unwrap_or_default() };
    let off: Vec<&str> =
        del.split(',').chain([if matches!(md, "views" | "decode" | "rules") { "coin.os" } else { "" }]).collect();
    let p = &without(&off, || Registry::new(capped(&arg[1], net.cv(1032))));
    assert!(p.selftest(&["pay", "sign", "join", "finish", "gather", "walk"]));
    if md == "times" {
        let (c, x) = fixture(net, &[vec![(1, 1); 10], vec![(2, 1), (16, 1), (1, 29)]].concat(), 3);
        let (h, a) = (&Host::new(net, p, &c), &c.tip());
        let s: Vec<Node> = x[..10].iter().map(|y| y.release(h, a)).collect();
        for (i, t) in [(0, "one group, one signer"), (10, "threshold 2"), (11, "threshold 16"), (12, "eight groups")] {
            let n = if i > 10 { 3 } else { 9 };
            let y = &x[i];
            let q = time(&format!("wallet before the last approval, {t}"), n, 1, || y.prepare(h, a));
            time(&format!("wallet after it, {t}"), n, 1, || h.release(&y.plan, &y.body, a, &y.policy, &q, &y.ok[0]).unwrap());
        }
        let (four, two) = (
            time("gathering 4 single stamps", 9, 1, || h.merge(a, &refs(&s[..4]), &all).unwrap()),
            h.merge(a, &refs(&s[4..6]), &all).unwrap(),
        );
        let six = time("merging lists of 4 and 2 words", 9, 1, || h.merge(a, &[&four, &two], &all).unwrap());
        let b = time("cutting and closing", 9, 1, || h.close(a, &[&six], &|e| *e != six.list[2]).unwrap());
        for n in [1, 10] {
            time(&format!("block proof from first releases, per payment, block of {n}"), 5, n, || {
                h.close(a, &refs(&s[..n]), &all).unwrap()
            });
        }
        for (n, t) in [(&s[0], "single stamp"), (&six, "list stamp"), (&b, "block proof")] {
            time(&format!("Check, {t}"), 21, 1, || assert!(h.check(&n.list, &n.anchor, n.o.id == 8, &n.o)));
        }
        return;
    }
    if md == "block" {
        let (c, x) = fixture(net, &vec![(1, 1); num], 3);
        let (mut h, a) = (Host::new(net, p, &c), &c.tip());
        h.parallel = rayon::current_num_threads() > 1;
        let h = &h;
        let s: Vec<Node> = if h.parallel {
            x.par_iter().map(|y| y.release(h, a)).collect()
        } else {
            x.iter().map(|y| y.release(h, a)).collect()
        };
        h.steps.lock().unwrap().clear();
        let b = time(
            &format!("block proof from first releases, per payment, block of {num}"),
            if h.parallel { 1 } else { 3 },
            num,
            || {
                h.steps.lock().unwrap().clear();
                h.close(a, &refs(&s), &all).unwrap()
            },
        );
        tell(h, "block", &b);
        let pack = |b: &Node| block(net, &c, &x, b);
        println!("the ledger's other rules: {:?}", c.check(net, &pack(&b)));
        if h.parallel {
            let (l, r) = s.split_at(num / 2);
            let m = [l, r].map(|l| h.merge(a, &refs(l), &all).unwrap());
            tell(h, "both halves as list stamps; the second", &m[1]);
            let u = h.merge(a, &refs(&m), &all).unwrap();
            tell(h, "merged", &u);
            let b = h.close(a, &[&u], &|e| e.txid[0] % 3 > 0).unwrap();
            tell(h, "cut and closed", &b);
            println!("the ledger's other rules: {:?}", c.check(net, &pack(&b)));
        }
        return;
    }
    if md == "chain" {
        let (mut rng, mut c, mut w, mut image) = (Rng::seeded(3), Chain::genesis(net), Wallets::new(), vec![]);
        let l = [(1, 1), (1, 1), (2, 1), (1, 9), (3, 1), (1, 1), (1, 1)];
        let mut mine = |c: &mut Chain, b: Block| {
            c.check(net, &b).unwrap();
            c.push(net, &b);
            let x = ledger::wire::block(&b);
            image.extend(ledger::bytes(&[c.tip().word, ledger::wire::block_root(net, &b)]));
            image.extend((x.len() as u64).to_le_bytes());
            image.extend(x);
        };
        mine(&mut c, mints(net, &mut rng, &mut w, &[l, l].concat()));
        // in each of two epochs: a block from one first release, one from a merged stamp that loses two members, and one from those two members, taken from that stamp and a first release
        for idle in [3, net.epoch_len() + net.lag] {
            for _ in 0..idle {
                mine(&mut c, Block::default());
            }
            let x = approve(net, &mut rng, &mut w, &c, &l);
            let (a, h) = (c.tip(), Host::new(net, p, &c));
            let s: Vec<Node> = x.iter().map(|y| y.release(&h, &a)).collect();
            let six = h
                .merge(&a, &[&h.merge(&a, &refs(&s[1..5]), &all).unwrap(), &h.merge(&a, &refs(&s[5..]), &all).unwrap()], &all)
                .unwrap();
            let out = [s[2].list[0], s[6].list[0]];
            let b = h.close(&a, &[&s[0]], &all).unwrap();
            let b = block(net, &c, &x, &b);
            mine(&mut c, b);
            let b = Host::new(net, p, &c).close(&c.tip(), &[&six], &|e| !out.contains(e)).unwrap();
            let b = block(net, &c, &x, &b);
            mine(&mut c, b);
            let b = Host::new(net, p, &c).close(&c.tip(), &[&six, &s[2]], &|e| out.contains(e)).unwrap();
            let b = block(net, &c, &x, &b);
            mine(&mut c, b);
        }
        std::fs::write(format!("{}/chain", arg[1]), image).unwrap();
        return;
    }
    if md == "edges" {
        let l = [(1, 1), (2, 1), (9, 1), (16, 1), (16, 29), (1, 17), (16, 49), (1, 53), (1, 69), (1, 4092)];
        let (c, x) = fixture(net, &l, net.epoch_len() + net.lag + 8);
        let (mut h, a) = (Host::new(net, p, &c), &c.tip());
        h.parallel = true;
        let (h, old) = (&h, &c.anchors[c.len() as usize - 3]);
        let s: Vec<Node> = x
            .iter()
            .zip(l)
            .map(|(y, l)| {
                let n = y.release(h, old);
                tell(
                    h,
                    &format!("first release of notes from the last epoch, threshold {}, {} groups", l.0, y.plan.groups.len()),
                    &n,
                );
                n
            })
            .collect();
        tell(h, "all but the last, lifted by three blocks", &h.merge(a, &refs(&s[..9]), &all).unwrap());
        tell(h, "the last, closed", &h.close(a, &[&s[9]], &all).unwrap());
        let g = &h
            .go(h
                .pass(
                    5,
                    a,
                    &h.go(h
                        .authorize(4, &x[0].plan, &x[0].body, old, &x[0].policy, &x[0].prepare(h, old), &x[0].ok[0], 0)
                        .unwrap())
                        .unwrap(),
                    s[0].y,
                    s[0].list.clone(),
                )
                .unwrap())
            .unwrap();
        let f = |rank, n, from, step| {
            let r = fake(h, a, g, rank, n, from, step);
            h.steps.lock().unwrap().clear();
            r
        };
        let mut u = f(6, 4, 1, 512);
        for i in 0..8 {
            let v = f(6 + i, 4 << i, 1 + (256 >> i), 512 >> i);
            u = h.merge(a, &[&u, &v], &all).unwrap();
            tell(h, "doubling", &u);
        }
        for (m, n) in [(300, 260), (600, 400), (2, 2), (900, 900), (1024, 1)] {
            let r = |n: u64| 6 + n.div_ceil(4).next_power_of_two().trailing_zeros() as u64;
            let (v, w) = (f(r(m), m, 1, 2), if n > 1 { f(r(n), n, 2, 2) } else { g.clone() });
            match h.merge(a, &[&v, &w], &all) {
                Some(y) => tell(h, &format!("merging {m} and {n}"), &y),
                None => println!("merging {m} and {n}: refused"),
            }
        }
        let long = f(16, 3600, 1, 1);
        println!("cutting 3,600 words for release: {}", h.merge(a, &[&long], &|e| e.txid[3] > 1).map_or("refused", |_| "made"));
        tell(h, "closing every third of 3,600 words", &h.close_long(a, &long, &|e| e.txid[3] % 3 == 0).unwrap());
        tell(h, "closing the first of them", &h.close_long(a, &long, &|e| e.txid[3] == 1).unwrap());
        let q = [f(15, 1147, 1, 1), f(15, 1148, 1148, 1), f(15, 1800, 2296, 1)];
        let v = h.go(h.walk(16, a, &q[0], Some(&q[1]), union(&[&q[0], &q[1]], &all)).unwrap()).unwrap();
        tell(h, "appending 1,148 words to 1,147", &v);
        let w = h.go(h.walk(17, a, &v, Some(&q[2]), union(&[&v, &q[2]], &all)).unwrap()).unwrap();
        tell(h, "appending 1,800 more, and closing", &h.close(a, &[&w], &all).unwrap());
        let fam: Vec<Node> = (0..8).map(|i| f(14, 900, 1 + i, 8)).collect();
        tell(
            h,
            "closing 900 words of eight interleaved lists of 900",
            &h.close(a, &refs(&fam), &|e| (e.txid[3] - 1) / 4 % 8 == 0).unwrap(),
        );
        return;
    }
    let (c, x) = fixture(net, &[(1, 1), (1, 1), (1, 1), (1, 1), (2, 1)], 3);
    let (h, a) = (&Host::new(net, p, &c), &c.tip());
    let fin_at = |r: u64, y: &Pay| h.authorize(r, &y.plan, &y.body, a, &y.policy, &y.prepare(h, a), &y.ok[0], 0).unwrap();
    if md == "complete" {
        for s in &p.cfg.specs {
            let ci = p.c[s.id].as_ref().unwrap();
            println!(
                "{}: {} entries, {} in columns of the zone's {} blocks",
                s.name,
                ci.nnz(),
                ci.rep.iter().chain(&ci.top).flat_map(|m| &m.ent).filter(|e| (e.0 as usize) < 256 * ci.sh.zb()).count(),
                ci.sh.zb()
            );
        }
        // pools of objects at random ranks and anchors; each new step takes random admitted children of lower rank
        let (mut r, an) = (Rng::seeded(7), |i: u64| &c.anchors[1 + i as usize]);
        let at = |n: &Node| c.height_of(&n.anchor).map_or(0, |l| l - 1);
        let mut small: Vec<Node> = (0..4)
            .map(|i| h.go(h.pay(&x[i].plan, &x[i].body, 0, an(r.below(4))).unwrap()).unwrap())
            .chain([h.go(h.sign(&x[4].policy, &x[4].ok).0).unwrap()])
            .collect();
        let (mut fins, mut large, mut made) = (vec![], vec![], [0; 5]);
        for _ in 0..num {
            let pick = |r: &mut Rng, v: &[Node], below: u64| loop {
                let n = &v[r.below(v.len() as u64) as usize];
                if n.o.rank < below {
                    break n.clone();
                }
            };
            let above = |r: &mut Rng, k: &[&Node], lo: u64, hi: u64| {
                let m = k.iter().map(|n| n.o.rank + 1).max().unwrap().max(lo);
                (m + r.below(hi + 1 - m), {
                    let l = k.iter().map(|n| at(n)).max().unwrap();
                    an(l + r.below(4 - l))
                })
            };
            let (u, v) = (pick(&mut r, &small, 12), pick(&mut r, &small, 12));
            let (k, b) = above(&mut r, &[&u, &v], 1, 12);
            if let Some(n) = h.go(h.join(k, b, &u, &v, r.below(2) == 1).unwrap()) {
                small.push(n);
                made[0] += 1
            }
            let u = pick(&mut r, &small, 13);
            let (k, b) = above(&mut r, &[&u], 1, 13);
            if let Some(n) = h.go(h.pass(k, b, &u, u.y, vec![Entry { txid: r.word(), word: u.y, width: 1 }]).unwrap()) {
                small.push(n.clone());
                fins.push(n);
                made[1] += 1
            }
            let q: Vec<Node> = (0..1 + r.below(4)).map(|_| pick(&mut r, &fins, 18)).collect();
            let (k, b) = above(&mut r, &refs(&q), 6, 18);
            if let Some(n) = h.go(h.gather(k, b, &refs(&q)).unwrap()) {
                large.push(n);
                made[2] += 1
            }
            let (u, v) = (pick(&mut r, &large, 19), pick(&mut r, &large, 19));
            let (k, b) = above(&mut r, &[&u, &v], 7, 19);
            let (m, mut seen) = (r.word()[0], vec![]);
            let mut l = union(&[&u], &|e| m >> (e.txid[1] % 64) & 3 > 0);
            l.reverse();
            l.retain(|e| {
                seen.push(e.word);
                seen.iter().filter(|w| **w == e.word).count() == 1
            });
            l.reverse();
            if let Some(n) = h.walk(k, b, &u, Some(&v), l.clone()).and_then(|j| h.go(j)) {
                large.push(n);
                made[3] += 1
            }
            if let Some(n) = h.go(h.walk(19, b, &u, None, u.list.clone()).unwrap()).and_then(|w| h.seal(&w)) {
                made[4] += p.check(&n.o) as usize
            }
        }
        println!("of {num} random steps each, made and checked: join, finish, gather, walk, seal {made:?}");
        return;
    }
    let run = || {
        let go = |j: Option<Job>| {
            let n = h.prove(j.unwrap(), &Opt { fresh: [1; 4], ..Default::default() }).unwrap();
            assert!(p.check(&n.o));
            n
        };
        let y = &x[4];
        let (pay, sign) = (go(h.pay(&y.plan, &y.body, 0, a)), go(Some(h.sign(&y.policy, &y.ok[1..]).0)));
        let join = go(h.join(1, a, &pay, &sign, true));
        let s: Vec<Node> = x[..3].iter().map(|y| y.release(h, a)).collect();
        let f2 = go(Some(fin_at(2, y)));
        let job = fin_at(5, y);
        DECODE.store(md == "decode", std::sync::atomic::Ordering::Relaxed);
        let fin = go(Some(job));
        let four = [&s[0], &s[1], &s[2], &fin];
        let gat = go(h.gather(6, a, &four));
        let walk = go(h.walk(19, a, &gat, None, gat.list.clone()));
        let seal = h.seal(&walk).unwrap();
        let pass = |r: u64, n: &Node| h.pass(r, a, n, n.y, n.list.clone());
        if md == "sizes" {
            for o in [&pay, &sign, &join, &fin, &gat, &walk, &seal].map(|n| &n.o) {
                let (s, c) = (p.cfg.by_id(o.id).unwrap(), p.c[o.id].as_ref().unwrap());
                println!(
                    "{} band {:?} at rank {}: {} of {} blocks, {} B, fold variables {}, shape count {:.1}",
                    s.name,
                    s.rank,
                    o.rank,
                    p.n[o.id].hash,
                    c.sh.cap() - c.sh.zb() - 1,
                    o.encode().len(),
                    p.dm[o.id].unwrap().pt(),
                    c.sh.bits()
                )
            }
        }
        if md == "rules" {
            let force = |s: S, j: Option<Job>| {
                println!(
                    "{s}: accepted {}",
                    h.prove(j.unwrap(), &Opt { force: true, fresh: [9; 4], ..Default::default() }).is_some_and(|n| p.check(&n.o))
                )
            };
            let with = |n: &Node, f: &dyn Fn(&mut Node)| {
                let mut n = n.clone();
                f(&mut n);
                n
            };
            force("honest finish at 6 over 5", pass(6, &fin));
            force("child of equal rank", pass(5, &fin));
            force("child of higher rank", pass(4, &fin));
            force("rank above the band", pass(14, &fin));
            force("rank below the band", h.gather(5, a, &[&f2]));
            let w18 = go(h.walk(18, a, &gat, None, gat.list.clone()));
            force(
                "seal over rank 18",
                Some(Job {
                    name: "seal",
                    rank: 20,
                    kids: vec![w18.o.clone()],
                    wit: nodes::Wit { w: ledger::witness::Witness::new(8, w18.o.root, vec![]), history: None },
                    y: Z,
                    anchor: Z,
                    list: vec![],
                }),
            );
            force("child id not admitted", h.gather(6, a, &[&with(&join, &|n| n.list = fin.list.clone())]));
            force("child relabelled to a lower rank", pass(5, &with(&fin, &|n| n.o.rank = 4)));
            force("child with a false accumulator", pass(6, &with(&fin, &|n| *n.o.acc.last_mut().unwrap() ^= 1)));
            let more = with(&gat, &|n| n.list.push(Entry { txid: [!0; 4], word: [7; 4], width: 1 }));
            force("walk to a word that no child lists", h.walk(7, a, &more, None, more.list[1..].to_vec()));
            force("gather of a word that no child proves", h.gather(6, a, &[&with(&fin, &|n| n.y[0] ^= 1)]));
            force("child at a later anchor", h.gather(6, &c.anchors[2], &[&with(&fin, &|n| n.anchor = c.anchors[1].word)]));
            let one = Policy { t: 1, ..y.policy.clone() };
            force(
                "one signature for a threshold of two",
                h.authorize(5, &y.plan, &y.body, a, &one, &(vec![pay.clone()], vec![]), &y.ok[0], 0),
            );
            force(
                "the same signer twice",
                h.authorize(
                    5,
                    &y.plan,
                    &y.body,
                    a,
                    &y.policy,
                    &(vec![join.clone()], vec![h.sign(&y.policy, &y.ok[1..]).1]),
                    &y.ok[1],
                    0,
                ),
            );
            force(
                "approval of another payment",
                h.authorize(5, &x[0].plan, &x[0].body, a, &x[0].policy, &x[0].prepare(h, a), &x[1].ok[0], 0),
            );
            println!("object relabelled to another rank: accepted {}", p.check(&Obj { rank: 6, ..fin.o.clone() }));
            let up = go(pass(6, &fin));
            println!("single stamp above its list's rank: accepted {}", h.check(&up.list, &up.anchor, false, &up.o));
            let other = |s: S, j: Option<Job>, o: Opt| {
                println!(
                    "{s}: accepted {}",
                    h.prove(j.unwrap(), &Opt { force: true, fresh: [9; 4], ..o }).is_some_and(|n| p.check(&n.o))
                )
            };
            let seal_of = |n: &Node, root| {
                Some(Job {
                    name: "seal",
                    rank: 20,
                    kids: vec![n.o.clone()],
                    wit: nodes::Wit { w: ledger::witness::Witness::new(8, root, vec![]), history: None },
                    y: Z,
                    anchor: Z,
                    list: vec![],
                })
            };
            force("seal with another root", seal_of(&walk, [7; 4]));
            other("another root without the trapdoor", pass(6, &fin), Opt { root: Some([7; 4]), ..Default::default() });
            other("another root on a false preimage", pass(6, &fin), Opt { sim: Some(([6; 4], [7; 4])), ..Default::default() });
            let lied = without(&[&off[..], &["fold.true"]].concat(), || {
                h.prove(pass(6, &fin).unwrap(), &Opt { force: true, fresh: [9; 4], ..Default::default() }).unwrap()
            });
            assert!(p.verify(&lied.o).0);
            println!("false accumulator under a good proof: accepted {}", p.check(&lied.o));
            force("child with a false accumulator under a good proof", pass(7, &lied));
            // good proofs, offered to Check for statements that it must not take
            let offer =
                |s: S, l: &[Entry], a: &Dg, block: bool, n: &Node| println!("{s}: accepted {}", h.check(l, a, block, &n.o));
            let chain_of = |k: [&Node; 2]| {
                let k = [k[0], k[1], k[0], k[0]];
                let (w, y) =
                    nodes::witness::gather(net, a, &k.map(|n| ledger::witness::Kid { y: n.y, anchor: n.anchor, lift: None }), 2);
                go(Some(Job {
                    name: "gather",
                    rank: 6,
                    kids: k.iter().map(|n| n.o.clone()).collect(),
                    wit: nodes::Wit { w, history: None },
                    y,
                    anchor: a.word,
                    list: vec![k[0].list[0], k[1].list[0]],
                }))
            };
            let by = |e: &Entry| *four.iter().find(|n| n.list[0] == *e).unwrap();
            let (first, second) = (by(&gat.list[0]), by(&gat.list[1]));
            let (sorted, back, twice) = (chain_of([first, second]), chain_of([second, first]), chain_of([first, first]));
            let none = h.close(a, &[&gat], &|_| false).unwrap();
            offer("honest list of two", &sorted.list, &a.word, false, &sorted);
            offer("list out of order", &back.list, &a.word, false, &back);
            offer("list with a bundle twice", &twice.list, &a.word, false, &twice);
            offer("block without bundles", &[], &a.word, true, &none);
            offer("shorter list", &gat.list[..3], &a.word, false, &gat);
            offer("another anchor", &gat.list, &c.anchors[2].word, false, &gat);
            offer("stamp as a block proof", &gat.list, &a.word, true, &gat);
            offer("block proof as a stamp", &seal.list, &a.word, false, &seal);
            offer("a word after the proof", &gat.list, &a.word, false, &with(&gat, &|n| n.o.proof.push(0)));
            offer("a word after the accumulator", &gat.list, &a.word, false, &with(&gat, &|n| n.o.acc.push(0)));
            let changed = |o: &Obj| {
                (0..o.acc.len() + o.proof.len()).step_by(11).any(|i| {
                    let mut x = o.clone();
                    *if i < o.acc.len() { &mut x.acc[i] } else { &mut x.proof[i - o.acc.len()] } ^= 1 << (i % 64);
                    p.check(&x)
                })
            };
            println!(
                "a bit changed in every eleventh word of three objects: accepted {}",
                [&fin, &gat, &seal].iter().any(|n| changed(&n.o))
            )
        }
        if md == "views" {
            let (cn, g8, fp, low) =
                (coins(p.dm[6].unwrap()), go(h.gather(8, a, &four)), go(pass(1, &pay)), go(Some(fin_at(1, &x[0]))));
            let v = |s: S, j: Option<Job>, sd: u64, sim: Option<&Node>| View {
                s,
                j: j.unwrap(),
                z: rnd(sd, cn),
                sim: sim.map(|n| n.o.root),
            };
            let (l, r) = (go(h.gather(6, a, &four[..2])), go(h.gather(7, a, &four[1..])));
            let every = [
                (
                    v("join", Some(fin_at(5, y)), 21, None),
                    vec![v("finish", pass(5, &f2), 22, None), v("trapdoor", pass(5, &pay), 23, Some(&fin))],
                    fin.o.root,
                ),
                (
                    v("leaves", h.join(6, a, &pay, &sign, true), 24, None),
                    vec![
                        v("raised", h.join(6, a, &fp, &sign, true), 25, None),
                        v("trapdoor", h.join(6, a, &fin, &f2, false), 26, Some(&join)),
                    ],
                    join.o.root,
                ),
                (
                    v("rank 5", h.gather(6, a, &four), 27, None),
                    vec![
                        v("mixed", h.gather(6, a, &[&low, &s[1], &s[2], &f2]), 28, None),
                        v("trapdoor", h.gather(6, a, &[&f2]), 29, Some(&gat)),
                    ],
                    gat.o.root,
                ),
                (
                    v("one list", h.walk(9, a, &gat, None, gat.list.clone()), 30, None),
                    vec![
                        v("mixed", h.walk(9, a, &g8, Some(&gat), gat.list.clone()), 31, None),
                        v("two lists", h.walk(9, a, &l, Some(&r), gat.list.clone()), 32, None),
                    ],
                    walk.o.root,
                ),
            ];
            for (a, f, r) in every {
                let y = a.build(p, &mut Cx::native(), &r, &a.z).acc;
                for (i, mut b) in f.into_iter().enumerate() {
                    assert!(b.fit(p, &r, &y).1 && b.build(p, &mut Cx::native(), &r, &b.z).acc == y);
                    for skip in if i == 0 && a.j.name == "finish" { 0..8 } else { 0..1 } {
                        let e = equal(p, &a, &b, &r, skip);
                        println!(
                            "{} at {}: {} | {}; unsolved group {skip}: witnesses differ {}, view {} words, equal {}",
                            a.j.name,
                            a.j.rank,
                            a.tell(),
                            b.tell(),
                            e.0 > 0,
                            e.1,
                            e.2 == 0
                        )
                    }
                }
            }
        }
    };
    without(&off, run)
}
