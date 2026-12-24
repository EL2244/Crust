//! split S|L ins outs shape [test | unsplit-shape 16-to-1-shape 2-to-1-shape]. Counts go to stdout, times to stderr.
mod pcs; mod prove; mod verify; mod half; mod merge;
use payment::{witness::*, leaf::*, ledger::*, tx::*, tile::publish, schedule::Params}; use auth::*; use base::*; use prover::{circuit::*, field::*, hash::prg, block::*}; use {prove::*, verify::*, pcs::*, half::*}; use std::time::Instant;
#[derive(Clone, Default)] struct Sp { ins: Vec<InW>, outs: Vec<u64>, pol: Dg, theta: Dg, m: u64 }
/// B's part is made first and never reads A's effect value.
fn build(p: &Params, ch: &Chain, cl: &Class, s: &[Sp; 2], au: &dyn Fn(usize, &Dg, &Dg) -> AuthWit) -> [HW; 2] { let ctx = ch.anchor(); let k = 2;
    let st = [0, 1].map(|h| st_of(cl, h, s[h].m, k, 0, 0, s[h].ins.iter().enumerate().map(|(i, q)| q.spend << i).sum(), &s[h].theta, &s[h].pol)); let pins = |h: usize| -> Vec<u64> { s[h].ins.iter().flat_map(|q| if q.spend == 1 { q.coin().lam() } else { Z }).collect() };
    let eb = e_of(&st[1], &pins(1)); let w0 = ladder(e_of(&st[0], &[pins(0), eb.to_vec()].concat()), k, 0); let nt = |h: usize| -> Vec<OutW> { s[h].outs.iter().enumerate().map(|(i, &v)| OutW { note: Note { v, rcm: prf(&s[h].theta, 9, i as u64), pk: s[h].pol, ..Default::default() }, ..Default::default() }).collect() };
    let en = |h: usize| s[h].ins.iter().enumerate().map(move |(l, q)| publish(p, &if q.spend == 1 { q.coin().mk() } else { prf(&th_of(&st[h], &s[h].theta, &w0), 4 | ((h * cl.ins / 2 + l) as u64) << 8, 0) }, ctx.h / p.e));
    let tx = Tx { expiry: p.expiry(ch.tip() / 2 + 1), parts: vec![Part { base: 7, outs: nt(0).iter().chain(&nt(1)).map(|o| (o.note.cm(), [0; 16])).collect(), memo: vec![0; 82], w: w0, anchor: ctx.h as u32, entries: en(0).chain(en(1)).collect(), ..Default::default() }], ..Default::default() };
    let sig = tx.sighash(p); let x = tx.stmt_words(p, &ctx, &sig, 0); let db = db_of(cl, &x); let d = d_of(cl, &x, &db);
    let u = [OFF.wrapping_add(s[0].ins.iter().map(|q| q.spend * q.coin().val()).sum::<u64>()).wrapping_sub(s[0].outs.iter().sum()), OFF]; let (q, mk) = (&s[1].ins[0], s[1].ins[0].coin().mk());
    [0, 1].map(|h| HW { w: Wit { x: x.clone(), ins: s[h].ins.clone(), outs: nt(h), theta: s[h].theta, cap: unary(k), auth: au(h, &msg_of(h, s[h].m, &sig, 0, 0, &eb), &sig), ..Default::default() }, m: s[h].m, u, eb: if h == 0 { eb } else { Z }, db, d,
        p: if q.prev == 1 { [1, mk[0], mk[1], mk[2], mk[3], q.c] } else { [0; 6] }, td: None }) }
fn cpu() -> f64 { std::fs::read_to_string("/proc/thread-self/schedstat").unwrap().split(' ').next().unwrap().parse::<f64>().unwrap() / 1e6 }
type Out = (Option<Vec<u64>>, f64, usize, usize, Vec<Vec<u64>>, Dbg);
fn joint(p: &Params, cl: &Class, ci: &[Circuit; 2], w: &[HW; 2], s: [u64; 2], so: bool, flip: [Option<(usize, usize)>; 2]) -> [Out; 2] { let (a, b) = crate::prove::Link::pair();
    let go = move |me: usize, mut l: crate::prove::Link| rayon::ThreadPoolBuilder::new().num_threads(1).build().unwrap().install(move || { l.flip = flip[me]; let mut d = Dbg { seed_only: so, ..Default::default() }; let t = cpu();
        let o = party(me, ci, hwit(p, cl, &ci[0].sh, me, &w[me]), &[s[me] * so as u64, me as u64, 3, 4], &[s[me]; 4], false, &mut l, &mut d); (o, cpu() - t, l.sent, l.msgs, l.log, d) });
    std::thread::scope(|sc| { let h = sc.spawn(move || go(1, b)); let x = go(0, a); [x, h.join().unwrap()] }) }
fn md(v: &mut Vec<f64>) -> f64 { v.sort_by(|a, b| a.total_cmp(b)); v[v.len() / 2] }
fn xw(w: &[HW; 2]) -> [u64; 8] { let d = w[0].d; [1, d[0], d[1], d[2], d[3], 0, 0, 0] }
/// A fixed test string. Its hash replaces zero as the trapdoor's target, so that the tests can run the simulator.
/// Anyone can therefore forge this prototype's proofs.
const S: [u64; 8] = [3, 1, 4, 1, 5, 9, 2, 6];
fn main() { let a: Vec<String> = std::env::args().collect(); let q = if a[1] == "S" { Params::tps100() } else { Params::tps50k() }; let mut p = Params::new(4, 5, 7, [2, 2, 0, 0, 2, 3, 126], [q.dblk, q.depo, q.dglo, q.ddir, q.dtile]); p.sig = q.sig; p.td = hk("td", &S);
    let cl = Class { ins: a[2].parse().unwrap(), outs: a[3].parse().unwrap(), bus: false }; let (ni, no) = (cl.ins / 2, cl.outs / 2); let mut r = Rng::new(1); let fw = Fw { g: p.sig, set: 0, twice: false }; let sh = Shape::parse(&a[4]);
    let k: Vec<Single> = (0..3).map(|_| Single::new(r.dg(), 0, fw)).collect(); let ck = Single::chain(r.dg(), 1, fw); let two = Policy::new(vec![Leaf::pair(k[0].key.ak, k[1].key.ak)], r.dg()); let twin = Policy::new(ck.policy.leaves.clone(), r.dg());
    let pols = [k[0].pol(), k[1].pol(), two.root(), ck.pol(), twin.root()]; let mut coins: Vec<Coin> = (0..10 * ni).map(|i| { let (nk, pol) = (r.dg(), pols[i / (2 * ni)]); Coin { note: Note { v: 1_000_000 + i as u64 % 2 * 64, rcm: r.dg(), pk: pk(&nk, &pol), ..Default::default() }, nk, pol, ..Default::default() } }).collect();
    let mut ch = Chain::new(&p, &coins.iter().map(|c| (c.note, [0; 16])).collect::<Vec<_>>()); let at: std::collections::HashMap<Dg, Pos> = ch.ar.outs[0].iter().map(|o| (o.x, o.pos)).collect(); for c in &mut coins { c.pos = at[&c.note.cm()]; }
    while ch.lane_c.len() < 7 || ch.anchor().f < ch.lane_c[6].b { let cb = Tx { expiry: ch.tip() as u32 + 1, ..Default::default() }.encode(&p); ch.apply(&Ideal, &Block { txs: vec![cb], ..Default::default() }).unwrap(); }
    // half spending group g of account i, handing 'give' to the other half
    let sp = |i: usize, g: usize, m: u64, give: i64| { let ins: Vec<InW> = coins[(2 * i + g) * ni..][..ni].iter().flat_map(|c| slots(&ch, c, true, 0, &mut Log::default()).unwrap()).collect(); let mut outs = vec![0; no]; outs[0] = (ins.iter().map(|q| q.note.v).sum::<u64>() as i64 - give) as u64; Sp { ins, outs, pol: pols[i], theta: [i as u64, g as u64, 7, 7], m } };
    let (ci, n) = hsetup(&p, &cl, &sh); let jw = build(&p, &ch, &cl, &[sp(0, 0, 0, 500), sp(1, 0, 0, -500)], &|h, m, _| k[h].sign(m)); assert!(hcheck(&p, &cl, &jw).is_empty());
    if a.len() > 6 { let b = Shape::parse(&a[5]); let (c0, n0, _) = setup(&p, &cl, &b); let h = [sp(0, 0, 1, 0), sp(0, 1, 1, 0)];
        let pl = Plan { ins: [&h[0].ins[..], &h[1].ins].concat(), outs: h.iter().flat_map(|s| &s.outs).map(|&v| (OutW { note: Note { v, ..Default::default() }, ..Default::default() }, [0; 16])).collect(), base: 7, k: 2, pol: pols[0], ctx: ch.anchor(), ..Default::default() };
        let tx = Tx { expiry: p.expiry(ch.tip() / 2 + 1), parts: vec![pl.part(&p)], ..Default::default() }; let w = pl.wit(&p, &tx, 0, k[0].sign(&pl.msg(&p, &tx))); let (mut t, mut y0, mut y1, mut x0) = ([vec![], vec![]], vec![], vec![], [0; 8]);
        for i in 0..21 { let u = Instant::now(); let v = payment::leaf::witness(&p, &cl, &c0, &w).0; x0 = v.x; y0.push(prover::prove::prove(&c0, &c0.vk, v, &[i; 4], false).unwrap()); t[0].push(u.elapsed().as_secs_f64() * 1e3);
            let o = joint(&p, &cl, &ci, &jw, [i; 2], false, [None; 2]); y1.push(o[0].0.clone().unwrap()); let u = Instant::now(); assert!(verify(&ci, &xw(&jw), &y1[i as usize]).0); t[1].push(o[0].1 + o[1].1 + u.elapsed().as_secs_f64() * 1e3); }
        eprintln!("wallet proof ms, median: unsplit {:.0} split, both roles and the check {:.0}", md(&mut t[0]), md(&mut t[1])); println!("unsplit circuit {n0:?} nonzero entries {} (halves {} + {}) verifier {:?}", c0.nnz(), ci[0].nnz(), ci[1].nnz(), prover::verify::verify(&c0, &x0, &y0[0]).1);
        // Merges, each with its accumulation, checked by the outer verifier. A merge over one altered child must fail.
        use prover::recursion::*; let d1: Dg = xw(&jw)[1..5].try_into().unwrap(); let leaf: Vec<Agg> = y0.into_iter().map(|proof| Agg { proof, stmt: x0[1..5].try_into().unwrap(), acc: vec![], id: 2, height: 0 }).collect(); let mut bad = y1[0].clone(); bad[300] ^= 1;
        for (k, sh) in [(16, Shape::parse(&a[6])), (2, Shape::parse(&a[7]))] { let r0 = registry(vec![(2, c0.clone())], vec![(4, Node { sh: sh.clone(), k, child: 2, two: false, ib: 2 })]); let r1 = merge::setup(&ci, &sh, k); let mut t = [vec![], vec![]];
            for i in 0..21 { for h in 0..2 { let ix = || (i..i + k).map(|j| j % 21); let u = Instant::now(); let o = if h == 0 { aggregate(&r0, 4, &ix().map(|j| &leaf[j]).collect::<Vec<_>>(), false) } else { merge::merge(&r1, &ci, &ix().map(|j| (d1, &y1[j][..])).collect::<Vec<_>>()) }.unwrap(); t[h].push(u.elapsed().as_secs_f64() * 1e3);
                let r = [&r0, &r1][h]; assert!(verify_agg(r, &o, 1)); let mut x = o; x.acc[5] ^= 1; assert!(!verify_agg(r, &x, 1)); } }
            let mut ch = vec![(d1, &y1[0][..]); k]; ch[1].1 = &bad; assert!(merge::merge(&r1, &ci, &ch).is_none());
            // A proof on an invalid witness, with v2 moved so that its last check holds. The circuit is met, and the outer verifier refuses the folded claim.
            if k == 2 { let mut w = jw.clone(); w[1].u[0] ^= 1; let y = joint(&p, &cl, &ci, &w, [1, 2], false, [None; 2])[0].0.clone().unwrap(); assert!(!verify(&ci, &xw(&w), &y).0);
                let gap = |d: F| { *SHIFT.lock().unwrap() = d; let mut c = Cx::native(); let (key, x) = (c.cd(&key2(&ci)), std::array::from_fn(|i| c.ck(xw(&w)[i + 1]))); verify_in(&mut c, &ci, key, &x, &y).gap };
                let (g0, g1) = (gap(F::ZERO), gap(F::ONE)); assert!(gap(g0 * (g0 + g1).inv()).is_zero()); let ch = vec![(d1, &y[..]); k]; let go = |r: &Registry| verify_agg(r, &merge::merge(r, &ci, &ch).unwrap(), 1);
                let o = [go(&r1), without(&["merge.fold"], || go(&merge::setup(&ci, &sh, k)))]; *SHIFT.lock().unwrap() = F::ZERO; assert!(o == [false, true]); println!("merge over a false matrix claim accepted {}, without the check of the fold {}", o[0], o[1]); }
            println!("{k}-to-1 merge, bits {:.1}: calls unsplit {} split {}", sh.bits(), r0.n[4].hash, r1.n[4].hash); eprintln!("{k}-to-1 merge ms, median: unsplit {:.0} split {:.0}", md(&mut t[0]), md(&mut t[1])); } return; }
    if a.len() > 5 { include!("soundness.in"); return; }
    let mut m = [vec![], vec![], vec![], vec![]]; for it in 0..21 { let o = joint(&p, &cl, &ci, &jw, [it; 2], false, [None; 2]); let y = o[0].0.as_ref().unwrap(); let t = Instant::now(); let (ok, cn) = verify(&ci, &xw(&jw), y); assert!(ok);
        let v = t.elapsed().as_secs_f64() * 1e3; for (i, v) in [o[0].1, o[1].1, v, o[0].1 + o[1].1 + v].iter().enumerate() { m[i].push(*v); }
        if it == 20 { eprintln!("{} ({},{}) ms, medians of A, B, the check, all three: {:.0?}", a[1], cl.ins, cl.outs, m.iter_mut().map(md).collect::<Vec<_>>()); println!("{} ({},{}) bits {:.1} cap/half {} A {:?} B {:?} bytes {} A->B {} B {} msgs, B->A {} B verifier {:?}", a[1], cl.ins, cl.outs, sh.bits(), sh.cap() - sh.zb() - 1, n[0], n[1], y.len() * 8, o[0].2, o[0].3, o[1].2, cn); } } }
fn solve2(v: &[F], ts: &[F]) -> Vec<Vec<bool>> { let top = |x: &F| (0..192).rev().find(|&i| x.0[i / 64] >> (i % 64) & 1 == 1); let mut piv: Vec<Option<(F, Vec<bool>)>> = vec![None; 192];
    let red = |piv: &Vec<Option<(F, Vec<bool>)>>, x: &mut F, c: &mut Vec<bool>| loop { let t = top(x)?; match &piv[t] { Some((y, d)) => { *x += *y; for (a, b) in c.iter_mut().zip(d) { *a ^= b; } } None => return Some(t) } };
    for (k, e) in v.iter().enumerate() { let (mut x, mut c) = (*e, vec![false; v.len()]); c[k] = true; if let Some(t) = red(&piv, &mut x, &mut c) { piv[t] = Some((x, c)); } }
    ts.iter().map(|t| { let (mut x, mut c) = (*t, vec![false; v.len()]); assert!(red(&piv, &mut x, &mut c).is_none()); c }).collect() }
fn gauss(m: &mut Vec<Vec<u64>>, n: usize) { for i in 0..n { let k = (i..m.len()).find(|&k| m[k][i] != 0).unwrap(); m.swap(i, k); let v = kinv(m[i][i]); for x in m[i].iter_mut() { *x = kmul(*x, v); }
    for k in 0..m.len() { if k != i { let (u, mi) = (m[k][i], m[i].clone()); for (x, y) in m[k].iter_mut().zip(mi) { *x ^= kmul(u, y); } } } } }
