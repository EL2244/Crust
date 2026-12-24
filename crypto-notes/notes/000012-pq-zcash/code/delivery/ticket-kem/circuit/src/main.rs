//! The sender's relation Rel_S of the ticket KEM (main variant), proved together with a payment. F is BLAKE3.
//! Usage: ticket-circuit test | sizes | time
mod host; mod product;
use base::*; use payment::{leaf::{dv, Wit}, schedule::Params, tx::stmt_hash}; use product::*;
use prover::{circuit::*, prove::{prove, prove_dbg, Dbg}, verify::verify}; use std::{sync::Arc, time::Instant};

const TAG: u64 = 100; // the tweak domain of this circuit's unkeyed chains, each with a start key of its own
const OMEGA: [&str; 7] = ["tk.omega0", "tk.omega1", "tk.omega2", "tk.omega3", "tk.omega4", "tk.omega5", "tk.omega6"];
fn levels(n: usize) -> Vec<usize> { let (l, m0) = match n { 64 => (5, 22), 128 => (6, 23), _ => (7, 23) }; (0..l).map(|j| if j == 0 { 2 * m0 } else { 24 }).collect() }

/// The sender's witness, and the context: id (4 words), slot (1), hint and ct (463 bits in 8) and g (4).
#[derive(Clone)] struct Sender { key: Dg, salt: Dg, p: Vec<i64>, w: Vec<[u64; 4]>, x: Vec<[u64; 4]>, phi: [u64; 4], gamma: Dg, tb: Table, ctx: [u64; 17] }
const SLOT: usize = 4;

// The hashes outside the circuit, as the validator and the payee compute them.
fn com_p(s: &Sender) -> Vec<u64> { let pad = |i: u64| keyed(&s.key, &[&[i][..], &s.salt].concat());
    (0..3).flat_map(|i| keyed(&s.key, &[i])).chain(pack_product(&s.p).chunks(4).enumerate().flat_map(|(i, c)| { let m = pad(i as u64); [0, 1, 2, 3].map(|j| c[j] ^ m[j]) })).collect() }
fn varpi(s: &Sender) -> Dg { hchain("tk.pw", TAG, &[&s.tb.pack()[..], &s.gamma].concat()) }
fn digest(s: &Sender) -> Dg { hchain("tk.dg", TAG, &[&com_p(s)[..], &s.salt, &pack_values(&s.x), &pack_values(&[s.phi]), &varpi(s), &[s.ctx[SLOT]]].concat()) }
fn omega(lv: &[usize], w: &[[u64; 4]]) -> Dg { let (mut o, mut e) = (vec![], 0); for (j, &k) in lv.iter().enumerate() { o = hchain(OMEGA[j], TAG, &[o, pack_values(&w[e..e + k])].concat()).to_vec(); e += k; } o.try_into().unwrap() }
fn tag(lv: &[usize], s: &Sender, cm: &Dg) -> Dg { let p = pack_product(&s.p); let bar: Vec<u64> = (19..25).map(|j| p[4 * j + s.ctx[SLOT] as usize % 4]).collect();
    keyed(&s.key, &[&bar[..], &omega(lv, &s.w), &pack_values(&[s.phi]), &varpi(s), cm, &s.ctx].concat()) }
fn statement(tx: &Dg, dg: &Dg, ctx: &[u64], tag: &Dg) -> Dg { hchain("tk.stmt", TAG, &[&tx[..], dg, ctx, tag].concat()) }
fn payee_cm(w: &Wit) -> Dg { w.x[w.x.len() - 4..].try_into().unwrap() }

/// The circuit. It publishes a digest of (tx, dg, ctx, tag), and returns the number of calls in each part.
fn rel_s(c: &mut Cx, g: &Product, rg: &Arc<prover::region::Region>, inputs: &[u64], s: &Sender, pp: &Params, pay: &Wit) -> Vec<(&'static str, usize)> {
    let io = c.region(rg, inputs); let at = |w: u32, n: usize| &io[w as usize..w as usize + n]; let n: usize = g.levels.iter().sum();
    let (mut parts, mut last) = (vec![], 0); let mut mark = |c: &Cx, name| { parts.push((name, c.n.hash - last)); last = c.n.hash; };
    let (tx, cm) = host::host(c, pp, pay); mark(c, "payment");
    let (key, salt) = (c.digest(&s.key), c.digest(&s.salt)); let ctx: Vec<Kv> = s.ctx.iter().map(|v| c.word(*v)).collect(); let phi: Vec<Kv> = pack_values(&[s.phi]).iter().map(|v| c.word(*v)).collect();
    let mut cp = vec![]; for i in 0..3 { let k = [c.ck(i)]; cp.extend(keyed_in(c, &key, &[A::W(&k)]).1); } mark(c, "Inj");
    for i in 0..48 { let k = [c.ck(i)]; let m = keyed_in(c, &key, &[A::W(&k), A::W(&salt)]).1; cp.extend((0..4).map(|j| m[j].xor(&io[g.p as usize + 4 * i as usize + j]))); } mark(c, "Prg");
    let vp = hchain_in(c, "tk.pw", TAG, &[A::W(at(g.table, TABLE_WORDS)), A::N(&s.gamma)]).1; mark(c, "varpi");
    let dg = hchain_in(c, "tk.dg", TAG, &[A::W(&cp), A::W(&salt), A::W(at(g.x, value_words(n))), A::W(&phi), A::W(&vp), A::W(&ctx[SLOT..SLOT + 1])]).1; mark(c, "dg");
    let mut om = vec![]; for (j, &k) in g.levels.iter().enumerate() { om = hchain_in(c, OMEGA[j], TAG, &[A::W(&om), A::W(at(g.w[j], value_words(k)))]).1.to_vec(); } mark(c, "Omega");
    let b = c.bits(&ctx[SLOT], 0, 8); let word = |k: usize| -> Vec<Kv> { (19..25).map(|j| io[g.p as usize + 4 * j + k].clone()).collect() };
    let (u, v) = (sel(c, &b[0], &word(0), &word(1)), sel(c, &b[0], &word(2), &word(3))); let bar = sel(c, &b[1], &u, &v);
    let tg = keyed_in(c, &key, &[A::W(&bar), A::W(&om), A::W(&phi), A::W(&vp), A::W(&cm), A::W(&ctx)]).1; mark(c, "Tag");
    let d = hchain_in(c, "tk.stmt", TAG, &[A::W(&tx), A::W(&dg), A::W(&ctx), A::W(&tg)]).1; mark(c, "statement");
    c.publish(&dv(&d)); mark(c, "trapdoor"); parts }

fn pw(mut x: u128, mut e: u64, n: u128) -> u128 { let mut r = 1; while e > 0 { if e & 1 == 1 { r = r * x % n; } x = x * x % n; e >>= 1; } r }
fn prime(n: u64) -> bool { let s = (n - 1).trailing_zeros(); [2, 3, 5, 7, 11, 13, 17].iter().all(|&a| { let mut x = pw(a, (n - 1) >> s, n as u128); x == 1 || (0..s).any(|_| { let y = x; x = x * x % n as u128; y == n as u128 - 1 }) }) }
/// A random key path and tree path, their product, and their values at a uniform challenge.
fn honest(n: usize, r: &mut Rng) -> Sender { let nw: usize = levels(n).iter().sum();
    let l = [0; 4].map(|_| loop { let l = (1 << 41) + 512 * r.below(1 << 32) + 1; if prime(l) { break l; } });
    let c = l.map(|l| loop { let c = pw(r.below(l) as u128, (l - 1) / 512, l as u128); if pw(c, 256, l as u128) == l as u128 - 1 { break c; } });
    let pows: Vec<Vec<i128>> = (0..4).map(|t| (0..256).map(|e| pw(c[t], e, l[t] as u128) as i128).collect()).collect();
    let ev = |f: &Vec<i64>| -> [u64; 4] { std::array::from_fn(|t| (0..256).map(|i| f[i] as i128 * pows[t][i]).sum::<i128>().rem_euclid(l[t] as i128) as u64) };
    let mut poly = |f: fn(u64) -> i64| -> Vec<Vec<i64>> { (0..nw).map(|_| (0..64).flat_map(|_| r.dg().map(f)).collect()).collect() };
    let (w, x) = (poly(|v| 2 * (v % (1 << 24)) as i64 + 1 - (1 << 24)), poly(|v| (v % 128) as i64 - 64)); let mut p = vec![0i64; 256];
    for (a, b) in w.iter().zip(&x) { for i in 0..256 { for j in 0..256 { if i + j < 256 { p[i + j] += a[i] * b[j] } else { p[i + j - 256] -= a[i] * b[j] } } } }
    let tb = Table { l, lo: std::array::from_fn(|t| std::array::from_fn(|a| pows[t][a] as u64)), hi: std::array::from_fn(|t| std::array::from_fn(|a| pows[t][16 * a] as u64)) };
    let mut ctx: [u64; 17] = std::array::from_fn(|_| r.dg()[0]); ctx[SLOT] = r.below(n as u64);
    Sender { key: r.dg(), salt: r.dg(), p, w: w.iter().map(ev).collect(), x: x.iter().map(ev).collect(), phi: l.map(|l| r.below(l)), gamma: r.dg(), tb, ctx } }

/// The two-level shape with the fewest openings that holds this many blocks at a round error of 2^-128, with 2^d symbols in each stratum of level 0.
fn shape(blocks: usize, d: usize) -> String { let n = blocks + 65; let (nb, nf) = (n.next_power_of_two().trailing_zeros(), n.div_ceil(4));
    let f = |t0, t1| format!("{nb},50,1,1,8,0,{nf},6,{d},{t0},18,4,12,{t1},19@40"); let ok = |s: String| Shape::parse(&s).bits() >= 128.;
    let t0 = (20..64).find(|&t| ok(f(t, 40))).unwrap(); f(t0, (15..40).find(|&t| ok(f(t0, t))).unwrap()) }
struct Built { g: Product, rg: Arc<prover::region::Region>, ci: Circuit, parts: Vec<(&'static str, usize)> }
fn build(n: usize, s: &Sender, pp: &Params, pay: &Wit, d: usize) -> Built { let mut g = Product::new(&levels(n)); let wide = Shape::parse(&shape(1983, 12)); g.r.place(&wide);
    let mut c = Cx::native(); rel_s(&mut c, &g, &Arc::new(g.r.clone()), &g.inputs(&s.p, &s.w, &s.x, &s.tb), s, pp, pay); let sh = Shape::parse(&shape(g.r.nblk + c.n.hash, d));
    g.r.place(&sh); let rg = Arc::new(g.r.clone()); let mut c = Cx::new(Mode::Setup, &sh); let parts = rel_s(&mut c, &g, &rg, &g.inputs(&s.p, &s.w, &s.x, &s.tb), s, pp, pay); Built { g, rg, ci: c.finish().1.unwrap(), parts } }
fn witness(b: &Built, inputs: &[u64], s: &Sender, pp: &Params, pay: &Wit) -> Witness { let mut c = Cx::new(Mode::Witness, &b.ci.sh); rel_s(&mut c, &b.g, &b.rg, inputs, s, pp, pay); c.finish().0 }
fn public(d: &Dg) -> [u64; 8] { [1, d[0], d[1], d[2], d[3], 0, 0, 0] }
/// mean bytes, verifier's calls, and mean ms to prove (with the witness) and to verify, over 20 proofs after one warm-up
fn measure(ci: &Circuit, wit: impl Fn() -> Witness) -> (usize, usize, f64, f64) { let (mut by, mut h, mut tp, mut tv) = (0, 0, 0., 0.);
    for i in 0..21 { let t = Instant::now(); let w = wit(); let x = w.x; let p = prove(ci, &ci.vk, w, &[i, 1, 2, 3], false).unwrap(); let a = t.elapsed().as_secs_f64();
        let t = Instant::now(); let (ok, n) = verify(ci, &x, &p); assert!(ok); if i > 0 { by += 8 * p.len(); h = n.hash; tp += a; tv += t.elapsed().as_secs_f64(); } } (by / 20, h, tp * 50., tv * 50.) }

fn sizes(time: bool) { for (name, q) in [("100 per second", Params::tps100()), ("50,000 per second", Params::tps50k())] { let (pp, pay) = host::sample(&q);
    let row = |what: String, ci: &Circuit, m: (usize, usize, f64, f64)| if time { println!("{name}, {what}: prove {:.0} ms, verify {:.1} ms", m.2, m.3) }
        else { println!("{name}, {what}: room {}, bits {:.1}, kB {:.0}, verifier calls {}", ci.sh.cap() - ci.sh.zb() - 1, ci.sh.bits(), m.0 as f64 / 1e3, m.1) };
    let calls = { let mut c = Cx::native(); payment::leaf::leaf(&mut c, &pp, &host::CLASS, &pay); c.n.hash }; let ci = payment::leaf::setup(&pp, &host::CLASS, &Shape::parse(&shape(calls, 12))).0;
    row(format!("payment alone, blocks {calls}"), &ci, measure(&ci, || payment::leaf::witness(&pp, &host::CLASS, &ci, &pay).0));
    for n in [64, 128, 256] { let s = honest(n, &mut Rng::new(n as u64)); let b = build(n, &s, &pp, &pay, 12); let total = b.g.r.nblk + b.parts.iter().map(|x| x.1).sum::<usize>();
        row(format!("N = {n}, blocks {total}, added {}", total - calls), &b.ci, measure(&b.ci, || witness(&b, &b.g.inputs(&s.p, &s.w, &s.x, &s.tb), &s, &pp, &pay)));
        if !time { println!("  levels {:?}; arithmetic: blocks {}, constraints of 64 bits {}; calls {:?}", b.ci.sh.lv.iter().map(|v| (v.k, v.d, v.t, v.g)).collect::<Vec<_>>(), b.g.r.nblk, b.g.r.rows.len(), b.parts); } } } }

fn test() { let (pp, pay) = host::sample(&Params::tps100()); let (tx, cm) = (stmt_hash(&pay.x), payee_cm(&pay));
    let (all, mut same, mut hit) = (host::altered(&pay), 0, std::collections::BTreeMap::new());
    for w in &all { let want = payment::leaf::check(&pp, &host::CLASS, w).err().unwrap_or_default(); let mut c = Cx::native(); host::host(&mut c, &pp, w); let got = failed(); same += (got == want && c.ok == got.is_empty()) as usize; for f in &got { let e = hit.entry(*f).or_insert((99, w)); if got.len() < e.0 { *e = (got.len(), w); } } }
    println!("altered payments on which Host fails the same checks as the shared circuit: {same} of {}\nchecks that failed: {}", all.len(), hit.keys().copied().collect::<Vec<_>>().join(" "));
    for n in [64, 128, 256] { let mut r = Rng::new(7 + n as u64); let s = honest(n, &mut r); let b = build(n, &s, &pp, &pay, 12); let (g, lv) = (&b.g, levels(n));
        let inp = |s: &Sender| g.inputs(&s.p, &s.w, &s.x, &s.tb); let arith = |mut w: Vec<u64>| g.r.run(&mut w).1; let proof = |i: &[u64], s: &Sender, pay: &Wit| prove(&b.ci, &b.ci.vk, witness(&b, i, s, &pp, pay), &[9; 4], false);
        // a prover that does not stop at a false witness; true if the verifier refuses its proof
        let refused = |i: &[u64], s: &Sender, pay: &Wit| { let w = witness(&b, i, s, &pp, pay); let x = w.x; !verify(&b.ci, &x, &prove_dbg(&b.ci, &b.ci.vk, w, &[9; 4], false, &mut Dbg { force: true, ..Default::default() }).unwrap()).0 };
        let say = |what: &str, ok: usize, all: usize| { println!("N = {n}: {what}: {ok} of {all}"); assert_eq!(ok, all, "{what}"); };
        let good = statement(&tx, &digest(&s), &s.ctx, &tag(&lv, &s, &cm)); let p = proof(&inp(&s), &s, &pay).unwrap();
        say("honest proof verifies on the statement computed outside the circuit", verify(&b.ci, &public(&good), &p).0 as usize, 1);
        let flip = |d: &Dg| [d[0] ^ 1, d[1], d[2], d[3]]; let mut c2 = s.ctx; c2[6] ^= 1; let (dg, tg) = (digest(&s), tag(&lv, &s, &cm));
        say("the same proof fails on another transaction, digest, context or tag", [statement(&flip(&tx), &dg, &s.ctx, &tg), statement(&tx, &flip(&dg), &s.ctx, &tg), statement(&tx, &dg, &c2, &tg), statement(&tx, &dg, &s.ctx, &flip(&tg))].iter().filter(|d| !verify(&b.ci, &public(d), &p).0).count(), 4);
        let slots = (0..4).filter(|&k| { let mut t = s.clone(); t.ctx[SLOT] = k; witness(&b, &inp(&t), &t, &pp, &pay).x == public(&statement(&tx, &digest(&t), &t.ctx, &tag(&lv, &t, &cm))) }).count(); say("circuit and outside hashes agree on each slice", slots, 4);
        let mut t = s.clone(); t.p[41] += 1 << 19; say("shifted product: no proof, and a forced one is refused", (proof(&inp(&t), &t, &pay).is_none() && refused(&inp(&t), &t, &pay) && !refused(&inp(&s), &s, &pay)) as usize, 1);
        for k in 0..4 { let l = t.tb.l[k] as u128; let d = (t.tb.lo[k][9] as u128 * t.tb.hi[k][2] as u128 % l << 19) % l * pw(t.x[0][k] as u128, l as u64 - 2, l) % l; t.w[0][k] = ((t.w[0][k] as u128 + d) % l) as u64; }
        let payee = Sender { w: s.w.clone(), ..t.clone() }; let p = proof(&inp(&t), &t, &pay).unwrap();
        say("shifted product with patched values: proof verifies, and its tag is not the payee's", (verify(&b.ci, &public(&statement(&tx, &digest(&t), &t.ctx, &tag(&lv, &t, &cm))), &p).0 && tag(&lv, &t, &cm) != tag(&lv, &payee, &cm)) as usize, 1);
        say("forced proof refused, on an altered payment for each check that failed", hit.values().filter(|w| refused(&inp(&s), &s, w.1)).count(), hit.len());
        // every input word that the arithmetic reads, with one bit flipped in a lane that is in use
        let w0 = inp(&s); let hints = (g.q..g.q2 + 52).filter(|&i| { let mut w = w0.clone(); w[i as usize] ^= 1 << (16 * r.below(4)); !arith(w) }).count(); say("flipped bit of a quotient or remainder rejected", hints, (g.q2 + 52 - g.q) as usize);
        let vals = (0..200).filter(|i| { let mut t = s.clone(); let (k, e) = (r.below(4) as usize, r.below(t.w.len() as u64) as usize); let bit = 1u64 << r.below(41);
            match i % 5 { 0 => t.p[r.below(256) as usize] ^= 1 << r.below(47), 1 => t.w[e][k] ^= bit, 2 => t.x[e][k] ^= bit, 3 => t.tb.lo[k][e % 16] ^= bit, _ => t.tb.hi[k][e % 16] ^= bit } !arith(inp(&t)) }).count(); say("flipped bit of a value rejected, with fresh hints", vals, 200);
        // the largest values that the formats allow, and arbitrary tables: the constraints hold exactly when (S2) does
        let top = (1 << FB) - 1; let (mut same, mut yes) = (0, 0);
        for i in 0..200 { let mut t = s.clone(); let v = |r: &mut Rng| match i % 3 { 0 => top, 1 => top * r.below(2), _ => r.below(top + 1) };
            for k in 0..4 { t.tb.l[k] = if i % 2 == 0 { (1 << 41) + 1 } else { (1 << 41) + r.below(1 << 41) | 1 }; for a in 0..16 { t.tb.lo[k][a] = v(&mut r); t.tb.hi[k][a] = v(&mut r); } for e in 0..t.w.len() { t.w[e][k] = v(&mut r); t.x[e][k] = v(&mut r); } }
            for c in &mut t.p { *c = match i % 4 { 0 => -(1 << 47), 1 => (1 << 47) - 1, _ => r.below(1 << 48) as i64 - (1 << 47) }; }
            if i % 8 < 6 { for k in 0..4 { let l = t.tb.l[k] as i128; (t.w[0][k], t.x[0][k]) = (0, 1);
                let left: i128 = (0..256).map(|j| (t.p[j] as i128 * t.tb.lo[k][j % 16] as i128).rem_euclid(l) * t.tb.hi[k][j / 16] as i128 % l).sum(); t.w[0][k] = (left - t.w.iter().zip(&t.x).map(|(w, x)| w[k] as i128 * x[k] as i128 % l).sum::<i128>()).rem_euclid(l) as u64; } }
            let h = holds(&t.p, &t.w, &t.x, &t.tb); same += (h == arith(inp(&t))) as usize; yes += h as usize; }
        say(&format!("extreme values, {yes} of them satisfying (S2): constraints agree with the integers"), same, 200); } }

fn main() { match std::env::args().nth(1).as_deref() { Some("test") => test(), Some("time") => sizes(true), _ => sizes(false) } }
