//! The wallet relation: honest payments under each kind of authorization, and cheating hosts.
use auth::coded::Set; use base::{without, Rng}; use payment::tx::ladder; use prover::{circuit::Shape, field::{kinv, kmul}, hash::h}; use seed_proof::{prove::*, wallet::*, *};
fn outs(r: &mut Rng, a: u64, b: u64) -> [(Dg, Dg, u64); 2] { [(r.dg(), r.dg(), a), (r.dg(), r.dg(), b)] }
#[test] fn honest() { let (tt, set) = (target(), Set::parse("4,3,3,4,2,70,2,0/2"));
    for (nm, k, second) in [("main", Kind::Device(33), false), ("host-key", Kind::HostKey(33), false), ("walk", Kind::Walk, false), ("tree", Kind::Tree(set.clone()), false), ("both, device", Kind::Both(33, set.clone()), false), ("both, tree", Kind::Both(33, set), true)] {
        for n in [1, 2] { let mut r = Rng::new(n as u64); let a = Account::new(&k, &r.dg(), second); let (ch, v) = aged(&a, n, &mut r); let w = a.pay(&ch, &tt, &v, outs(&mut r, 300_000, 100_000), &r.dg(), Build::default()).unwrap().2; let c = check(&ch.p, &k, &tt, &w); println!("{nm}, {n} real inputs: {} {:?}", c.0, c.1); assert!(c.0); } } }
#[test] fn history() { let (tt, k, mut r) = (target(), Kind::Device(33), Rng::new(5)); let seed = r.dg(); let a = Account::new(&k, &seed, false); let (mut ch, v) = aged(&a, 2, &mut r);
    // spend the first note to the account itself; a test block also files checkpoints of both
    let own = Note { r: r.dg(), psi: r.dg(), v: 200_000, ..Default::default() }; let (x, _, w) = a.pay(&ch, &tt, &v[..1], [(a.address(&own.r), own.psi, own.v), (r.dg(), r.dg(), 0)], &r.dg(), Build::default()).unwrap(); assert!(check(&ch.p, &k, &tt, &w).0);
    let (f, mut y) = (ch.anchor().f, x.clone()); let ck = checkpoint(&a.keys.mk(&a.rho(&v[1])), f, 1); y.parts[0].outs[1].0 = ck; y.parts[0].outs.push((checkpoint(&a.keys.mk(&a.rho(&v[0])), f, 1), [0; 16])); block(&mut ch, vec![], Some(&y)).unwrap(); println!("the same nullifiers again conflict: {}", ch.conflicts(&x)); assert!(ch.conflicts(&x));
    for _ in 0..12 { block(&mut ch, vec![], None).unwrap(); } let own = Note { pos: ch.find(&a.cm(&own))[0], ..own }; let old = Note { ck: Some((f, 1, ch.find(&ck)[0])), ..v[1] };
    let ck0 = checkpoint(&a.keys.mk(&a.rho(&v[0])), f, 1); let spent = Note { ck: Some((f, 1, ch.find(&ck0)[0])), ..v[0] }; let b = Account { force: true, ..Account::new(&k, &seed, false) };
    let c = check(&ch.p, &k, &tt, &b.pay(&ch, &tt, &[spent], outs(&mut r, 200_000, 0), &r.dg(), Build::default()).unwrap().2); println!("spent note: has a witness {}; forced, fails {:?}", a.input(&ch, &spent).is_some(), c.1); assert!(!c.0);
    let w = a.pay(&ch, &tt, &[own, old], outs(&mut r, 300_000, 100_000 - own.pos.amt), &r.dg(), Build::default()).unwrap().2; let c = check(&ch.p, &k, &tt, &w); println!("an output of that payment and a note from its checkpoint: {} {:?}", c.0, c.1); assert!(c.0); }
#[test] fn cheating() { let (tt, k, mut r) = (target(), Kind::Device(33), Rng::new(6)); let a = Account::new(&k, &r.dg(), false); let (ch, v) = aged(&a, 3, &mut r); let (p, third) = (&ch.p, 400_000 / 3);
    let pay = |n: &[Note], o, th| a.pay(&ch, &tt, n, o, &th, Build::default()).unwrap(); let o = outs(&mut r, third, third); let (x, tag, w) = pay(&v[..2], o, r.dg()); let (x2, _, w2) = pay(&v[..2], outs(&mut r, third + 1, third - 1), w.theta); let w3 = pay(&v[1..], o, w.theta).2;
    let ci = |off: &[&str]| without(off, || setup(p, &k, &tt, &Shape::parse("10,50,1,1,8,0,256,6,10,57,10,4,10,32,10"))); let real = |off: &[&str], w: &Wit| without(off, || { let c = ci(off); let (y, pr) = prove_wallet(p, &k, &tt, &c, w, 1); prover::verify::verify(&c, &y, &pr).0 && y[1..5] == digest(&w.x) });
    assert!(real(&[], &w)); let thief = Account::new(&k, &r.dg(), false); let cx = ch.anchor();
    let stolen = sign(33, &thief.keys, &tt, &sighash(p, &x), [a.rho(&v[0]), a.rho(&v[1])], Build::default()).unwrap().words;
    let l: Vec<(&str, Wit, Vec<&str>)> = vec![("wrong tag", Wit { x: public(p, &cx, &x, tag ^ 1), ..w.clone() }, vec!["w.tag"]),
        ("approval of another payment", Wit { reply: w.reply.clone(), x: public(p, &cx, &x2, tag), ..w2.clone() }, vec!["w.m"]),
        ("notes that the input digest does not list", { let mut y = w3.clone(); y.x[18..22].copy_from_slice(&w.x[18..22]); y }, vec!["w.pin"]),
        ("a listed note under another note's key", { let mut y = w.clone(); y.reply = sign(33, &a.keys, &tt, &sighash(p, &x), [a.rho(&v[0]), a.rho(&v[2])], Build::default()).unwrap().words; let e = entry(p, &a.keys.mk(&a.rho(&v[2])), cx.h / p.e); y.x[36..46].copy_from_slice(&e.words()); y.ins[1] = payment::leaf::InW { look: w3.ins[1].look.clone(), ..y.ins[1].clone() }; y }, vec!["w.rho"]),
        ("another account's proof", Wit { x: public(p, &cx, &x, stolen[12] as u8), reply: stolen, ..w.clone() }, vec![]),
        ("more value out", { let mut y = w.clone(); y.x[2] = y.x[2].wrapping_sub(1); y }, vec!["balance"]), ("another nullifier", { let mut y = w.clone(); y.x[26] ^= 1; y }, vec!["nf.now"])];
    for (nm, y, off) in l { let c = check(p, &k, &tt, &y); let (with, wo) = (real(&[], &y), !off.is_empty() && real(&off, &y)); println!("{nm}: fails {:?}; real proof {with}, and {wo} without {off:?}", c.1); assert!(!c.0 && !with && wo == !off.is_empty()); }
    let ok = a.approve(33, p, &tt, &x, &w.theta, 2, &v[1..], Build::default()).is_some(); println!("approval with an input digest that lists other notes: {ok}"); assert!(!ok); }
/// Cheating witnesses for the ledger's checks. Each fails one check alone, and a real proof accepts it once the check is removed.
#[test] fn each_check() { let (tt, k, mut r) = (target(), Kind::Device(33), Rng::new(8)); let a = Account::new(&k, &r.dg(), false); let (ch, v) = aged(&a, 2, &mut r); let (p, theta) = (&ch.p, r.dg());
    let pay = |n: &[Note], x: u64, y: u64| a.pay(&ch, &tt, n, outs(&mut Rng::new(1), x, y), &theta, Build::default()).unwrap().2; let w = pay(&v, 300_000, 100_000); let with = |f: &dyn Fn(&mut Wit)| { let mut y = w.clone(); f(&mut y); y };
    let used: Vec<usize> = (0..p.k).filter(|&q| w.ins[0].look[q].used == 1).collect(); let (q0, qi) = (used[0], *used.iter().find(|&&q| w.ins[0].look[q].inner == 1).unwrap()); let tid = w.ins[0].recs[qi].tid;
    let only = |y: &mut Wit, q: usize| for (i, l) in y.ins[0].look.iter_mut().enumerate() { if i != q { l.used = 0; } };
    // the value b x + (1 + b) y that a selector gives when it is not a bit, and the input digest under any selectors
    let mix = |b: u64, x: &Dg, y: &Dg| -> Dg { std::array::from_fn(|i| x[i] ^ kmul(b, x[i] ^ y[i])) };
    let pin_for = |g: &[u64; 8], l: [Dg; 2]| { let e = h((0..8).fold(ledger(L_PIN, 0), |t, j| t ^ kmul(g[j], 1 << j)), &theta, &join(&l[0], &l[1])); (0..8).rev().fold(e, |c, j| mix(g[j], &ladder(c, j + 1, j), &e)) };
    let cap = |g: [u64; 8]| with(&|y| { y.cap = g; y.x[18..22].copy_from_slice(&pin_for(&g, [a.id(&v[0]), a.id(&v[1])])); });
    let l: Vec<(&str, &str, Wit)> = vec![
        ("a note that was never made", "in.incl", pay(&[Note { psi: [9; 4], ..v[0] }, v[1]], 300_000, 100_000)),
        ("an input that counts twice", "in.real", { let mut y = pay(&v, 300_000, 300_000); y.ins[0].real = 2; let pin = pin_for(&y.cap, [mix(2, &Z, &a.id(&v[0])), a.id(&v[1])]); y.x[18..22].copy_from_slice(&pin);
            let key = mix(2, &h(ledger(L_DUM, 0), &theta, &join(&pin, &Z)), &a.keys.mk(&a.rho(&v[0]))); y.x[26..36].copy_from_slice(&entry(p, &key, ch.anchor().h / p.e).words()); y }),
        ("no search for the nullifiers", "in.frontier", with(&|y| only(y, p.k))),
        ("the oldest record left out", "look.start", with(&|y| y.ins[0].look[q0].used = 0)),
        ("a record stretched to the frontier", "in.cover.root", with(&|y| { only(y, q0); y.ins[0].recs[q0].b = y.x[3]; })),
        ("the same, with no path to the directory", "look.cover", with(&|y| { only(y, q0); y.ins[0].recs[q0].b = y.x[3]; y.ins[0].cover = 0; })),
        ("one search that jumps to the frontier", "look.used", with(&|y| { only(y, q0); y.ins[0].look[q0].used = 1 << 20; })),
        ("a search in another set", "look.root", with(&|y| y.ins[0].look[q0].w.path[0].1[0][0] ^= 1)),
        ("a search under another era's nullifier", "look.id", with(&|y| y.ins[0].eras = y.ins[0].eras.map(|e| e + 5))),
        ("a gap above the key", "look.lo", with(&|y| y.ins[0].look[q0].w.gap += 1)),
        ("a mix of two eras", "look.era", with(&|y| { let i = &mut y.ins[0]; i.eras = [(tid >> 8) + 5, (tid >> 8) + 6]; let e = i.eras.map(|e| e << 8 | 1); for (l, r) in i.look.iter_mut().zip(&i.recs) { if l.inner == 1 { l.era = kmul(r.tid ^ e[0], kinv(e[0] ^ e[1])); } } })),
        ("another nullifier for the next era", "nf.next", with(&|y| { y.x[0] = 1; y.x[32] ^= 1; let n = nf(&a.keys.mk(&a.rho(&v[1])), y.x[4] + 1); y.x[42..46].copy_from_slice(&n); })),
        ("another label", "nf.labels", with(&|y| y.x[30] ^= 1)),
        ("a negative output", "out.v", pay(&v, 500_000, 100_000u64.wrapping_neg())),
        ("another output", "out.cm", with(&|y| y.x[46] ^= 1)),
        ("a first output below the highest fee", "cap.covered", pay(&v, 1, 399_999)),
        ("a fee chain with a gap", "cap.monotone", cap([1, 0, 0, 0, 0, 0, 0, 0])), ("a fee chain under the sighash's tweak", "cap.bit", cap([0, 0, 0, 0, 0, 0, 0, 2]))];
    let real = |off: &[&str], w: &Wit| without(off, || { let c = setup(p, &k, &tt, &Shape::parse("10,50,1,1,8,0,256,6,10,57,10,4,10,32,10")); let (y, pr) = prove_wallet(p, &k, &tt, &c, w, 1); prover::verify::verify(&c, &y, &pr).0 && y[1..5] == digest(&w.x) });
    let mut bad = 0; for (nm, off, y) in l { let mut f = check(p, &k, &tt, &y).1; f.dedup(); let (a, b) = (real(&[], &y), real(&[off], &y)); println!("{nm}: fails {f:?}; real proof {a}, and {b} without it"); bad += (f != [off] || a || !b) as usize; } assert_eq!(bad, 0); }
#[test] #[should_panic(expected = "unsigned fields")] fn transparent_output() { let mut x = payment::tx::Tx { parts: vec![Default::default()], ..Default::default() }; sighash(&params(), &x); x.xout.push(Default::default()); sighash(&params(), &x); }
