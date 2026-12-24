//! Attacks on the instances. Each must fail as the code stands, and win once the named checks are deleted.
use base::{without, Rng};
use kem::{hash::*, ks::KsOn, mk::*, mlkem::*, *};

struct Payment { d: Div, sg: Dg, ek: Vec<u8>, mu: Seed, ad: Dg, c: Vec<u8> }
fn div(r: &mut Rng) -> Div { by(&r.dg())[..16].try_into().unwrap() }
fn pay<K: Kem>(key: &K::Key, r: &mut Rng) -> Payment {
    let (d, mu, ad) = (div(r), K::seed(by(&r.dg())), r.dg());
    let (sg, ek) = (K::tag(key, &d), K::addr(key, &d));
    Payment { c: K::enc(&d, &sg, &ek, &mu, &ad), d, sg, ek, mu, ad }
}
/// Another address of the wallet, under the same key or under another.
fn other<K: Kem>(key: &K::Key, ek: &[u8], same: bool, r: &mut Rng) -> Div {
    loop { let d = div(r); if (K::addr(key, &d) == ek) == same { return d } }
}
/// Another code word for the same inner ciphertext: other bits (0), another state (1) or both (2).
fn relift(c: &[u8], part: u8, r: &mut Rng) -> Vec<u8> {
    let w = pad::decode(&c[..pad::LEN]);
    let o = pad::lift(&w.inner(), &fa(&r.dg(), "test", &[]));
    let n = match part { 0 => pad::Word { z: w.z, ..o }, 1 => pad::Word { z: o.z, ..w }, _ => o };
    [&pad::inverse(&n)[..], &c[pad::LEN..]].concat()
}
type Attack<'a, K> = (&'a str, &'a [&'a str], Box<dyn Fn(&<K as Kem>::Key, Payment, &mut Rng) -> (Vec<u8>, Dg) + 'a>);
/// dec is the form under test.
fn run<K: Kem>(what: &str, key: &K::Key, dec: &dyn Fn(&[u8], &Dg) -> Decrypted, attacks: Vec<Attack<K>>) {
    let r = &mut Rng::new(1);
    for (name, checks, attack) in &attacks {
        let mut wins = |n: usize| (0..n).filter(|_| { let p = pay::<K>(key, r); let (c, ad) = attack(key, p, r); dec(&c, &ad).ok }).count();
        assert_eq!(wins(32), 0, "{what}: {name} wins");
        assert!(without(checks, || wins(32)) > 0, "{what}: {name} loses without {checks:?}");
    }
    let filler = K::fill(&r.dg());
    assert!(dec(&filler, &Z) == Decrypted::default());
    println!("{what}: {} attacks refused, and winning with their checks deleted", attacks.len());
}
fn unreduced_key<K: Kem>(check: &str) {
    let mut ek = K::addr(&K::key(&Z), &[0; 16]);
    (ek[0], ek[1]) = (1, ek[1] & 0xf0 | 13); // the first coefficient is q
    assert!(!K::accepts(&ek) && without(&[check], || K::accepts(&ek)));
}

fn wrapped<const G: usize, const PAD: bool>() {
    type W<const G: usize, const PAD: bool> = Wrapped<G, PAD>;
    let standard = Standard::<Own, G, PAD>::new(&[7; 4]);
    unreduced_key::<W<G, PAD>>("mk.key.check");
    for (form, coin, lift) in [(None, "mk.coin", "ms.lift"), (Some(Form::K), "mk.k", "ms.lift"), (Some(Form::Defined), "mk.again", "mk.again")] {
        let (coin, lift) = ([coin], [lift]);
        let mut a: Vec<Attack<W<G, PAD>>> = vec![
            ("another label", &["mk.coin.ad", "mk.wrap.ad", "mk.mask.ad"], Box::new(|_, p, r| (p.c, r.dg()))),
            ("an unissued diversifier", &["mk.coin.sg"], Box::new(|k, p, r| {
                let d = other::<W<G, PAD>>(k, &p.ek, true, r);
                (W::<G, PAD>::enc(&d, &p.sg, &p.ek, &p.mu, &p.ad), p.ad)
            })),
            ("a free message", &coin, Box::new(|_, p, r| {
                let (k, ct) = Own::encaps(&p.ek, &by(&r.dg()));
                (W::<G, PAD>::wrap(&ct, &k, &p.d, &p.sg, &p.mu, &p.ad), p.ad)
            })),
        ];
        if G > 1 { a.push(("the key of another scope", &["mk.scope"], Box::new(|k, p, r| {
            let ek = W::<G, PAD>::addr(k, &other::<W<G, PAD>>(k, &p.ek, false, r));
            (W::<G, PAD>::enc(&p.d, &p.sg, &ek, &p.mu, &p.ad), p.ad)
        }))) }
        if PAD { for part in 0..3 { a.push(("another lift", &lift, Box::new(move |_, p, r| (relift(&p.c, part, r), p.ad)))) } }
        if form.is_none() { a.push(("an altered inner ciphertext", &["mk.again"], Box::new(|_, p, _| {
            let (k, mut ct) = Own::encaps(&p.ek, &W::<G, PAD>::coin(&p.d, &p.sg, &p.mu, &p.ad));
            ct[0] ^= 1;
            (W::<G, PAD>::wrap(&ct, &k, &p.d, &p.sg, &p.mu, &p.ad), p.ad)
        }))) }
        let dec = |c: &[u8], ad: &Dg| match form { None => W::<G, PAD>::dec(&standard.key, c, ad), Some(f) => standard.dec(f, c, ad) };
        let name = match form { None => "form S", Some(Form::K) => "form K", _ => "as defined" };
        run::<W<G, PAD>>(&format!("{} g={G} {name}", W::<G, PAD>::NAME), &standard.key, &dec, a);
    }
}
#[test] fn mk() { wrapped::<1, false>(); wrapped::<8, false>(); wrapped::<1, true>(); wrapped::<8, true>(); wrapped::<64, true>() }

fn sibling<const G: usize, const PAD: bool, B: MlKem>() {
    type S<const G: usize, const PAD: bool, B> = KsOn<G, PAD, B>;
    let key = S::<G, PAD, B>::key(&[7; 4]);
    unreduced_key::<S<G, PAD, B>>("ks.key.check");
    let mut a: Vec<Attack<S<G, PAD, B>>> = vec![
        ("filler", &["ks.tag"], Box::new(|_, p, r| (S::<G, PAD, B>::fill(&r.dg()), p.ad))),
        ("another label", &["ks.u.ad", "ks.x.ad"], Box::new(|_, p, r| (p.c, r.dg()))),
        ("an unissued diversifier", &["ks.t.sg"], Box::new(|k, p, r| {
            let d = other::<S<G, PAD, B>>(k, &p.ek, true, r);
            (S::<G, PAD, B>::enc(&d, &p.sg, &p.ek, &p.mu, &p.ad), p.ad)
        })),
        ("moved to another address, by someone who lacks K", &["ks.t.k"], Box::new(|k, p, r| {
            let (d, n) = (other::<S<G, PAD, B>>(k, &p.ek, true, r), p.c.len());
            let x: Div = xor(dx(&p.c), &xor::<16>(&p.d, &d));
            let u = bh("ks.u", &[&by(&p.ad), &bh("ks.ek", &[&p.ek]), &bh("ks.y", &[&p.c[..n - 64]])]);
            let t: Div = bf(&[0; 32], "ks.t", &[&u, &p.c[n - 64..n - 32], &x, &by(&S::<G, PAD, B>::tag(k, &d))]);
            ([&p.c[..n - 32], &t, &x].concat(), p.ad)
        })),
    ];
    if G > 1 { a.push(("the key of another scope", &["ks.scope"], Box::new(|k, p, r| {
        let ek = S::<G, PAD, B>::addr(k, &other::<S<G, PAD, B>>(k, &p.ek, false, r));
        (S::<G, PAD, B>::enc(&p.d, &p.sg, &ek, &p.mu, &p.ad), p.ad)
    }))) }
    if PAD { for part in 0..3 { a.push(("another lift", &["ks.u.y"], Box::new(move |_, p, r| (relift(&p.c, part, r), p.ad)))) } }
    let what = format!("{} g={G} on {}", S::<G, PAD, B>::NAME, B::NAME);
    run::<S<G, PAD, B>>(&what, &key, &|c, ad| S::<G, PAD, B>::dec(&key, c, ad), a);
    if G > 1 { // with the tag's test deleted several scopes pass, and the payment is in the list
        let r = &mut Rng::new(2);
        let later = (0..200).filter(|_| {
            let p = pay::<S<G, PAD, B>>(&key, r);
            let all = without(&["ks.tag"], || S::<G, PAD, B>::dec(&key, &p.c, &p.ad)).all();
            all.iter().position(|x| *x == (p.d, S::<G, PAD, B>::note_seed(&p.mu, &p.ad))).unwrap() > 0
        }).count();
        assert!(later > 0);
    }
}
fn siblings<B: MlKem>() {
    sibling::<1, false, B>(); sibling::<4, false, B>(); sibling::<1, true, B>(); sibling::<4, true, B>(); sibling::<8, true, B>()
}
#[test] fn ks() {
    siblings::<Own>();
    siblings::<Crate>();
    #[cfg(feature = "aws")]
    siblings::<scan::Aws>();
    #[cfg(feature = "note3")]
    siblings::<kem::note3::Note3>();
}

fn diversified<K: Kem>() {
    let key = K::key(&[7; 4]);
    let a: Vec<Attack<K>> = vec![
        ("a flipped bit", &["dk.reenc"], Box::new(|_, mut p, _| { p.c[0] ^= 1; (p.c, p.ad) })),
        ("another label", &["dk.reenc"], Box::new(|_, p, r| (p.c, r.dg()))),
        ("an unissued diversifier", &["dk.reenc"], Box::new(|_, p, r| (K::enc(&div(r), &p.sg, &p.ek, &p.mu, &p.ad), p.ad))),
        ("the vector of another address", &["dk.reenc"], Box::new(|k, p, r| (K::enc(&p.d, &p.sg, &K::addr(k, &div(r)), &p.mu, &p.ad), p.ad))),
    ];
    run::<K>(K::NAME, &key, &|c, ad| K::dec(&key, c, ad), a);
}
#[test] fn l34_d87() { diversified::<L34>(); diversified::<D87>() }

/// Dec and its two forms on nine kinds of input.
fn forms<const PAD: bool>() {
    let (s, stranger, r) = (Standard::<Crate, 8, PAD>::new(&[1; 4]), Wrapped::<8, PAD>::key(&[2; 4]), &mut Rng::new(3));
    let mut n = 0;
    for round in 0..160 {
        let p = pay::<Wrapped<8, PAD>>(&s.key, r);
        let enc = |ek: &[u8], sg: &Dg| Wrapped::<8, PAD>::enc(&p.d, sg, ek, &p.mu, &p.ad);
        let mut flip = |lo: usize, hi: usize| { let mut c = p.c.clone(); c[lo + r.below((hi - lo) as u64) as usize] ^= 1 << r.below(8); c };
        let (len, free) = (p.c.len(), Own::encaps(&p.ek, &[round; 32]));
        let inputs = [p.c.clone(), flip(0, len - 48), flip(len - 48, len), if PAD { relift(&p.c, round % 3, r) } else { flip(0, 1) },
            enc(&Wrapped::<8, PAD>::addr(&stranger, &p.d), &Wrapped::<8, PAD>::tag(&stranger, &p.d)),
            enc(&s.key.ek[(Wrapped::<8, PAD>::scope(&s.key, &p.d) + 1) % 8], &p.sg),
            Wrapped::<8, PAD>::wrap(&free.1, &free.0, &p.d, &p.sg, &p.mu, &p.ad), Wrapped::<8, PAD>::fill(&r.dg()), vec![round; len]];
        for (i, c) in inputs.iter().enumerate() {
            let want = if i == 0 { Decrypted { ok: true, d: p.d, n: p.mu, more: vec![] } } else { Decrypted::default() };
            assert!([Wrapped::<8, PAD>::dec(&s.key, c, &p.ad), s.dec(Form::K, c, &p.ad), s.dec(Form::Defined, c, &p.ad)].iter().all(|x| *x == want));
            n += 1
        }
    }
    println!("{}: Dec, form K and form S agree on {n} inputs of nine kinds", Wrapped::<8, PAD>::NAME);
}
#[test] fn forms_agree() { forms::<false>(); forms::<true>() }

fn zeroed<K: Kem>() {
    let (key, filler) = (K::key(&Z), K::fill(&Z));
    assert!(K::dec(&key, &filler, &Z) == Decrypted::default() && without(&["dk.zero"], || K::dec(&key, &filler, &Z)) != Decrypted::default());
}
#[test] fn rejections_are_zeroed() { zeroed::<Mk>(); zeroed::<Mks>(); zeroed::<D87>(); zeroed::<L34>() }

fn flips<K: Kem>() {
    let key = K::key(&[3; 4]);
    let p = pay::<K>(&key, &mut Rng::new(4));
    for bit in 0..8 * K::CT { let mut c = p.c.clone(); c[bit / 8] ^= 1 << (bit % 8); assert!(K::dec(&key, &c, &p.ad) == Decrypted::default()) }
    println!("{}: each of {} flipped bits is refused", K::NAME, 8 * K::CT);
}
#[test] fn every_flip() { flips::<Mk>(); flips::<Mks>(); flips::<Ks>(); flips::<KsPlain>(); flips::<L34>(); flips::<D87>() }

fn against<B: MlKem>() {
    let r = &mut Rng::new(5);
    for _ in 0..2000 {
        let (seed, m) = (cat(&[&by(&r.dg()), &by(&r.dg())]), by(&r.dg()));
        let ((a, ek), (b, ek2)) = (Own::keygen(&seed), B::keygen(&seed));
        let (k, mut ct) = Own::encaps(&ek, &m);
        assert!(ek == ek2 && (k, ct) == B::encaps(&ek, &m) && Own::decaps(&a, &ct) == k && B::decaps(&b, &ct) == k);
        ct[r.below(CT as u64) as usize] ^= 1 << r.below(8);
        assert_eq!(Own::decaps(&a, &ct), B::decaps(&b, &ct));
    }
    println!("ML-KEM-1024 agrees with {} on 2,000 keys, encapsulations, decapsulations and rejections", B::NAME);
}
#[test] fn public_implementations() {
    against::<Crate>();
    #[cfg(feature = "aws")]
    against::<scan::Aws>();
    #[cfg(feature = "note3")]
    against::<kem::note3::Note3>();
}
