//! Answers one request a line, in hexadecimal, for cross.py.
//! keygen SEED | encaps EK M | decaps DK CT | unc X | lift CT COINS | answer | self-test NAME | digest
use kem::{ks::KsOn, mk::Wrapped, mlkem::*, selftest::*, *};
use std::io::BufRead;

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn unhex(s: &str) -> Vec<u8> { (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect() }
fn triple(w: &pad::Word) -> String { hex(&[w.l.map(u16::to_le_bytes).concat(), w.v.to_vec(), base::bytes(&w.z)].concat()) }
fn timed<K: Kem>() {
    let t = std::time::Instant::now();
    ready::<K>();
    println!("{} passed in {:.2} s", K::NAME, t.elapsed().as_secs_f64())
}
macro_rules! each { ($f:ident) => {{
    $f::<Wrapped<1, false>>(); $f::<Mk>(); $f::<Wrapped<64, false>>(); $f::<Wrapped<1, true>>(); $f::<Mks>(); $f::<Wrapped<64, true>>();
    $f::<KsOn<1, false, Own>>(); $f::<KsOn<2, false, Own>>(); $f::<KsPlain>(); $f::<KsOn<8, false, Own>>();
    $f::<KsOn<1, true, Own>>(); $f::<KsOn<2, true, Own>>(); $f::<Ks>(); $f::<KsOn<8, true, Own>>(); $f::<D87>()
}} }
fn print<K: Kem>() { println!("{:02x} {}", K::BYTE, untested(answer::<K>)) }

/// A hash of the outputs on 4,000 payments, altered payments and fillers.
fn digest<K: Kem>() {
    let (r, mut all) = (&mut base::Rng::new(1), vec![]);
    for _ in 0..200 {
        let key = K::key(&r.dg());
        for _ in 0..20 {
            let (x, ad) = (hash::by(&r.dg()), r.dg());
            let d = x[..16].try_into().unwrap();
            let c = K::enc(&d, &K::tag(&key, &d), &K::addr(&key, &d), &x, &ad);
            let mut bad = c.clone();
            bad[r.below(K::CT as u64) as usize] ^= 1 << r.below(8);
            for y in [c, bad, K::fill(&ad)] { all.extend(keccak::sha3_256(format!("{y:?}{:?}", K::dec(&key, &y, &ad)).as_bytes())) }
        }
    }
    println!("{}", hex(&keccak::sha3_256(&all)))
}

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let arg = |i: usize| unhex(w[i]);
        match w[0] {
            "keygen" => println!("{}", hex(&Own::keygen(arg(1)[..].try_into().unwrap()).1)),
            "encaps" => { let (k, ct) = Own::encaps(&arg(1), arg(2)[..].try_into().unwrap()); println!("{} {}", hex(&k), hex(&ct)) }
            "decaps" => println!("{}", hex(&Own::decaps(&OwnDk::from_bytes(&arg(1)), arg(2)[..].try_into().unwrap()))),
            "unc" => { let word = pad::decode(&arg(1)); println!("{} {}", triple(&word), hex(&pad::inverse(&word))) }
            "lift" => {
                let word = pad::lift(&Inner::from_bytes(&arg(1)), arg(2)[..].try_into().unwrap());
                println!("{} {}", triple(&word), hex(&pad::inverse(&word)))
            }
            "answer" => { println!("ml-kem {}", standard_answer::<Own>()); each!(print) }
            "digest" => untested(|| { digest::<Mk>(); digest::<Mks>(); digest::<Ks>(); digest::<KsPlain>() }),
            "self-test" => match w[1] { "MK" => timed::<Mk>(), "MKs" => timed::<Mks>(), "KS" => timed::<Ks>(), "KSplain" => timed::<KsPlain>(),
                "L34" => timed::<L34>(), "D87" => timed::<D87>(), _ => panic!("instance") },
            _ => panic!("request"),
        }
    }
}
