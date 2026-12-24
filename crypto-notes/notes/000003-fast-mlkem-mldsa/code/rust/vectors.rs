//! Runs the test vectors in ../vectors/ (or in the directory VECTORS) through every function of the crate.
use fastpq::*;

fn fit<const N: usize>(x: &[u8]) -> Option<&[u8; N]> {
    x.try_into().ok()
}

macro_rules! kem {
    ($m:ident, $cpu:ident, $what:ident, $x:ident) => {{
        let (mut ek, mut dk, mut ct, mut key) = ([0; $m::EK], [0; $m::DK], [0; $m::CT], [0; 32]);
        let (mut pe, mut pd) = (Box::new($m::PreparedEk::new()), Box::new($m::PreparedDk::new()));
        match $what {
            "kem-keygen" => {
                $m::keygen($cpu, &mut ek, &mut dk, fit(&$x[0])?);
                assert!(ek == *$x[1] && dk == *$x[2]);
            }
            "kem-encaps" => {
                let (e, m) = (fit(&$x[0])?, fit(&$x[1])?);
                let r = $m::encaps($cpu, &mut ct, &mut key, e, m);
                assert_eq!(r, pe.prepare($cpu, e));
                r.ok()?;
                assert!(ct == *$x[2] && key == *$x[3]);
                pe.encaps(&mut ct, &mut key, m).unwrap();
                assert!(ct == *$x[2] && key == *$x[3]);
            }
            "kem-decaps" => {
                let (d, c) = (fit(&$x[0])?, fit(&$x[1])?);
                let r = $m::decaps($cpu, &mut key, c, d);
                assert_eq!(r, pd.prepare($cpu, d));
                r.ok()?;
                assert!(key == *$x[2]);
                pd.decaps(&mut key, c).unwrap();
                assert!(key == *$x[2]);
            }
            "kem-decaps-seed" => {
                pd.keygen($cpu, &mut ek, fit(&$x[0])?);
                pd.decaps(&mut key, fit(&$x[2])?).unwrap();
                assert!(ek == *$x[1] && key == *$x[3]);
            }
            "kem-check-ek" => pe.prepare($cpu, fit(&$x[0])?).ok()?,
            _ => pd.prepare($cpu, fit(&$x[0])?).ok()?,
        }
        Some(())
    }};
}

macro_rules! dsa {
    ($m:ident, $cpu:ident, $what:ident, $x:ident, $words:ident) => {{
        let (mut pk, mut sk, mut sig, mut mu) = ([0; $m::PK], [0; $m::SK], [0; $m::SIG], [0; 64]);
        let (mut signer, mut verifier) = (Box::new($m::Signer::new()), Box::new($m::Verifier::new()));
        let mut mu_of = |tr: &[u8], message: &[u8], context: &[u8]| {
            match *$words.last().unwrap() {
                "pure" => mldsa_mu($cpu, &mut mu, fit(tr)?, false, context, message).ok()?,
                "inner" => {
                    let mut h = sha3::shake256($cpu);
                    h.absorb(tr).absorb(message);
                    h.finish().squeeze(&mut mu)
                }
                _ => mu = *fit(message)?,
            }
            Some(mu)
        };
        let pure = $words.last() == Some(&"pure");
        match $what {
            "dsa-keygen" => {
                $m::keygen($cpu, &mut pk, &mut sk, fit(&$x[0])?).unwrap();
                assert!(pk == *$x[1] && sk == *$x[2]);
            }
            "dsa-sign" => {
                if $words[0] == "seed" {
                    $m::keygen($cpu, &mut pk, &mut sk, fit(&$x[0])?).unwrap();
                    signer.keygen($cpu, &mut pk, fit(&$x[0])?).unwrap();
                } else {
                    sk = *fit(&$x[0])?;
                    let r = signer.prepare($cpu, &sk);
                    assert_eq!(r, $m::sign_mu($cpu, &mut sig, &sk, &[0; 64], &[0; 32]));
                    r.ok()?;
                }
                let (m, context, rnd) = (&$x[2], &$x[3], fit(&$x[4])?);
                let mu = mu_of(&sk[64..128], m, context)?;
                let mut same = |f: &dyn Fn(&mut [u8; $m::SIG]) -> Result<(), Refused>| {
                    sig.fill(0);
                    assert!(f(&mut sig).is_ok() && sig == *$x[5]);
                };
                same(&|s| $m::sign_mu($cpu, s, &sk, &mu, rnd));
                same(&|s| signer.sign_mu(s, &mu, rnd));
                if pure {
                    same(&|s| $m::sign($cpu, s, &sk, m, context, rnd));
                    same(&|s| signer.sign(s, m, context, rnd));
                }
            }
            _ => {
                let (pk, m, context, sig) = (fit(&$x[0])?, &$x[1], &$x[2], fit(&$x[3])?);
                let (mut h, mut tr) = (sha3::shake256($cpu), [0; 64]);
                h.absorb(&$x[0]);
                h.finish().squeeze(&mut tr);
                verifier.prepare($cpu, pk).unwrap();
                let r = mu_of(&tr, m, context).ok_or(Refused).and_then(|mu| {
                    let r = $m::verify_mu($cpu, pk, sig, &mu);
                    assert_eq!(r, verifier.verify_mu(sig, &mu));
                    r
                });
                assert!(!pure || (r == $m::verify($cpu, pk, sig, m, context) && r == verifier.verify(sig, m, context)));
                r.ok()?
            }
        }
        Some(())
    }};
}

fn hash(cpu: Cpu, what: &str, bits: &str, x: &[Vec<u8>]) -> Option<()> {
    let mut out = vec![0; x[1].len()];
    let (a, b) = x[0].split_at(x[0].len() / 3);
    macro_rules! with {
        ($h:expr, $finish:expr) => {{
            let mut h = $h;
            h.absorb(a).absorb(b);
            $finish(h)
        }};
    }
    match (what, bits) {
        ("shake", _) => with!(if bits == "128" { sha3::shake128(cpu) } else { sha3::shake256(cpu) }, |h: sha3::Absorbing<0>| {
            let (mut s, n) = (h.finish(), out.len() / 2);
            s.squeeze(&mut out[..n]);
            s.squeeze(&mut out[n..])
        }),
        (_, "224") => with!(sha3::sha3_224(cpu), |h: sha3::Absorbing<28>| h.finish((&mut out[..]).try_into().unwrap())),
        (_, "256") => with!(sha3::sha3_256(cpu), |h: sha3::Absorbing<32>| h.finish((&mut out[..]).try_into().unwrap())),
        (_, "384") => with!(sha3::sha3_384(cpu), |h: sha3::Absorbing<48>| h.finish((&mut out[..]).try_into().unwrap())),
        _ => with!(sha3::sha3_512(cpu), |h: sha3::Absorbing<64>| h.finish((&mut out[..]).try_into().unwrap())),
    }
    assert!(out == x[1]);
    Some(())
}

fn run(cpu: Cpu, what: &str, set: &str, x: &[Vec<u8>], words: &[&str]) -> Option<()> {
    match set {
        _ if what.starts_with("sha") => hash(cpu, what, set, x),
        "512" => kem!(mlkem512, cpu, what, x),
        "768" => kem!(mlkem768, cpu, what, x),
        "1024" => kem!(mlkem1024, cpu, what, x),
        "44" => dsa!(mldsa44, cpu, what, x, words),
        "65" => dsa!(mldsa65, cpu, what, x, words),
        _ => dsa!(mldsa87, cpu, what, x, words),
    }
}

#[test]
fn vectors() {
    let mut count = 0;
    for file in std::fs::read_dir(std::env::var("VECTORS").unwrap_or("../vectors".into())).unwrap() {
        let path = file.unwrap().path();
        if path.extension().is_none_or(|e| e != "txt") {
            continue;
        }
        for line in std::fs::read_to_string(path).unwrap().lines() {
            let f: Vec<&str> = line.split(' ').collect();
            let (words, hex): (Vec<&str>, Vec<&str>) = f[2..].iter().partition(|w| ["sk", "seed", "pure", "inner", "mu"].contains(w));
            let (verdict, hex) = if hex[0].len() == 1 && hex[0] != "-" { (hex[0] == "1", &hex[1..]) } else { (true, &hex[..]) };
            let bytes = |h: &&str| (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..][..2], 16).unwrap()).collect();
            let x: Vec<Vec<u8>> = hex.iter().map(bytes).collect();
            for cpu in [Cpu::detect().portable(), Cpu::detect()] {
                assert_eq!(run(cpu, f[0], f[1], &x, &words).is_some(), verdict, "{cpu:?} {}", &line[..line.len().min(80)]);
            }
            count += 1;
        }
    }
    assert!(count > 300);
}

#[test]
fn empty_keys_refuse() {
    assert!(mlkem768::PreparedDk::new().decaps(&mut [0; 32], &[0; mlkem768::CT]).is_err());
    assert!(mldsa44::Verifier::new().verify(&[0; mldsa44::SIG], b"", b"").is_err());
}
