//! Runs the lines of testdata as tests/vectors.c does.
use fastp::*;
use std::fs;

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map_while(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).ok()).collect()
}

const ORDERS: [&str; 2] = [
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
    "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
];

/// count has the numbers of lines that have to run: check, verify, sign, base (with keys in range), mul and ecdh.
fn vectors<const L: usize>(name: &str, count: [usize; 5]) {
    let mut text = String::new();
    for file in fs::read_dir("testdata").unwrap() {
        text += &fs::read_to_string(file.unwrap().path()).unwrap();
    }
    let (mut storage, mut words) = (vec![0; CURVE_WORDS], vec![0; KEY_WORDS]);
    let mut more = vec![0; EXTRA_WORDS];
    let work = &mut Work::new();
    let order = unhex(if L == 48 { ORDERS[0] } else { ORDERS[1] });
    let all = Cpu::detect();
    for cpu in [
        all.only(0),
        all.only(!(Cpu::IFMA | Cpu::AVX2 | Cpu::SVE2)),
        all.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        all.only(!Cpu::TUNED),
        all.only(!Cpu::LANES),
        all.only(31), // no preferences
        all.prefer(!0),
        all,
    ] {
        let c = Curve::<L>::new(&mut storage, work, cpu).unwrap();
        let e = c.extend(&mut more, work).unwrap();
        let lines: Vec<Vec<&str>> =
            text.lines().map(|l| l.split(' ').collect()).filter(|w: &Vec<_>| w.len() > 3 && w[1] == name).collect();
        let mut ran = [0; 5];
        for group in lines.chunk_by(|v, w| v[0] == w[0] && v[2] == w[2]) {
            let first = unhex(group[0][2]);
            if let ("check", Ok(point)) = (group[0][0], first[..].try_into()) {
                ran[0] += group.len();
                assert_eq!(c.prepare_key(work, &mut words, &point).is_ok(), group[0][3] == "ok", "{group:?}");
                assert_eq!(c.check_point(work, &point).is_ok(), group[0][3] == "ok", "{group:?}");
                let (mut lifted, compressed) = ([point], [&[2 + (first[2 * L - 1] & 1)], &first[..L]].concat());
                assert!(group[0][3] != "ok" || e.decompress(work, &mut lifted, &compressed).is_ok() && lifted == [point]);
            }
            if group[0][0] == "verify" {
                let Ok(point) = first[..].try_into() else { continue };
                let key = c.prepare_key(work, &mut words, &point);
                let mut six = [point; 6];
                assert_eq!(e.multiples(work, &mut six, &point).is_ok(), key.is_ok());
                for w in group {
                    let (digest, Ok(rs)) = (unhex(w[3]), unhex(w[4])[..].try_into()) else { continue };
                    ran[1] += 1;
                    assert_eq!(c.verify(work, &point, &digest, &rs).is_ok(), w[5] == "ok", "{w:?}");
                    assert_eq!(e.verify_even(work, &point, &digest, &rs).is_ok(), w[5] == "ok", "{w:?}");
                    for multiples in [&six[..], &[six[0], six[3]], &[six[0], six[2], six[4]]] {
                        assert_eq!(e.verify_multiples(work, multiples, &digest, &rs).is_ok(), w[5] == "ok", "{w:?}");
                    }
                    assert_eq!(
                        key.as_ref().is_ok_and(|k| c.verify_prepared(work, k, &digest, &rs).is_ok()),
                        w[5] == "ok",
                        "{w:?}"
                    );
                }
                continue;
            }
            let Ok(d) = first.try_into().map(Secret::<L>) else { continue };
            // The files take scalars modulo n, and this code refuses those outside [1, n − 1].
            let public = c.public_key(work, &d).ok();
            assert_eq!(public.is_some(), d.0 != [0; L] && d.0[..] < order[..], "{group:?}");
            for w in group {
                let a = unhex(w[3]);
                match w[0] {
                    "sign" => {
                        ran[2] += 1;
                        assert_eq!(
                            c.sign(work, &d, &Secret(a.try_into().unwrap()), &unhex(w[4])).ok(),
                            unhex(w[5])[..].try_into().ok(),
                            "{w:?}"
                        )
                    }
                    "base" => {
                        ran[3] += public.is_some() as usize;
                        assert!(public.is_none() || public == a[..].try_into().ok(), "{w:?}")
                    }
                    "mul" | "ecdh" => {
                        let point = a.strip_prefix(if w[0] == "mul" { &[][..] } else { &[4] }).map(Point::try_from);
                        let Some(Ok(point)) = point else { continue };
                        ran[4] += 1;
                        let (mut x, want) = (Secret([1; L]), unhex(w[4]));
                        let ok = public.is_some() && want.len() >= L;
                        assert_eq!(c.ecdh(work, &mut x, &d, &point, &Secret([7; 32])).is_ok(), ok, "{w:?}");
                        assert_eq!(x.0[..], *if ok { &want[..L] } else { &[0; L] }, "{w:?}");
                        let mut both = Secrets([[1; L]; 2]);
                        assert_eq!(e.multiply(work, &mut both, &d, &point, &Secret([7; 32])).is_ok(), ok, "{w:?}");
                        let known = if ok { want.len() / L * L } else { 2 * L };
                        assert_eq!(
                            both.0.as_flattened()[..known],
                            *if ok { &want[..known] } else { &[0; 132][..known] },
                            "{w:?}"
                        );
                        if w[2].ends_with('7') {
                            let mut y = Secret::zero();
                            let r = c
                                .prepare_peer(work, &mut words, &point, &Secret([7; 32]))
                                .and_then(|peer| c.ecdh_prepared(work, &mut y, &d, &peer));
                            assert!(r.is_ok() == ok && x.0 == y.0, "{w:?}");
                        }
                    }
                    _ => {}
                }
            }
        }
        assert_eq!(ran, count);
    }
}

#[test]
fn p384() {
    vectors::<48>("p384", [8, 2281, 555, 911, 1673])
}

#[test]
fn p521() {
    vectors::<66>("p521", [12, 1559, 694, 960, 1653])
}
