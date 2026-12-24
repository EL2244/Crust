//! Each line that a test forms must stand in specs/glaze-centred.md, section 9. tests/centred.rs has the last block.
use crate::lines::*;
use glaze::centred::{self, File};
use glaze::check::{self, Steps};
use glaze::draw::Draw;
use glaze::key::{self, KeyCheck, Rest};
use glaze::list::{self, List};
use glaze::nonce::{self, Samplers};
use glaze::params::{self, Format, Q, Row};
use glaze::steer::{self, Table};
use glaze::{quick, score};

#[test]
fn the_reader_of_lines_refuses_other_words() {
    assert!(printed("unit 4594f569fbf0e948ee986d39ff234fb2 0 0"));
    assert!(
        !printed("unit 4594f569fbf0e948ee986d39ff234fb3")
            && !printed("4594f569fbf0e948ee986d39ff234fb2 unit")
    );
}

#[test]
fn centre_on_true_and_hostile_files() {
    let mut d = Draw::new("glaze/test-w", &[]);
    let w: [u32; 256] = core::array::from_fn(|_| (d.u64() % Q as u64) as u32);
    expect(format!(
        "noise 50000 {}",
        join(&centred::noise(&mut Draw::new("glaze/test-noise", &[]), 50_000)[..6])
    ));
    for name in ["stream", "ones", "least", "most", "leastM", "unit", "reduced"] {
        let bytes = file(name);
        let f = File::read(&bytes).unwrap();
        let start = f.start(&w);
        let mut g = start;
        f.planes(&mut g);
        let y = f.centre(&w);
        let (bd, dg, dy) =
            (centred::digest(&RHO, &bytes), digest(g.map(i128::from)), digest(y.map(i128::from)));
        let (start, g, y) = (join(&start[..6]), join(&g[..4]), join(&y[..4]));
        expect(format!("{name} {} {start} {g} {y} {dg} {dy}", hex(&bd[..16])));
    }
    assert_eq!(File::read(&file("ones")).unwrap().centre(&[491_040; 256]), [0; 256]);
    assert!(File::read(&REDUCED[1..]).is_none());
}

/// The six nearest places of W + A U and the choice, read back from a pick.
fn moves(row: &Row, x: &[[u16; 256]], p: &steer::Pick) -> String {
    let mut u = steer::offset(row.format, p);
    u.resize(row.format.l() + row.format.k(), [0; 256]);
    let (moved, w) = (public(row.format).image(&u), steer::summed(params::derive(row).cell, x, row.signers));
    let sum = |at: usize| (moved[at / 256][at % 256] + w[at / 256][at % 256]) % Q as u32;
    let parts: Vec<_> =
        (0..256 * w.len()).map(|at| mldsa::round::decompose(row.format.set(), sum(at))).collect();
    let mut near: Vec<usize> = (0..parts.len()).collect();
    near.sort_by_key(|&at| (-parts[at].1.abs(), at));
    let changed = |n: usize| (p.w1[near[n] / 256][near[n] % 256] != parts[near[n]].0) as u32;
    format!("{} {}", join(&near[..6]), (0..6).map(|n| changed(n) << n).sum::<u32>())
}

/// The score of step 3 of SteerC at the offset of a pick, formed from the text: V is W + A U less the turned P.
fn offset_score(row: &Row, name: &str, x: &[[u16; 256]], p: &steer::Pick) -> i64 {
    let (key, polys) = (public(row.format), row.format.l() + row.format.k());
    let (mut u, mut v0) = (steer::offset(row.format, p), vec![[0; 256]; polys]);
    u.resize(polys, [0; 256]);
    v0[0] = File::read(&file(name)).unwrap().v0().map(i64::from);
    let (moved, big_p) = (key.image(&u), key.image(&v0));
    let w = steer::summed(params::derive(row).cell, x, row.signers);
    let phase = |v: i64| ((v << 16) + Q / 2) / Q;
    let coarse = |v: i64| ((v.rem_euclid(1 << 16) + 8) >> 4) % 256;
    let r0 = ((((row.dev2 * row.dev2 + (row.format.tau() as i64) * (1 << 26) / 12).isqrt() * 24 / 10) << 16)
        / Q)
        >> 4;
    let (e, s_e) = (p.offset.0 % 256, if p.offset.0 < 256 { 1 } else { -1 });
    let place = |at: usize| {
        let (k, i) = (at / 256, at % 256);
        let (sign, y) = (if i >= e { s_e } else { -s_e }, big_p[k][(i + 256 - e) % 256] as i64);
        let v = (moved[k][i] as i64 + w[k][i] as i64 - sign * y).rem_euclid(Q);
        let u = (coarse(phase(v) + 2048) + coarse(sign * phase(y))) % 256;
        (r0 - u.min(256 - u)).max(0).pow(2)
    };
    (0..256 * w.len()).map(place).sum()
}

#[test]
fn picks_and_first_trials() {
    let c = Row { cell_bits: 10, signers: 8, dev1: 115_000, ..list::row(17).unwrap() };
    for (tag, row) in [("12", list::row(12).unwrap()), ("26", list::row(26).unwrap()), ("C", c)] {
        let (mu, x) = attempt(&mut Draw::new("glaze/test-x", &[&[byte(row.format)]]), &row);
        for name in ["stream", "most", "least", "unit", "reduced"] {
            let mut t = table(&row, name);
            let p = steer::steer(&t, &mu, &x, row.signers).unwrap();
            let u = steer::offset(row.format, &p)[0];
            let bd = centred::digest(&RHO, &file(name));
            let trials: u32 = (0..16).map(|r| (centred::trial(&mut t, &row, &bd, r).0 as u32) << r).sum();
            let (first, all) = (join(&u[..3]), digest(u.map(i128::from)));
            let ct = hex(&p.c_tilde[..16]);
            let ((e, b), moves, score) = (p.offset, moves(&row, &x, &p), offset_score(&row, name, &x, &p));
            expect(format!("{tag} {name} {b} {e} {score} {first} {all} {moves} {ct} {trials:04x}"));
        }
        if tag == "12" {
            let mut void = [0; 64];
            void[..4].copy_from_slice(&322_642u32.to_le_bytes());
            assert!(steer::steer(&table(&row, "reduced"), &void, &x, row.signers).is_none());
        }
    }
    let bd = centred::digest(&RHO, REDUCED);
    for (number, r) in [(12, 3), (12, 15), (12, 629), (12, 2157), (24, 2779), (26, 2373)] {
        let row = list::row(number).unwrap();
        let pick = centred::trial(&mut table(&row, "reduced"), &row, &bd, r).1;
        expect(format!("row {number} trial {r} {}", hex(&pick[..16])));
    }
}

#[test]
fn key_check_in_integers() {
    let mut tie = test_rest(Format::MlDsa65, [47_000, 9_500]);
    (tie[0][37], tie[1][205], tie[6][234]) = (tie[0][37] - 1, tie[1][205] - 3, tie[6][234] - 1500);
    let mut spike = vec![[0; 256]; 11];
    (spike[0][0], spike[0][1]) = (100, 100);
    let cases = [
        (20, 1, "12 2"),
        (28, 1, "1 1"),
        (12, 2520, "47000 9500"),
        (12, 2520, "tie"),
        (20, 1, "spike"),
        (112, 1, "12 2"),
        (101, 6, "85 15"),
        (120, 2520, "6000 4500"),
        (12, 2520, "47000 12500"),
        (28, 100, "100 150"),
        (20, 1, "12 3"),
    ];
    for (number, scale, name) in cases {
        let row = list::row(number).unwrap();
        let sizes: Vec<i64> = name.split(' ').filter_map(|a| a.parse().ok()).collect();
        let x = match name {
            "tie" => tie.clone(),
            "spike" => spike.clone(),
            _ => test_rest(row.format, [sizes[0], sizes[1]]),
        };
        let mut steps = Steps { upper: [0; 3], target: [0; 128] };
        let verdict = check::run(&params::derive(&row), &Rest { x, scale }, &mut steps);
        let (upper, target) = (join(&steps.upper), digest(steps.target));
        expect(match verdict {
            Ok((k, _)) => {
                let (first, all) = (join(&k[..4]), digest(k.map(i128::from)));
                format!("{number} {scale} {name} pass {upper} {target} {first} {all}")
            }
            Err(KeyCheck::Pad) => format!("{number} {scale} {name} K3 {upper} {target}"),
            Err(KeyCheck::Upper) => format!("{number} {scale} {name} K4 {upper}"),
            Err(other) => panic!("{other:?}"),
        });
    }
}

#[test]
fn nonce_with_three_variances() {
    let mut d = Draw::new("glaze/test-g", &[]);
    let g: Vec<i128> =
        (0..129).flat_map(|_| <[i128; 2]>::from(quick::pair(&mut d))).map(|v| v << 32).collect();
    expect(format!("g {} {} {}", g[0] >> 32, g[1] >> 32, g[256] >> 32));
    for (number, scale, a) in [(20, 1, [12, 2]), (28, 1, [1, 1]), (12, 2520, [47_000, 9_500])] {
        let row = list::row(number).unwrap();
        let (derived, l) = (params::derive(&row), row.format.l());
        let tested = key::test(&row, &derived, Rest { x: test_rest(row.format, a), scale }).unwrap();
        let n0 = Samplers::new(&derived).draw(&mut Draw::new("glaze/test-n0", &[]));
        let centres = nonce::centres(&tested, &g[..256], &n0);
        // The nonce of a Commit on the same stream is the rounding of these centres.
        let (samplers, mut stream) = (Samplers::new(&derived), Draw::new("glaze/test-n0", &[]));
        let built = nonce::build(&mut stream, &samplers, &public(row.format), &tested, &g[..256]);
        let near = |(y, c): (&i64, &i128)| (*y as i128 - (c >> 64)).abs() <= 225;
        assert!(built.y.iter().flatten().zip(centres.iter().flatten()).all(near), "row {number}");
        let round = |v: i128, from: u32, to: u32| (v + (1 << (from - to - 1))) >> (from - to);
        let c24: Vec<i128> = centres.iter().flatten().map(|&v| round(v, 64, 24)).collect();
        let firsts = [c24[0], c24[256 * l], c24[256 * l + 256]];
        expect(format!("{number} {} {}", join(&firsts), digest(c24)));
        let mut d = Draw::new("glaze/test-c", &[&[byte(row.format)]]);
        let c = loop {
            let mut ct = vec![0; row.format.set().params().hash];
            d.fill(&mut ct);
            let c = mldsa::sample::challenge(row.format.set(), &ct).map(|v| mldsa::ring::centre(v) as i64);
            if steer::admissible(row.format, &c) {
                break c;
            }
        };
        let (kc, _) = score::pad(&tested.kappa, &c, derived.b).unwrap();
        let latent = glaze::latent::Latent { shell: 0, rho: 0, g: g[..257].to_vec() };
        let theta = round(score::padded(&derived, &kc, derived.b, &latent), 80, 48);
        let sums = key::three_sums(l, &tested.rest.x, &n0);
        let w = key::weigh_three(&sums, &key::three_variances(&derived), scale as i128, 1 << 96);
        let (w, phi) = (w.map(|v| round(v, 96, 40)), round(tested.phi[0] * scale as i128, 96, 24));
        let drawn = digest(n0.iter().flatten().map(|&v| v as i128));
        expect(format!("{number} {drawn} {} {} {phi} {theta}", join(&w[..2]), digest(w)));
    }
    for number in [12, 26] {
        let row = list::row(number).unwrap();
        let (d, l, stream) = (params::derive(&row), row.format.l(), || Draw::new("glaze/test-n0", &[]));
        let first = Samplers::with_variances(key::draw_variances(&d), l, row.format.k()).draw(&mut stream());
        let n0 = Samplers::new(&d).draw(&mut stream());
        let shown = [&n0[0][..3], &first[l][..3], &n0[l][..3]].concat();
        let all = digest(n0.iter().flatten().map(|&v| v as i128));
        expect(format!("row {number} {} {} {} {all}", d.var0.0, d.var0.1, join(&shown)));
        // tests/ties.rs holds the samplers to these variances.
        let tables = key::three_variances(&d).map(|v| {
            let t = gauss::alias_table(v.0 as u64, v.1 as u64);
            digest(t.iter().map(|x| *x as u32 as i128).chain(t.iter().map(|x| (x >> 96) as i128)))
        });
        expect(format!("tables row {number} {}", tables.join(" ")));
    }
}

#[test]
fn records_lists_and_names() {
    let records: Vec<[u8; 168]> = list::ROWS.iter().map(list::record).collect();
    let parts: Vec<&[u8]> = records.iter().map(|r| &r[..]).collect();
    expect(format!("all records {}", hash("glaze/test-rows", &parts, 16)));
    let each: Vec<String> = parts.iter().map(|r| hash("glaze/test-rows", &[r], 4)).collect();
    for (from, to) in [(0, 10), (10, 20), (20, 28), (28, 39), (39, 50)] {
        expect(format!(
            "rows {} to {} {}",
            list::ROWS[from].number,
            list::ROWS[to - 1].number,
            each[from..to].join(" ")
        ));
    }
    for (rows, sets) in [(&[12, 13, 16, 110, 111][..], &[][..]), (&[26, 27, 120, 121], &[0x1ffff, 0x1ffffff])]
    {
        let list = List::new(&list::row(rows[0]).unwrap(), rows, sets).unwrap();
        let mut seed = [0; 64];
        list.seed(&[7; 32], &mut seed);
        expect(format!("list sets {}", hex(&seed[..32])));
    }
    let view = |n: usize| hash("glaze/pick-view", &[&[4; 64], &vec![5; n]], 16);
    expect(format!("pick-view {} {}", view(48), view(64)));
    let list = List::new(&list::row(17).unwrap(), &[17, 112], &[]).unwrap();
    let (key, entries) =
        glaze::dealer::deal_listed(&list, glaze_proof::Params::level192(), &[7; 32]).unwrap();
    let (g, entry) = (glaze::session::key_name(&key), &entries[0][1].digest);
    expect(format!("list 021170 g {} entry {}", hex(&g[..16]), hex(&entry[..16])));
    // The plain rows of a list are Glaze's own.
    for r in &list::ROWS[28..] {
        let own = params::find(r.format, r.t, r.n, r.signers, r.widths, r.cell_bits).unwrap();
        assert_eq!(list::record(r), list::record(&Row { number: r.number, ..own }));
    }
    for number in [110, 120] {
        let row = list::row(number).unwrap();
        let plain = Table::new(&public(row.format), row.dev2, params::derive(&row).cell);
        let mut d = Draw::new("glaze/test-x", &[&[byte(row.format)]]);
        let mut next = || {
            let (mu, x) = attempt(&mut d, &row);
            steer::steer(&plain, &mu, &x, row.signers).unwrap()
        };
        let p = next();
        let hash_bytes = row.format.set().params().hash;
        let picks: Vec<u8> = (0..16).flat_map(|_| next().c_tilde[..hash_bytes].to_vec()).collect();
        let (ct, more) = (hex(&p.c_tilde[..16]), hash("glaze/rate-picks", &[&picks], 16));
        expect(format!("row {number} {} {} {ct} {more}", p.offset.1, p.offset.0));
    }
}

/// The derived numbers of two rows, the choices of Steer, and the controls that the section prints beside records,
/// names and Steer.
#[test]
fn derived_numbers_choices_and_controls() {
    for number in [12, 26] {
        let record = list::record(&list::row(number).unwrap());
        let last: Vec<u64> =
            record[128..].chunks(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
        expect(format!("{number} {}", join(&last)));
    }
    let slip = list::ROWS.map(|r| list::record(&Row { b: r.b + (r.number == 12) as i64, ..r }));
    let parts: Vec<&[u8]> = slip.iter().map(|r| &r[..]).collect();
    expect(format!("control B of row 12 one more {}", hash("glaze/test-rows", &parts, 16)));
    let line = SPEC.lines().find_map(|l| l.strip_prefix("pd, row 12")).unwrap().trim();
    let pd: Vec<u8> = (0..64).map(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap()).collect();
    let (name, bd) = (list::name(&list::row(12).unwrap()), centred::digest(&RHO, REDUCED));
    expect(format!("control sn 0c{}", hash("glaze/steer-name", &[&name, &bd, &pd], 16)));
    for number in [110, 120] {
        let row = list::row(number).unwrap();
        let plain = Table::new(&public(row.format), row.dev2, params::derive(&row).cell);
        let (mu, x) = attempt(&mut Draw::new("glaze/test-x", &[&[byte(row.format)]]), &row);
        let p = steer::steer(&plain, &mu, &x, row.signers).unwrap();
        let moves = moves(&row, &x, &p);
        // Twice the signers add half a cell of 10 bits for each signer.
        let (e, b) = steer::steer(&plain, &mu, &x, 2 * row.signers).unwrap().offset;
        let (choice, ct) = (moves.rsplit(' ').next().unwrap(), hex(&p.c_tilde[..16]));
        expect(format!("row {number} {} {} {choice} {ct} {b} {e}", p.offset.1, p.offset.0));
    }
}

/// An entry whose share and rest differ loads under the digest that the specification prints.
#[test]
fn an_entry_with_share_and_rest_apart() {
    let (row, rest) = (list::row(101).unwrap(), test_rest(Format::MlDsa65, [85, 15]));
    let tested = Rest { x: rest.clone(), scale: 6 };
    let kappa = key::design(&row, &params::derive(&row), &tested).unwrap().0;
    let line = SPEC.lines().find_map(|l| l.strip_prefix("entry ")).unwrap();
    let entry = list::Entry {
        version: 1,
        id: 2,
        row: 101,
        set: vec![0, 1, 2, 3, 4],
        share: rest.iter().map(|p| p.map(|x| x + 1)).collect(),
        rest,
        scale: 6,
        kappa: Box::new(core::array::from_fn(|t| kappa[t] as i32)),
        pairs: (0..7).map(|j| [64 + j; 32]).collect(),
        digest: Box::new(core::array::from_fn(|i| u8::from_str_radix(&line[2 * i..2 * i + 2], 16).unwrap())),
    };
    let list = List::new(&row, &[1, 101], &[]).unwrap();
    assert!(list::load(&[6; 64], &list, entry).is_ok());
}
