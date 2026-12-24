//! The single calls that the Python reference recorded in vectors/functions.jsonl, and the parts of FIPS 204 that the
//! crate holds beside mldsa.
#[path = "../tests/json/mod.rs"]
pub(crate) mod json;

use crate::arith::{Pair, times, zeros};
use crate::describe::Description;
use crate::fips::{Poly, sample_in_ball};
use crate::frame::{Framed, coins, h, hk, pair_number};
use crate::group::Group;
use crate::params::{Form, Place, Row, Suite};
use crate::wipe::Wiped;
use crate::{accept, audit, content, keycheck, pack, piece, rule, sample, session, sets, spread, steer};
use harness::hex;
use json::{Json, digest, shake};

/// The input [HEX, M, LESS]: value p is the 32-bit integer at byte 4 p of SHAKE256(HEX), mod M, less LESS.
fn drawn(spec: &Json, count: usize) -> Vec<i64> {
    let [seed, modulus, less] = spec.list() else { panic!("an input has three fields") };
    let word = |b: &[u8]| i64::from(u32::from_le_bytes(b.try_into().unwrap()));
    shake(&seed.bytes(), 4 * count).chunks(4).map(|b| word(b) % modulus.number() - less.number()).collect()
}
/// count polynomials of such values, each times a factor.
fn polys(spec: &Json, count: usize, factor: i64) -> Vec<Poly> {
    drawn(spec, 256 * count).chunks(256).map(|p| std::array::from_fn(|i| (factor * p[i]) as i32)).collect()
}
fn pair(row: &Row, one: &Json, two: &Json, factor: i64) -> Pair {
    Pair { one: polys(one, row.level.l, 1), two: polys(two, row.level.k, factor) }
}
fn text(x: impl ToString) -> Json {
    Json::Text(x.to_string())
}
fn digested(parts: &[&[Poly]]) -> Json {
    let bytes: Vec<u8> = parts.concat().as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect();
    text(digest(&bytes))
}
fn good(x: Option<Wiped<Pair>>) -> Json {
    x.map_or(text("fail"), |x| digested(&[&x.0.one, &x.0.two]))
}
fn framed(start: Framed, c: &Json) -> Json {
    let all = c.at("parts").list().iter().fold(start, |x, part| x.part(&part.bytes()));
    text(hex(&all.stream(c.at("size").number() as usize).0))
}
/// A group with this matrix seed and this key t.
fn group(row: &Row, rho: &[u8], t: &[Poly]) -> Group {
    let mut public = rho.to_vec();
    public.resize(row.public_len() - row.image_len(), 0);
    pack::put(&mut public, t, 23);
    let d = Description { bytes: vec![], row: row.clone(), keys: vec![], pid: [0; 64] };
    Group::new(&d, &[0; 64], &public).unwrap()
}

/// The integers of a row as the specification prints them, and then the common denominator.
fn printed(row: &Row) -> String {
    let mut x =
        vec![row.t.into(), row.n.into(), row.piece[0] as i64, row.piece[1] as i64, row.attempts as i64];
    let (hidden, p) = (row.hidden as i64, row.places[0]);
    if row.form() == Form::Open {
        x.extend([hidden, row.tilt, row.off]);
        let place =
            |p: &Place| [p.v, p.ln_m, p.nom, p.nb.into(), p.ceiling, p.forcing >> 48].map(|y| y as i64);
        x.extend(row.places.iter().flat_map(place));
    } else {
        x.extend([p.v as i64, hidden, p.ln_m as i64, p.nom as i64, row.tilt, row.off, p.nb.into()]);
    }
    let estimates = if row.estimate[6] != 0 { 7 } else { 4 * usize::from(row.estimate[0] != 0) };
    x.extend(&row.estimate[..estimates]);
    if !row.bases.is_empty() {
        x.push(row.filter);
        x.extend(row.wide.map(|y| y as i64));
        x.extend(row.bases[..row.bases.len() / 8].iter().map(|&y| i64::from(y)));
    }
    x.push(row.d as i64);
    x.iter().map(i64::to_string).collect::<Vec<_>>().join(" ")
}

/// A call that reads no row.
fn plain(c: &Json) -> Option<Json> {
    Some(match c.at("fn").text() {
        "hk" => framed(hk(c.at("tag").text().as_bytes()), c),
        "f" => {
            let (purpose, counter) = (c.at("purpose").number() as u8, c.at("counter").number() as u32);
            text(hex(&crate::hash::f(&c.at("key").array(), purpose, counter, 1, &c.at("label").array()).0[0]))
        }
        "log-mgf" => {
            let mut a = [0; 128];
            a[1..].copy_from_slice(&drawn(c.at("a"), 127));
            let (bound, fine) = keycheck::log_mgf(c.at("tau").number() as usize, &mut a);
            if fine { text(bound) } else { text("None") }
        }
        _ => return None,
    })
}

/// The crate's answer to a call, or None if it has no such function.
fn answer(c: &Json) -> Option<Json> {
    let Some(suite) = c.get("suite") else { return plain(c) };
    let suite = Suite::of(suite.number() as u8)?;
    let row = &Row::find(suite, c.at("t").number() as u16, c.at("n").number() as u16)
        .expect("the crate has the row");
    let (level, k) = (&row.level, row.level.k);
    let ball = || sample_in_ball(&c.at("ctilde").bytes(), level.tau);
    Some(match c.at("fn").text() {
        "row" => text(digest(printed(row).as_bytes())),
        "h" => framed(h(row, c.at("tag").text().as_bytes()), c),
        "sample" => {
            let variance = |name: &str| (c.at(name).numbers()[0] as u64, c.at(name).numbers()[1] as u64);
            let shape = gauss::Shape::new(variance("var1"), variance("var2"), level.l, k);
            let purpose = c.at("purpose").number() as u8;
            let (x, fine) =
                sample::gaussian(level, &shape, &c.at("key").array(), purpose, &c.at("label").array());
            good(fine.then_some(x))
        }
        "mask" => {
            let (first, mut z) =
                (pair_number(c.at("i").number() as u16, c.at("j").number() as u16), zeros(level.l));
            sample::add_mask(&c.at("key").array(), first, &c.at("label").array(), 1, &mut z);
            digested(&[&z])
        }
        "piece" => {
            let set = c.at("set").numbers().iter().map(|i| 1 << (i - 1)).sum();
            assert!(sets::pieces(row.t, row.n).contains(&set));
            good(piece::piece(
                row,
                &piece::piece_shape(row),
                &c.at("seed").bytes(),
                &c.at("sid").bytes(),
                set,
            ))
        }
        "cell" => digested(&[&polys(c.at("w"), k, 1)
            .iter()
            .map(|p| p.map(|w| session::high(row, w)))
            .collect::<Vec<_>>()]),
        "open" => {
            let (g, mut sum, mut pad) = (group(row, &[0; 32], &zeros(k)), vec![], vec![0; 64]);
            pack::put(&mut sum, &polys(c.at("sum"), 2 * k, 1), row.bits());
            pack::put(&mut pad, &polys(c.at("pad"), 2 * k, 1), row.bits());
            let pads = [Wiped::new(pad)];
            digested(&[&session::opened_sum(&g, &sum, &pads, 0), &session::opened_sum(&g, &sum, &pads, 1)])
        }
        "steer" => {
            let g = group(row, &c.at("rho").bytes(), &polys(c.at("image"), k, 1));
            let choices = match row.form() {
                Form::Stamped => 1,
                Form::Plain => 16,
                _ => 8,
            };
            let w = polys(c.at("w"), k, 1);
            match steer::steer(level, &g.steer, row.hidden, row.filter, choices, &c.at("mu").array(), &w) {
                Some(p) => {
                    Json::List(vec![Json::Number(p.shift.into()), text(hex(&p.ctilde)), digested(&[&p.w1])])
                }
                None => Json::Null,
            }
        }
        "filter" => {
            let Some(places) = c.get("c") else {
                return Some(Json::Bool(steer::admissible(level, row.filter, &ball())));
            };
            let mut x = [0; 256];
            for (list, sign) in places.list().iter().zip([1, -1]) {
                list.numbers().iter().for_each(|&p| x[p as usize] = sign);
            }
            Json::Bool(steer::admissible(level, row.filter, &x))
        }
        "key-check" => {
            let (mut row, at) = (row.clone(), c.at("rank").number() as usize);
            row.places[at].nom = c.get("nom").map_or(row.places[at].nom, |x| x.text().parse().unwrap());
            row.off = c.get("off").map_or(row.off, |x| x.text().parse().unwrap());
            row.tilt = c.get("tilt").map_or(row.tilt, Json::number);
            Json::Bool(piece::short(&row, at, &pair(&row, c.at("s1"), c.at("s2"), 4)))
        }
        "accept" => {
            let w = times(level, &ball(), &pair(row, c.at("s1"), c.at("s2"), 4));
            let y = pair(row, c.at("y1"), c.at("y2"), 1);
            let e = accept::exponent(row.d, row.places[0].ln_m, &y, &w.0, accept::energy(&w.0));
            let words = coins(&c.at("key").array(), &c.at("label").array(), 64);
            let passed = accept::accept(&accept::trials(row.z(0)), e, &words.0[..].try_into().unwrap());
            Json::List(vec![Json::Bool(passed), text(e)])
        }
        "digits" | "fresh" | "narrow" => {
            let (j, m) = (c.at("attempt").number() as usize, row.bases.len());
            let x =
                content::content(row, &c.at("digest").array(), &c.at("bind").bytes(), 0, vec![], &[0; 64]);
            match c.at("fn").text() {
                "digits" => digested(&[&x.digits[m * j..m * (j + 1)]
                    .iter()
                    .map(|d| d.map(i32::from))
                    .collect::<Vec<_>>()]),
                "fresh" => digested(&[&content::fresh(row, &x, j)]),
                _ => Json::Bool(x.passes),
            }
        }
        "live" => {
            let live = audit::live(&group(row, &[0; 32], &zeros(k)), &c.at("aud").array());
            Json::List(live.iter().map(|&j| Json::Number(j as i64)).collect())
        }
        "rule" => {
            let (at, x) = (c.at("rank").number() as usize, c.at("inputs").list());
            let signed = |m: usize| x[m].text().parse::<i64>().unwrap();
            let coin = |m: usize| x[m].text().parse::<u64>().unwrap();
            let (z, table) = (row.z(at), accept::exps(row.z(at)));
            Json::Number(
                rule::rule(&row.places[at], z, &table, signed(0), signed(1), signed(2), coin(3), coin(4))
                    .into(),
            )
        }
        "short" | "aligned" => {
            let (v, x) = (row.places[c.at("rank").number() as usize].v, pair(row, c.at("z"), c.at("res"), 1));
            let Some(count) = c.get("count") else {
                return Some(Json::Bool(spread::short(v, &x.one, &x.two) == 1));
            };
            let mut sums = spread::Sums::new(level);
            (0..count.number()).for_each(|_| sums.add(&ball(), &x.one, &x.two, 1));
            Json::Bool(!sums.holds(level, v))
        }
        _ => return None,
    })
}

#[test]
fn the_crate_meets_each_vector_of_a_function() {
    let (mut met, mut missed, mut passed_over) = (0, vec![], vec![]);
    for (at, c) in json::lines("functions.jsonl").iter().enumerate() {
        match answer(c) {
            Some(x) if x == *c.at("out") => met += 1,
            Some(x) => missed.push(format!("line {}, {}: the crate gave {x:?}", at + 1, c.at("fn").text())),
            None => passed_over.push(c.at("fn").text().to_string()),
        }
    }
    // The crate gauss tests the tables and the draws with ties.
    passed_over.retain(|x| x != "table" && x != "sample-tied");
    assert!(
        missed.is_empty() && passed_over.is_empty() && met == 401,
        "{met} met; {missed:#?}; {passed_over:?}"
    );
}

/// The values of signed polynomials mod q, as mldsa holds them.
fn lifted(v: &[Poly]) -> Vec<mldsa::Poly> {
    v.iter().map(|p| p.map(|x| x.rem_euclid(crate::fips::Q) as u32)).collect()
}

#[test]
fn the_ring_samplers_and_hashes_equal_those_of_mldsa() {
    for (suite, set) in [(Suite::Masked65, mldsa::Set::MlDsa65), (Suite::Masked87, mldsa::Set::MlDsa87)] {
        let level = Row::find(suite, 2, 3).unwrap().level;
        for seed in 0..8u8 {
            let (rho, other) = ([seed; 32], [seed + 1; 32]);
            let (ours, theirs) = (crate::fips::expand_a(&level, &rho), mldsa::sample::expand_a(set, &rho));
            let v: Vec<Poly> =
                (0..level.l).map(|l| sample_in_ball(&[seed, l as u8], 60).map(|x| 9_999 * x)).collect();
            let (mut a, mut b) = (zeros(level.k), vec![[0; 256]; level.k]);
            crate::fips::mat_vec(&ours, &v, &mut a);
            theirs.times(&lifted(&v), &mut b);
            assert_eq!(lifted(&a), b);
            mldsa::sample::expand_a(set, &other).times(&lifted(&v), &mut b);
            assert_ne!(lifted(&a), b);
            let c = sample_in_ball(&rho, level.tau);
            assert_eq!(lifted(&[c])[0], mldsa::sample::sample_in_ball(&rho, level.tau));
            let tr = crate::frame::key_hash(&rho);
            let mu = crate::frame::message_hash(&tr, &other, b"message");
            assert_eq!((tr, Some(mu)), (mldsa::hash::tr(&rho), mldsa::hash::mu(&tr, &other, b"message")));
            let w1: Vec<Poly> = a.iter().map(|p| p.map(|x| x % 16)).collect();
            let ctilde = mldsa::hash::commitment_hash(set, &mu, &lifted(&w1));
            assert_eq!(crate::frame::commitment_hash(&level, &mu, &w1), ctilde[..level.hash]);
        }
    }
}
