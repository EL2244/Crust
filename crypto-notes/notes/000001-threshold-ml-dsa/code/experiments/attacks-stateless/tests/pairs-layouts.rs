//! Two layouts under one pad or mask (proofs/stateless-keygen.md, section 6).
//!
//! A party makes each message of key generation by the version that the purpose names. The first two plays ask for
//! one message before and after an upgrade of the honest parties, which restarts them from their disks, and the third
//! asks after it for the first products, whose reply is public. The crate holds one version, so there the upgrade
//! changes nothing. A variant adds a later version of one message, and the parties make this message by their present
//! version. The last play runs on a model of R1, which the crate does not build, with both forms of the rule.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::algebra::{polys, solve, sum};
use attacks_stateless::{fault, report, roomy};
use mldsa::Q;
use mldsa::ring::{add, centre, from_signed, mul, sub};
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine::{self, Window, interpolate, open_window};
use nunatak_stateless::ext;
use nunatak_stateless::keygen::key::{self, VALUES};
use nunatak_stateless::keygen::seeds::{self, Listed};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::pack;
use nunatak_stateless::oracle::{View, derive, lasting, prf, view};
use pairs::{Group, J, Judge, ask};

const NOTHING: &str = "polynomials of s1 0 of 5, forgery false";

fn start() -> (Group, Judge) {
    fault::arm(0);
    let group = Group::generate("attacks-stateless/pairs");
    let judge = Judge::of(&group);
    (group, judge)
}

fn upgrade(group: &mut Group) {
    fault::arm(1);
    for i in 0..3 {
        group.makers[i] = group.restore(i, &group.makers[i].disk().encode());
    }
}

/// The list and the four public replies, which any finished party shows.
fn public(group: &mut Group) -> (Listed, Vec<Vec<u32>>) {
    match ask(&mut group.makers[0], &Request::Marks) {
        Ok(Reply::Marks { last: Some((list, replies, _)), .. }) => (list, replies),
        _ => panic!("marks"),
    }
}

/// The key that values a give under the public cubes.
fn key_of(replies: &[Vec<u32>], a: &[u32]) -> Vec<u32> {
    let square: Vec<u32> = a.iter().map(|&v| mul(v, v)).collect();
    key::key_from(&key::factors(&replies[2][..VALUES]).expect("cubes"), a, &square)
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

/// All values but the first, from the XOR of one list of values in 24 bits each and in 23 bits each. Bit t of the
/// narrow layout meets a bit of the wide one that is zero, or that the narrow one holds at a lower place.
fn unmix(xor: &[u8], count: usize) -> Vec<u32> {
    let mut values = vec![0u32; count];
    for t in 23..23 * count {
        let wide = values[t / 24] >> (t % 24) & 1;
        values[t / 23] |= (u32::from(xor[t / 8] >> (t % 8) & 1) ^ wide) << (t % 23);
    }
    values
}

/// The later version lists the contributions of a forward from last to first.
#[test]
fn two_layouts_of_a_forward() {
    roomy(|| {
        let (mut group, judge) = start();
        let ((list, replies), hello) = (public(&mut group), group.hello(1));
        let forward = |group: &mut Group| {
            let request = Request::Forward { list: list.clone(), hello: hello.clone() };
            let Ok(Reply::Forward(f)) = ask(&mut group.makers[0], &request) else { panic!("a forward") };
            f.item.masked
        };
        let before = forward(&mut group);
        upgrade(&mut group);
        let mixed = xor(&before, &forward(&mut group));
        // J holds the contributions to each set but set J.
        let mut bytes = group.makers[J].disk().committed.as_ref().expect("commits").bytes.clone();
        let order = seeds::shared(&list, 0, 1);
        for (k, &(i, _)) in order.iter().enumerate().filter(|x| x.1.1 == J) {
            let (other, set) = order[order.len() - 1 - k];
            bytes.b[i][J] =
                xor(&mixed[32 * k..32 * k + 32], &bytes.b[other][set]).try_into().expect("32 bytes");
        }
        let pi = group.purpose.digest();
        let kd0 = seeds::first_digest(&pi, &seeds::list_digest(&pi, &list));
        let mut all = seeds::set_seeds(&kd0, &list, J, &bytes);
        all[J] = seeds::set_seeds(&kd0, &list, 0, &bytes)[J];
        let streams = all.map(|seed| {
            let mut x = vec![0; VALUES];
            engine::stream(&seed, &key::label(&key::first_view(&kd0, 0), b"trit"), &mut x);
            x
        });
        let s = key_of(&replies, &sum(&streams.each_ref().map(|x| &x[..])));
        report(
            "one forward between honest parties, asked for twice by J",
            &judge.verdict(&polys(&s)),
            NOTHING,
        );
    })
}

/// The later version packs a value of a set of key tags in 23 bits.
#[test]
fn two_layouts_of_a_set_of_key_tags() {
    roomy(|| {
        let (mut group, judge) = start();
        let fetch = |group: &mut Group| match ask(&mut group.makers[1], &Request::Tags { to: 0, about: J }) {
            Ok(Reply::Given(given)) => given.body,
            _ => panic!("a set"),
        };
        let before = fetch(&mut group);
        upgrade(&mut group);
        let (after, own) = (fetch(&mut group), &group.own);
        let ((chi, masks), mut piece) = (lasting(&own.seeds[0], &own.kd, own.rules, J as u32), Vec::new());
        for p in 0..11 {
            let values = unmix(&xor(&before[6912 * p..], &after[(after.len() - 32) / 11 * p..]), 2304);
            // U - K = chi (f X^k s) on polynomial p, in each of nine rows.
            let factor = if p < 5 { 8 } else { Q - 16 };
            let equation = |at: usize| {
                let (k, chi) = (at / 9, &chi[2816 * (at % 9) + 256 * p..][..256]);
                let at_j = |j: usize| if j + k < 256 { chi[j + k] } else { sub(0, chi[j + k - 256]) };
                let right = sub(values[at] % Q, masks[256 * p + k][at % 9]);
                (0..256).map(|j| mul(factor, at_j(j))).chain([right]).collect()
            };
            piece.extend(solve((1..289).map(equation).collect(), 256).unwrap_or(vec![0; 256]));
        }
        let right = (0..11).filter(|p| piece[256 * p..][..256] == judge.piece(J)[256 * p..][..256]).count();
        let play = "one set of key tags for J as the verifier, fetched twice";
        report(play, &format!("polynomials of piece J {right} of 11"), "polynomials of piece J 0 of 11");
        let s = sum(&[&piece, &own.pieces[0], &own.pieces[1], &own.pieces[2]]);
        report("with the pieces of J", &judge.verdict(&polys(&s)), NOTHING);
    })
}

/// The later engine takes the values a of the first products from last to first, and their masks as before. The
/// coordinator holds no key.
#[test]
fn a_second_run_of_part_b() {
    roomy(|| {
        let (mut group, judge) = start();
        let (list, replies) = public(&mut group);
        upgrade(&mut group);
        let window = Window { segment: 0, lo: 0, hi: VALUES, parties: [0, 1, 2] };
        let points = [0, 1, 2].map(|i| {
            let request = Request::List {
                list: list.clone(),
                deals: Vec::new(),
                forwards: Vec::new(),
                windows: vec![window],
            };
            let Ok(Reply::Accept { mut points, .. }) = ask(&mut group.makers[i], &request) else {
                panic!("points")
            };
            points.remove(0)
        });
        let again = open_window(&window, &points.each_ref().map(|p| &p[..]));
        // o1 less the new reply is a_i^2 - a_j^2 for j = 5634 - i, and each a is one of three roots of its cube.
        let power = |x: u32, e: u32| {
            (0..23).rev().fold(1, |r, i| mul(mul(r, r), if e >> i & 1 == 1 { x } else { 1 }))
        };
        let (unit, middle) = (power(10, (Q - 1) / 3), VALUES / 2);
        let roots = |i: usize| {
            let root = power(replies[2][i], 1_862_315);
            [root, mul(root, unit), mul(root, mul(unit, unit))]
        };
        let fits = |i: usize, a: u32, b: u32| sub(mul(a, a), mul(b, b)) == sub(replies[0][i], again[i]);
        let find =
            |i: usize| roots(i).into_iter().find(|&a| roots(VALUES - 1 - i).iter().any(|&b| fits(i, a, b)));
        let mut a: Vec<u32> = (0..VALUES).map(|i| find(i).unwrap_or(0)).collect();
        let rho = key::rho_of(&replies[2][VALUES..]);
        let tries = roots(middle).map(|root| {
            a[middle] = root;
            key_of(&replies, &a)
        });
        let s = tries.iter().find(|s| key::t_of(&rho, s).is_ok_and(|t| t == replies[3])).unwrap_or(&tries[0]);
        report("the first products, asked for again by the coordinator", &judge.verdict(&polys(s)), NOTHING);
    })
}

/// The purpose of a resharing, which names one version.
fn purpose(old: &Keys) -> View {
    view(b"a purpose of resharing", &old.kd)
}

/// The point of s1 + x_j Rand(pi', 1) that an old party sends new party j in R1 (section 3).
fn point_of_r1(old: &Keys, j: usize) -> Vec<u32> {
    let (i, mut point) = (old.me, vec![0; 1280]);
    let mask = engine::rand_share(&old.seeds, i, &engine::label(b"r1", &purpose(old), 1), 1280);
    for c in 0..1280 {
        let share = (0..4).filter(|&l| l != i).map(|l| mul(engine::weight(l, i), old.pieces[l][c]));
        point[c] = share.fold(mul(engine::point(j), mask[c]), add);
    }
    point
}

/// The masked bytes of the item, with values of the given width. Coins and pad read pi', i, j and the hash of the
/// key. ML-KEM and F are the crate's.
fn item_of_r1(old: &Keys, sigma: &[u8; 64], j: usize, ek: &[u8], bits: u32) -> Vec<u8> {
    let (i, purpose) = (old.me, purpose(old));
    let route =
        Code::new().fixed(&purpose).number(i as u32).number(j as u32).fixed(&seeds::key_hash(ek)).bytes;
    let coins = derive(sigma[..32].try_into().expect("32 bytes"), b"coins", &route);
    let (mut body, shared) = (Vec::new(), ext::encapsulate(ek, &coins).expect("a key").1);
    pack(&point_of_r1(old, j), bits, &mut body);
    let mut pad = vec![0; body.len()];
    prf(&shared, b"r1", &route).squeeze(&mut pad);
    xor(&body, &pad)
}

/// Four old parties send four new ones their points twice. Nobody is corrupt, and the network reads all items. The
/// count of values that it reads is the judge's.
#[test]
fn two_layouts_of_the_points_of_r1() {
    roomy(|| {
        let (group, judge) = start();
        let key = mldsa::PublicKey::expand(mldsa::Set::MlDsa65, &group.own.pk).expect("a key");
        let mut high = [[0; 256]; 6];
        mldsa::encode::pk_decode(mldsa::Set::MlDsa65, &group.own.pk, &mut high);
        for (play, later) in [("by the version that the purpose names", 24), ("by the present version", 23)] {
            let (mut seen, mut read) = (Vec::new(), 0);
            for (i, j) in (0..16).map(|x| (x % 4, x / 4)) {
                let (old, ek) = (group.signer(i), ext::kem_public(&[(16 + 4 * i + j) as u8; 64]));
                let item = |bits| item_of_r1(old.keys(), &group.makers[i].disk().sigma, j, &ek, bits);
                seen.push(unmix(&xor(&item(24), &item(later)), 1280));
                read +=
                    point_of_r1(old.keys(), j).iter().zip(&seen[4 * j + i]).filter(|(x, y)| x == y).count();
            }
            // Two old points give s1 + x_j R, two of these give s1, and the public key shows the first value.
            let at = |j: usize| interpolate(&[0, 1], &[&seen[4 * j], &seen[4 * j + 1]], 0);
            let mut s1 = polys(&interpolate(&[0, 1], &[&at(0), &at(1)], 0));
            for v in -4..=4 {
                let mut t = [[0; 256]; 6];
                s1[0][0] = from_signed(v);
                key.a.times(&s1, &mut t);
                let low = |c: usize| centre(sub(t[c / 256][c % 256], high[c / 256][c % 256] << 13));
                if (0..1536).all(|c| low(c).abs() <= 4100) {
                    break;
                }
            }
            let outcome = format!("values read {read} of 20480, {}", judge.verdict(&s1));
            let expected = if later == 24 {
                "values read 0 of 20480, polynomials of s1 0 of 5, forgery false"
            } else {
                "values read 20464 of 20480, polynomials of s1 5 of 5, forgery true"
            };
            report(&format!("items of R1 {play}"), &outcome, expected);
        }
    })
}
