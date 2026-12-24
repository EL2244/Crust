//! Values that an independent implementation can form from the seeds, and digests that pin whole runs.
mod common;

use common::{DOMAIN, World};
use harness::seed::{Seeds, fixed};
use harness::{Meter, Vectors};
use mldsa::Q;
use nilas::blame::plausible;
use nilas::certificate::{Identity, Terms};
use nilas::challenge::{ball, steer};
use nilas::coordinator::Opening;
use nilas::draw::THRESHOLDS;
use nilas::hash::h;
use nilas::ledger::{Ledger, charge, cosine};
use nilas::list::{Group, List};
use nilas::params::ROWS;
use nilas::party::Offer;
use nilas::suite::{HASH, SET};
use nilas::vector::{K, L, ShortK, ShortL, dec};

const HEAD: &str = "Nilas. One run at 2 of 3 with every seed and message, single parts, and whole runs by digest.
Identity keys are ML-DSA-65.KeyGen_internal on the identity seeds, and the list is its head and then the keys. In the
first run the salts are 32 bytes of 1 (Open), 2 and 3 (Reveal), and vouches take rnd = 0. A name that ends in digest
holds the first 32 bytes of SHAKE256 on the value. Numbers are little-endian.
Lines on a row. Numbers are b, b_z, B, the cap, R, and the bounds and variances of the response test. Challenge k is
SampleInBall on the 48 bytes (k mod 256, k / 256, 0, ..), and a new ledger takes challenges from k = 0 until one does
not fit. Steer runs on the vector whose values are 5,455 times their place from 0 to 1,535, under the first run's
matrix. A largest size s is the last at which the test passes on challenge 0, with all else zero: one value of z or
of the gap, a whole polynomial of z, or the gap with s COS[k] / 2^16, rounded toward zero, at place k of each
polynomial.
In the run at 17 of 17, party i has the identity seed of 32 bytes i, and 64 bytes of i, i + 100 and i + 200 as seed
and lasting secret of Offer and as seed of each Commit. Its salts are zero, message k is the byte k under the empty
context, its list ends at 1000, and its terms and domain are those of the first run.
The transcripts pin runs of this crate's own driver.";

#[test]
fn vectors() {
    let larger =
        HEAD.replace("65.Key", "87.Key").replace("48 bytes", "64 bytes").replace("1,535", "2,047, mod q");
    let head = if K == 8 { &larger } else { HEAD };
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/nilas.txt"), head);
    let world = World::new(SET, 2, 3, Seeds::Fixed("vectors"));
    let group = &world.group;
    for i in 0..3 {
        v.bytes(&format!("identity seed {}", i + 1), &world.seeds.get::<32>("identity", i, 0));
    }
    v.bytes("list head", &world.list[..11]);
    v.bytes("list hash", &group.list().hash);
    v.bytes("domain", &DOMAIN);
    v.bytes("rho", &group.basis().rho);
    let terms = Terms { not_before: 100, not_after: 200, note: b"note".to_vec() };
    v.bytes("terms", &terms.encode());

    let parties = [1u8, 3];
    let seed = |v: &mut Vectors, name: &str, i: u8| {
        let seed: [u8; 64] = fixed(name, i as u64);
        v.bytes(&format!("{name} {i}"), &seed);
        seed
    };
    let show = |v: &mut Vectors, name: &str, replies: &[Vec<u8>]| {
        for (i, reply) in parties.iter().zip(replies) {
            v.bytes(&format!("{name} {i}"), reply);
        }
    };
    let offer =
        |i| Offer::new(group, i, &seed(&mut v, "share seed", i), &seed(&mut v, "lasting", i)).unwrap();
    let (offers, sent): (Vec<_>, Vec<_>) = parties.map(offer).into_iter().unzip();
    show(&mut v, "offer", &sent);
    let (opening, request) = Opening::new(group, &parties, &sent, &[1; 32], &terms).unwrap();
    v.bytes("open request", &request);
    let opened = offers.into_iter().map(|o| o.open(group, &request, &terms).unwrap());
    let (opened, openings): (Vec<_>, Vec<_>) = opened.unzip();
    show(&mut v, "share opening", &openings);
    let (mut key, request) = opening.finish(group, &openings).unwrap();
    v.bytes("public key", key.public_key());
    let (mut signers, statements): (Vec<_>, Vec<_>) =
        opened.into_iter().map(|o| o.finish(group, &request).unwrap()).unzip();
    v.digest("statement digest", statements[0].bytes());
    let vouch =
        |j: usize| statements[j].vouch(group, &world.identities[parties[j] as usize - 1], &[0; 32]).unwrap();
    v.digest("certificate with zero rnd digest", &key.certificate(group, &[vouch(0), vouch(1)]).unwrap());

    for (k, (ctx, message)) in [(&b""[..], &b"first"[..]), (b"context", b"second")].into_iter().enumerate() {
        v.bytes("context", ctx);
        v.bytes("message", message);
        let name = format!("nonce seed {k}");
        let commit = |j: usize| signers[j].commit(group, &seed(&mut v, &name, parties[j])).unwrap();
        let (nonces, sent): (Vec<_>, Vec<_>) = [0, 1].map(commit).into_iter().unzip();
        show(&mut v, "commitment", &sent);
        let (session, request) = key.reveal(group, &sent, &[2 + k as u8; 32], ctx, message).unwrap();
        v.bytes("reveal request", &request);
        let moves =
            signers.iter_mut().zip(nonces).map(|(s, y)| s.reveal(group, y, &request, ctx, message).unwrap());
        let (bound, openings): (Vec<_>, Vec<_>) = moves.unzip();
        show(&mut v, "nonce opening", &openings);
        let (asked, request) = session.answer(group, &key, &openings).unwrap();
        let moves = signers.iter_mut().zip(bound).map(|(s, b)| s.answer(group, b, &request).unwrap());
        let responses: Vec<_> = moves.collect();
        show(&mut v, "response", &responses);
        v.bytes("signature", &key.combine(group, asked, &responses).unwrap().unwrap());
    }

    let c_tilde: [u8; HASH] = fixed("challenge", 0);
    v.bytes("commitment hash", &c_tilde);
    let cost: Vec<u8> = charge(&ball(&h(&c_tilde))).iter().flat_map(|x| x.to_le_bytes()).collect();
    v.bytes("charge", &cost);

    let words = |xs: &[u64]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
    v.digest("thresholds at 16 bytes digest", &THRESHOLDS.map(u128::to_le_bytes).concat());
    v.digest(
        "cosines 0 to 511 at 4 bytes digest",
        &(0..512).flat_map(|k| cosine(k).to_le_bytes()).collect::<Vec<_>>(),
    );
    for row in ROWS {
        let name = |what: &str| format!("row {} {what}", row.t_max);
        let numbers =
            [row.w_bits, row.z_bits, row.budget, row.cap, row.radius, row.z_sup, row.z_poly, row.e_sup];
        let numbers = [&numbers[..], &[row.e_norm, row.v0, row.vs]].concat();
        v.text(&name("weights"), &format!("{:?}", [row.s1, row.s2, row.y1, row.y2]));
        v.text(&name("numbers"), &format!("{numbers:?}"));
        let all: Vec<u64> = (0..1 << row.w_bits).map(|x| dec(x, row.w_bits) as u64).collect();
        v.digest(&name("Dec of all values at 8 bytes digest"), &words(&all));
        let w = std::array::from_fn(|i| std::array::from_fn(|j| 5455 * (256 * i + j) as u32 % Q));
        v.text(
            &name("offset for 5455 times the place"),
            &steer(&w, &group.basis().column, row.radius).to_string(),
        );
        let nth = |k: usize| ball(&h(&[&[k as u8, (k >> 8) as u8][..], &[0; HASH - 2]].concat()));
        for open in [0, 1, 3] {
            let mut ledger = Ledger::empty();
            let fit = (0..).take_while(|&k| ledger.spend(&nth(k), open, row.budget)).count();
            v.text(&name(&format!("challenges that fit with {open} open")), &fit.to_string());
        }
        let largest = |shape: &dyn Fn(i32, &mut ShortL, &mut ShortK)| {
            let sizes: Vec<i32> = (0..1 << 18).collect();
            let passes = |&s: &i32| {
                let (mut z, mut e) = ([[0; 256]; L], [[0; 256]; K]);
                shape(s, &mut z, &mut e);
                plausible(&row, &nth(0), &z, &e)
            };
            (sizes.partition_point(passes) - 1).to_string()
        };
        let wave = |s: i32, k: usize| (s as i64 * cosine(k) as i64 / 65536) as i32;
        v.text(&name("largest value of z"), &largest(&|s, z, _| z[0][0] = s));
        v.text(&name("largest value of the gap"), &largest(&|s, _, e| e[0][0] = s));
        v.text(&name("largest flat polynomial"), &largest(&|s, z, _| z[0].fill(s)));
        v.text(&name("largest wave"), &largest(&|s, _, e| *e = [std::array::from_fn(|k| wave(s, k)); K]));
    }

    let parties: Vec<u8> = (1..=17).collect();
    let identities: Vec<_> = parties.iter().map(|&i| Identity::from_seed(SET, &[i; 32]).unwrap()).collect();
    let keys: Vec<_> = identities.iter().map(|k| k.public_key().to_vec()).collect();
    let group = &Group::new(&List::encode(SET, 17, 1000, &keys), &DOMAIN).unwrap();
    let offers = parties.iter().map(|&i| Offer::new(group, i, &[i; 64], &[i + 100; 64]).unwrap());
    let (offers, sent): (Vec<_>, Vec<_>) = offers.unzip();
    let (opening, request) = Opening::new(group, &parties, &sent, &[0; 32], &terms).unwrap();
    v.digest("17 of 17 open request digest", &request);
    let opened = offers.into_iter().map(|o| o.open(group, &request, &terms).unwrap());
    let (opened, openings): (Vec<_>, Vec<_>) = opened.unzip();
    let (mut key, request) = opening.finish(group, &openings).unwrap();
    v.digest("17 of 17 public key digest", key.public_key());
    let mut signers: Vec<_> = opened.into_iter().map(|o| o.finish(group, &request).unwrap().0).collect();
    for k in 0..3 {
        let moves = signers.iter_mut().zip(&parties).map(|(s, &i)| s.commit(group, &[i + 200; 64]).unwrap());
        let (nonces, sent): (Vec<_>, Vec<_>) = moves.unzip();
        let (session, request) = key.reveal(group, &sent, &[0; 32], b"", &[k]).unwrap();
        v.digest("17 of 17 reveal request digest", &request);
        let moves =
            signers.iter_mut().zip(nonces).map(|(s, y)| s.reveal(group, y, &request, b"", &[k]).unwrap());
        let (bound, openings): (Vec<_>, Vec<_>) = moves.unzip();
        let (asked, request) = session.answer(group, &key, &openings).unwrap();
        let moves = signers.iter_mut().zip(bound).map(|(s, b)| s.answer(group, b, &request).unwrap());
        let responses: Vec<_> = moves.collect();
        v.digest("17 of 17 responses digest", &responses.concat());
        v.digest("17 of 17 signature digest", &key.combine(group, asked, &responses).unwrap().unwrap());
    }

    for row in ROWS {
        let t = row.t_max;
        let mut world = World::new(SET, t, t, Seeds::Fixed("rows"));
        let mut meter = Meter::new(t).with_transcript();
        let mut live = world.keygen(&mut meter, &(0..t).collect::<Vec<_>>()).unwrap();
        world.sign(&mut meter, &mut live, b"", b"message").unwrap();
        v.bytes(&format!("transcript at {t} of {t}"), &meter.transcript());
    }
    v.finish();
}
