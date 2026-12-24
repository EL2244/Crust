//! Key generation.
#[path = "common/keys.rs"]
mod common;

use common::Record;
use harness::meter::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::lab::Data;
use seed_engine::name::Request;
use seed_engine::program::Public;
use seed_engine::run::Run;
use seed_engine::{fp, fq, rule};
use yedoma::Abort;
use yedoma::key::{Group, Share};
use yedoma::keygen::{Host, Keygen, Layout};
use yedoma::profile::Profile;

fn terms(p: &Profile, long: Long) -> Terms {
    Terms { n: p.n, f: p.f, holders: [0; 64], long, slots: p.slots }
}

fn dealt(p: &Profile) -> (Vec<Keys>, Record) {
    let record = Record::dealt(p.n, Seeds::Fixed("keygen"));
    (record.deal(&terms(p, Long::Aes), &fixed("keygen/set-up", 0)), record)
}

/// The values from the points of a panel: modulo q, and modulo p in each slot.
fn open(shares: &[Share], panel: u32) -> Vec<Vec<u32>> {
    let mut out = vec![vec![0; 2816]; 1 + shares[0].group().profile.slots];
    for j in (0..shares.len()).filter(|j| panel >> j & 1 == 1) {
        let (long, short) = shares[j].opened();
        out[0]
            .iter_mut()
            .zip(long)
            .for_each(|(x, y)| *x = ring::add(*x, ring::mul(fq::lagrange(panel, j), *y)));
        for (s, points) in short.iter().enumerate() {
            let l = fp::lagrange_at(panel, j, s);
            out[1 + s].iter_mut().zip(points).for_each(|(x, y)| *x = fp::add(*x, fp::mul(l, *y)));
        }
    }
    out
}

/// The count of coefficients whose sharings hold different integers.
fn apart(values: &[Vec<u32>]) -> usize {
    let differs =
        |i: &usize| values[1..].iter().any(|v| v[*i] as i32 != ring::centre(values[0][*i]).rem_euclid(1021));
    (0..2816).filter(differs).count()
}

/// Tests that all points fit degree f, that all sharings agree and that t is A s_1 + s_2. It gives the key.
fn check(shares: &[Share]) -> Vec<u32> {
    let (g, n) = (&shares[0].group(), shares.len());
    let (low, all) = ((1u32 << (g.profile.f + 1)) - 1, (1u32 << n) - 1);
    let first = open(shares, low);
    assert!((1..n).all(|from| open(shares, (low << from | low << from >> n) & all) == first));
    assert!(open(shares, low >> 1)[0] != first[0] && apart(&first) == 0);
    assert!(shares.iter().enumerate().all(|(v, s)| s.group().encode() == g.encode() && s.me() == v));
    let (polys, mut t) = (first[0].as_chunks::<256>().0, [[0; 256]; 6]);
    g.a.times(&polys[..5], &mut t);
    (0..6).for_each(|i| ring::add_assign(&mut t[i], &polys[5 + i]));
    assert_eq!(t, g.t);
    first[0].clone()
}

/// Signs with the key in the clear, under the stock verifiers.
fn signs(g: &Group, s: &[u32]) {
    let (rho, polys) = (g.pk[..32].try_into().unwrap(), s.as_chunks::<256>().0);
    let (s1, s2, t0) = ([[0; 256]; 7], [[0; 256]; 8], [[0; 256]; 8]);
    let mut parts = mldsa::encode::SecretParts { rho, key: [1; 32], tr: g.tr, s1, s2, t0 };
    parts.s1[..5].copy_from_slice(&polys[..5]);
    parts.s2[..6].copy_from_slice(&polys[5..]);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    assert!(mldsa::sign(MlDsa65, &sk, b"", b"m", &[0; 32], &mut sig));
    harness::stock::assert_verifies(&g.pk, b"", b"m", &sig);
}

#[test]
fn a_generated_key_is_short_uniform_and_signs() {
    let spare = Profile { n: 6, ..Profile::least(2) };
    let rows = [1, 2, 3, 4, 6, 7]
        .map(Profile::least)
        .into_iter()
        .chain([spare])
        .chain([1, 2, 3, 4].map(Profile::packed));
    for (i, p) in rows.enumerate() {
        let (mut m, long) = (Meter::new(p.n), [Long::Aes, Long::Keccak][(i == 1) as usize]);
        let keys = common::set_up(&mut m, &terms(&p, long), Seeds::Fixed("keygen")).unwrap();
        let record = Record::run(p.n, Seeds::Fixed("keygen"));
        let shares = common::generate(&mut m, &p, (&keys, &record), Seeds::Fixed("keygen"), 0).unwrap();
        let s = check(&shares);
        let counts: Vec<f64> =
            (-4..5).map(|x| s.iter().filter(|&&y| ring::centre(y) == x).count() as f64).collect();
        let mean = 2816.0 / 9.0;
        assert_eq!(counts.iter().sum::<f64>(), 2816.0);
        assert!(counts.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>() < 35.0, "{counts:?}");
        signs(shares[0].group(), &s);
    }
}

type Ends = Result<Vec<Result<Share, Abort>>, Abort>;

fn passed(ends: &Ends) -> usize {
    ends.as_ref().map_or(0, |all| all.iter().filter(|e| e.is_ok()).count())
}

/// A run in which the reply at one open place changes for all holders.
fn lie(p: Profile, without: u64, place: fn(&Layout) -> Public, change: &dyn Fn(&mut [u8])) -> Ends {
    let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
        let (plan, at) = (host.layout().0, host.layout().0.place_of_public(place(host.layout().1)));
        for v in (0..p.n).filter(|_| round == plan.round(at) + 1) {
            change(&mut replies[v][plan.reply_at(at, v)]);
        }
    };
    let (keys, record) = dealt(&p);
    common::generate_with(
        &mut Meter::new(p.n),
        &vec![p; p.n],
        (&keys, &record),
        Seeds::Fixed("lies"),
        0,
        without,
        &mut lie,
    )
}

#[test]
fn false_replies_are_refused() {
    let places: [fn(&Layout) -> Public; 5] = [
        |l| l.slots[0].opened[0].1,
        |l| l.slots[0].digits[0],
        |l| l.slots[0].digits[9],
        |l| l.rho,
        |l| l.t[1].1,
    ];
    for p in [Profile::least(1), Profile::packed(1)] {
        assert_eq!(passed(&lie(p, 0, places[0], &|_| {})), p.n);
        assert!(places.iter().all(|&at| passed(&lie(p, 0, at, &|b| b[0] ^= 1)) == 0));
        // With no rows for open places a false digit parts the two sharings.
        let shares: Vec<_> =
            lie(p, rule::OPEN_ROWS, places[1], &|b| b[0] ^= 1).unwrap().into_iter().flatten().collect();
        assert_eq!(apart(&open(&shares, 3)), 1);
    }
}

#[test]
fn too_few_kept_candidates_fail_the_run() {
    let zeros = |count: usize| {
        let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
            let (plan, l) = host.layout();
            for (v, at) in
                (0..3).flat_map(|v| (6..10).map(move |i| (v, plan.place_of_public(l.slots[0].digits[i]))))
            {
                if round == plan.round(at) + 1 {
                    replies[v][plan.reply_at(at, v)][..count].fill(0);
                }
            }
        };
        let ((keys, record), rules) = (dealt(&Profile::least(1)), rule::OPEN_ROWS);
        common::generate_with(
            &mut Meter::new(3),
            &[Profile::least(1); 3],
            (&keys, &record),
            Seeds::Fixed("few"),
            0,
            rules,
            &mut lie,
        )
    };
    assert_eq!(passed(&zeros(4)), 3);
    assert!(matches!(zeros(20), Err(Abort::Test)));
}

#[test]
fn a_failed_public_test_in_any_slot_fails_the_run() {
    let p = Profile::packed(1);
    let run = |places: &dyn Fn(&Layout) -> Vec<Public>, change: &dyn Fn(&mut [u8])| {
        let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
            let (plan, l) = host.layout();
            for at in places(l).into_iter().map(|x| plan.place_of_public(x)) {
                for v in (0..p.n).filter(|_| round == plan.round(at) + 1) {
                    change(&mut replies[v][plan.reply_at(at, v)]);
                }
            }
        };
        let ((keys, record), rules, seeds) = (dealt(&p), rule::OPEN_ROWS, Seeds::Fixed("slots"));
        common::generate_with(&mut Meter::new(p.n), &[p; 4], (&keys, &record), seeds, 0, rules, &mut lie)
    };
    for s in 0..2 {
        let (tops, cubes) =
            (|l: &Layout| l.slots[s].digits[6..].to_vec(), |l: &Layout| vec![l.slots[s].trits.2]);
        assert_eq!(passed(&run(&tops, &|b| b[..1].fill(0))), p.n);
        assert!(matches!(run(&tops, &|b| b[..20].fill(0)), Err(Abort::Test)));
        // 2 is no cube modulo q, and 1 is one.
        let first = |x: u8| move |b: &mut [u8]| (b[0], b[1], b[2]) = (x, 0, b[2] & 128);
        assert!(run(&cubes, &first(1)).is_ok());
        assert!(matches!(run(&cubes, &first(2)), Err(Abort::Test)));
    }
}

/// A run among three or four in which holder 0 changes the bits that it enters in one vector.
fn cheat(p: Profile, without: u64, long: bool, run: u64) -> Vec<Result<Share, Abort>> {
    let ((keys, record), mut sent) = (dealt(&p), Vec::new());
    let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
    let mut parties: Vec<Keygen> = (0..p.n)
        .map(|j| {
            let (mut party, salt) =
                Keygen::new(&p, record.with(&keys[j]), &Seeds::Fixed("keygen/cheat").get("keygen", j, run))
                    .unwrap();
            party.leave_out(without);
            sent.push(salt);
            party
        })
        .collect();
    let mut flip = |l: &Layout, run: &mut Run| {
        let bin = l.dealing.bins.iter().find(|b| b.owner == 0 && (b.inputs.len() == 23) == long).unwrap();
        if let (0, Data::Words(x)) = (run.done(), run.values_mut(bin.inputs[1])) {
            x[0] ^= 1;
        }
    };
    for round in 0.. {
        let replies = host.round(&sent).unwrap();
        if parties[0].waits_for_verdict() {
            return parties.into_iter().zip(replies).map(|(s, b)| s.finish(&b)).collect();
        }
        for j in 0..p.n {
            let cheats = j == 0 && round > 0;
            let out = if cheats {
                parties[j].step_with(&keys[j], &replies[j], &mut flip)
            } else {
                parties[j].step(&keys[j], &replies[j])
            };
            sent[j] = out.unwrap();
        }
    }
    unreachable!()
}

#[test]
fn false_bits_of_a_dealer_are_refused() {
    for p in [Profile::least(1), Profile::packed(1)] {
        for (long, rule) in [(true, rule::LINK_SUMS), (false, rule::SHORT_SUMS)] {
            assert!(cheat(p, 0, long, 0).iter().all(|e| matches!(e, Err(Abort::Test))));
            // The changed candidate may be one that is dropped.
            let parts = |run| {
                let shares: Vec<_> = cheat(p, rule, long, run).into_iter().flatten().collect();
                assert_eq!(shares.len(), p.n);
                apart(&open(&shares, 3)) > 0
            };
            assert!((0..4).any(parts));
        }
    }
}

#[test]
fn other_profiles_and_requests_are_refused() {
    let (p, fresh) = (Profile::least(1), [1; 64]);
    let (keys, record) = dealt(&p);
    for other in [Profile::least(2), Profile::packed(1), Profile { approvers: 1, ..p }] {
        assert!(matches!(Keygen::new(&other, record.with(&keys[0]), &fresh), Err(Abort::Order)));
        assert!(Host::new(&other, &keys[0].terms, &keys[0].name).is_err());
    }
    let run = |last: Profile| {
        common::generate_with(
            &mut Meter::new(3),
            &[p, p, last],
            (&keys, &record),
            Seeds::Fixed("other"),
            0,
            0,
            &mut |_, _, _| {},
        )
    };
    assert_eq!(passed(&run(p)), 3);
    assert!(matches!(run(Profile { approvers: 3, ..p }), Err(Abort::Order)));
    let salts = |lengths: &[usize]| {
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        host.round(&lengths.iter().map(|&n| vec![0; n]).collect::<Vec<_>>()).err()
    };
    assert_eq!(
        [salts(&[64; 3]), salts(&[64, 64, 63]), salts(&[65, 64, 64]), salts(&[64; 2]), salts(&[64; 4])],
        [None, Some(Abort::Malformed), Some(Abort::Malformed), Some(Abort::Order), Some(Abort::Order)]
    );
    for dealer in [None, Some(&[6; 32][..]), Some(&record.digest()[..])] {
        assert!(matches!(Keygen::new(&p, (&keys[0], dealer, &record.kems), &fresh), Err(Abort::Order)));
    }
    // Other keys under the same name are refused in a later step.
    for change in [0, 1] {
        let (mut stored, (mut party, salt)) =
            (keys[0].encode().to_vec(), Keygen::new(&p, record.with(&keys[0]), &fresh).unwrap());
        stored[140] ^= change;
        let (mut host, other) =
            (Host::new(&p, &keys[0].terms, &keys[0].name).unwrap(), Keys::forged(&stored));
        let request = host.round(&[salt, vec![1; 64], vec![2; 64]]).unwrap().remove(0);
        assert_eq!(party.step(&other, &request).is_ok(), change == 0);
    }
    // A request with a body ends the run, and no second request is taken.
    for body in [vec![], vec![0]] {
        let (mut party, salt) = Keygen::new(&p, record.with(&keys[0]), &fresh).unwrap();
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        let plain = host.round(&[salt, vec![0; 64], vec![0; 64]]).unwrap().remove(0);
        let asked = Request { body: body.clone(), ..Request::decode(&plain).unwrap() }.encode();
        assert_eq!(party.step(&keys[0], &asked).is_ok(), body.is_empty());
        assert!(party.step(&keys[0], &plain).is_err());
    }
}
