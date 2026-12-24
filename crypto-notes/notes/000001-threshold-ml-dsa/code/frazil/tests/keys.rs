//! Key generation.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod common;

use frazil::key::{CAPS, Group, Share};
use frazil::keygen::{Host, Keygen, Layout};
use frazil::profile::{Form, Profile};
use frazil::{Abort, families, lab};
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fixed};
use mldsa::Set::MlDsa65;
use mldsa::ring;
use seed_engine::keys::{self, Keys, Long, Origin, Report, Terms};
use seed_engine::lab::Data;
use seed_engine::program::{Public, members};
use seed_engine::run::Run;
use seed_engine::setup::holders;
use seed_engine::{fq, gr, hash, large, lifts, rule, sealed};

fn kems(p: &Profile) -> Vec<Vec<u8>> {
    common::kems(p.n, Seeds::Fixed("keygen"))
}

fn terms(p: &Profile, long: Long) -> Terms {
    Terms { n: p.n, f: p.f, holders: holders(&kems(p)).unwrap(), long, slots: p.slots }
}

fn dealt(p: &Profile) -> Vec<Keys> {
    let (terms, seed, family) = (terms(p, Long::Aes), fixed("keygen/set-up", 0), families::covering(p));
    let keys = match &family {
        Some(on) => keys::deal_on(&terms, on, &[5; 64], &seed),
        None => keys::deal(&terms, &[5; 64], &seed),
    };
    common::as_run(keys.unwrap(), family.as_ref())
}

#[test]
fn a_plain_share_fits_no_sealed_keys() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
    let fits = |keys: Vec<Keys>| lab::deal(&p, &keys, &[1; 64]).0[0].fits(&keys[0]);
    let seal = |k| sealed::attach(k, &[3; 32], &mut sealed::Process::new(&[1; 64])).unwrap();
    let plain = || keys::deal(&terms(&p, Long::Aes), &[5; 64], &[1; 64]).unwrap();
    assert!(fits(plain()) && !fits(plain().into_iter().map(seal).collect()));
}

/// The values from the points of a panel, as integers: s_1 in each lane, the key in each slot, and Gamma.
fn open(shares: &[Share], panel: u32) -> Vec<Vec<i64>> {
    let (p, mut out) = (shares[0].group().profile, Vec::new());
    for s in 0..p.lanes() {
        let term = |i, j: usize| ring::mul(fq::lagrange_at(panel, j, s + 1), shares[j].points().0[s][i]);
        let value = |i| members(panel).into_iter().fold(0, |x, j| ring::add(x, term(i, j)));
        out.push((0..1280).map(|i| ring::centre(value(i)) as i64).collect());
    }
    for s in 0..p.slots {
        let mut sum = vec![0; p.small().m * 2816];
        for j in members(panel) {
            let weight = gr::lagrange(p.small(), panel, j, p.slot(s));
            gr::add_scaled(p.small(), &mut sum, &shares[j].points().1[s], &weight, p.held());
        }
        lifts::cut(&mut sum, p.held());
        out.push(sum.iter().map(|&x| (x as i64) << (64 - p.held()) >> (64 - p.held())).collect());
    }
    let term = |i, j: usize| large::mul(large::lagrange(panel, j), shares[j].points().2[i]);
    let value = |i| members(panel).into_iter().fold(0, |x, j| large::add(x, term(i, j)));
    let plain = |i| large::add(large::mul(value(i), large::inverse(p.factor())), 1 << 40) as i64 - (1 << 40);
    out.push((0..128).map(plain).collect());
    out
}

/// Whether all forms hold one key with its Gamma and t.
fn agree(g: &Group, values: &[Vec<i64>]) -> bool {
    let (p, key) = (g.profile, &values[g.profile.lanes()]);
    let small: Vec<i32> = key[..2816].iter().map(|&x| x as i32).collect();
    let (polys, mut t) = (small.iter().map(|&x| ring::from_signed(x)).collect::<Vec<_>>(), [[0; 256]; 6]);
    g.matrix().times(&polys.as_chunks::<256>().0[..5], &mut t);
    (0..6).for_each(|i| ring::add_assign(&mut t[i], &polys.as_chunks::<256>().0[5 + i]));
    let forms = values[..p.lanes()].iter().all(|v| v[..] == key[..1280])
        && values[p.lanes()..][..p.slots].iter().all(|v| v == key && v[2816..].iter().all(|&x| x == 0));
    forms
        && small.iter().all(|x| x.abs() <= 4)
        && values[values.len() - 1] == lab::gamma(&small)
        && t == *g.t()
}

/// Tests that all points fit degree f and that all forms agree. It gives the key.
fn check(shares: &[Share]) -> Vec<i32> {
    let (g, p) = (&shares[0].group(), shares[0].group().profile);
    let first = open(shares, p.arc(0, p.f + 1));
    assert!((1..p.n).all(|from| open(shares, p.arc(from, p.f + 1)) == first));
    assert!(open(shares, p.arc(0, p.f))[0] != first[0] && agree(g, &first));
    assert!(shares.iter().enumerate().all(|(v, s)| s.group().encode() == g.encode() && s.me() == v));
    first[p.lanes()][..2816].iter().map(|&x| x as i32).collect()
}

/// Signs with the key in the clear, under the stock verifiers.
fn signs(g: &Group, s: &[i32]) {
    let (rho, all) =
        (g.pk()[..32].try_into().unwrap(), s.iter().map(|&x| ring::from_signed(x)).collect::<Vec<_>>());
    let (s1, s2, t0) = ([[0; 256]; 7], [[0; 256]; 8], [[0; 256]; 8]);
    let mut parts = mldsa::encode::SecretParts { rho, key: [1; 32], tr: *g.tr(), s1, s2, t0 };
    parts.s1[..5].copy_from_slice(&all.as_chunks::<256>().0[..5]);
    parts.s2[..6].copy_from_slice(&all.as_chunks::<256>().0[5..]);
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t()[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    assert!(mldsa::sign(MlDsa65, &sk, b"", b"m", &[0; 32], &mut sig));
    harness::stock::assert_verifies(g.pk(), b"", b"m", &sig);
}

#[test]
fn a_generated_key_is_short_uniform_and_signs() {
    let rows = [(3, 3, 1), (3, 4, 1), (5, 5, 2), (5, 7, 2), (7, 10, 3), (9, 9, 4), (9, 13, 4)];
    for (i, (t, n, f)) in rows.into_iter().enumerate() {
        let p = Profile::row([Form::Three, Form::Two][i % 2], t, n, f).unwrap();
        let (mut m, long) = (Meter::new(n), [Long::Aes, Long::Keccak][(i == 1) as usize]);
        let keys = common::set_up(&mut Meter::new(n), &terms(&p, long), Seeds::Fixed("keygen")).unwrap();
        m.begin(Phase::Keygen);
        let shares = common::once(&mut m, &p, &keys, Seeds::Fixed("keygen"), 0).unwrap();
        let (s, tally) = (check(&shares), m.of(Phase::Keygen));
        let most = |v: &[u64]| v.iter().max().unwrap() / 1000;
        println!(
            "{t} of {n}: {} kB, {} kB in, {} rounds",
            most(&tally.sent),
            most(&tally.received),
            tally.rounds
        );
        assert!(most(&tally.sent) <= if n > 3 * f { 67 } else { 91 });
        let counts: Vec<f64> = (-4..5).map(|x| s.iter().filter(|&&y| y == x).count() as f64).collect();
        let mean = 2816.0 / 9.0;
        assert!(counts.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>() < 35.0, "{counts:?}");
        assert!(
            lab::meets(&s)
                && shares.iter().zip(&keys.0).all(|(x, k)| x.fits(k))
                && !shares[0].fits(&keys.0[1])
        );
        let again = Share::decode(&shares[1].encode()).unwrap();
        assert!(again.encode() == shares[1].encode() && again.encode().len() == again.stored_bytes());
        signs(shares[0].group(), &s);
    }
}

type Ends = Result<Vec<Result<Share, Abort>>, Abort>;

fn passed(ends: &Ends) -> usize {
    ends.as_ref().map_or(0, |all| all.iter().filter(|e| e.is_ok()).count())
}

fn small() -> [Profile; 2] {
    [3, 4].map(|n| Profile::row(Form::Three, 3, n, 1).unwrap())
}

/// A run in which the reply at one open place changes for all holders. It also gives the last round that was played.
fn lie(
    p: Profile,
    lab: (u64, [u64; 2]),
    place: fn(&Layout) -> Public,
    change: &dyn Fn(&mut [u8]),
) -> (Ends, usize) {
    let mut last = 0;
    let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
        let (plan, at) = (host.layout().0, host.layout().0.place_of_public(place(host.layout().1)));
        last = round;
        for v in (0..p.n).filter(|_| round == plan.round(at) + 1) {
            change(&mut replies[v][plan.reply_at(at, v)]);
        }
    };
    let seeds = (Seeds::Fixed("lies"), 0);
    let ends = common::generate_with(
        &mut Meter::new(p.n),
        &vec![p; p.n],
        (&dealt(&p), &kems(&p)),
        seeds,
        lab,
        &mut lie,
    );
    (ends, last)
}

#[test]
fn false_replies_are_refused() {
    let places: [fn(&Layout) -> Public; 8] = [
        |l| l.moved[0].1,
        |l| l.trits[1].2,
        |l| l.bits.1,
        |l| l.picked.1,
        |l| l.masked.1,
        |l| l.verdict.1,
        |l| l.rho,
        |l| l.t[1].1,
    ];
    for p in small().into_iter().chain(Profile::row(Form::Three, 7, 9, 3)) {
        assert_eq!(passed(&lie(p, (0, CAPS), places[0], &|_| {}).0), p.n);
        assert!(places.iter().all(|&at| passed(&lie(p, (0, CAPS), at, &|b| b[0] ^= 1).0) == 0));
        // With no rows for open places a false sum of key and mask parts the forms of the key from Gamma.
        let ends = lie(p, (rule::OPEN_ROWS, CAPS), places[0], &|b| b[0] ^= 1).0;
        let shares: Vec<_> = ends.unwrap().into_iter().flatten().collect();
        assert!(shares.len() == p.n && !agree(shares[0].group(), &open(&shares, p.arc(0, p.f + 1))));
    }
}

#[test]
fn the_key_test_holds_at_its_edges() {
    for p in small() {
        let shares: Vec<_> = lie(p, (0, CAPS), |l| l.rho, &|_| {}).0.unwrap().into_iter().flatten().collect();
        let g = lab::gamma(&check(&shares));
        let [a, b] = [g[0] as u64, g[1..].iter().map(|x| x * x).sum::<i64>() as u64];
        assert_eq!(passed(&lie(p, (0, [a, b]), |l| l.rho, &|_| {}).0), p.n);
        for caps in [[a - 1, b], [a, b - 1], [0, 0]] {
            // All stop on the reply to round 13, before rho opens.
            let (ends, last) = lie(p, (0, caps), |l| l.rho, &|_| {});
            assert!(matches!(ends, Err(Abort::Test)) && last == 14);
            // A coordinator that shows the product 1 is caught at the verdict, and passes with no rows.
            assert_eq!(passed(&lie(p, (0, caps), |l| l.verdict.1, &|x| x[0] = 1).0), 0);
            assert_eq!(passed(&lie(p, (rule::OPEN_ROWS, caps), |l| l.verdict.1, &|x| x[0] = 1).0), p.n);
        }
    }
}

#[test]
fn zeros_and_too_few_candidates_fail_the_run() {
    let places: [fn(&Layout) -> Public; 3] = [|l| l.trits[0].2, |l| l.bits.1, |l| l.picked.1];
    for (i, at) in places.into_iter().enumerate() {
        let zero = |x: &mut [u8]| {
            x[..[6, 6, 31][i]].fill(0);
            x[6] &= !1;
        };
        let (ends, last) = lie(small()[0], (rule::OPEN_ROWS, CAPS), at, &zero);
        assert!(matches!(ends, Err(Abort::Test)) && (i == 2 || last == 3 - i));
    }
    // One candidate, or a reply above 1, stops all at once. Two candidates let the run go on.
    let last = |replies: [u64; 6]| {
        let show = |x: &mut [u8]| {
            let mut bytes = Vec::new();
            seed_engine::wire::put_wide(&mut bytes, &replies, 49);
            x.copy_from_slice(&bytes);
        };
        lie(small()[0], (rule::OPEN_ROWS, CAPS), places[2], &show).1
    };
    assert!(last([0, 0, 1, 0, 0, 0]) == 6 && last([1, 1, 0, 0, 0, 2]) == 6 && last([0, 1, 0, 0, 1, 0]) > 6);
    assert!([[2, 1, 1, 0, 0, 0], [1, 2, 1, 0, 0, 0], [1, 1, 2, 0, 0, 0]].into_iter().all(|x| last(x) == 6));
}

#[test]
fn a_zero_in_any_piece_of_trits_stops_the_run_at_once() {
    let pieces: [fn(&Layout) -> Public; 3] = [|l| l.trits[0].2, |l| l.trits[1].2, |l| l.trits[2].2];
    for at in pieces {
        let zero = |x: &mut [u8]| {
            x[..6].fill(0);
            x[6] &= !1;
        };
        let (ends, last) = lie(small()[0], (rule::OPEN_ROWS, CAPS), at, &zero);
        assert!(matches!(ends, Err(Abort::Test)) && last == 3);
    }
}

#[test]
fn the_host_refuses_a_short_salt_at_each_place() {
    let (p, keys) = (small()[0], dealt(&small()[0]));
    let ask = |salts: &[Vec<u8>]| Host::new(&p, &keys[0].terms, &keys[0].name).unwrap().round(salts);
    assert!(ask(&vec![vec![1; 64]; 3]).is_ok());
    for at in 0..3 {
        let mut salts = vec![vec![1; 64]; 3];
        salts[at].pop();
        assert_eq!(ask(&salts), Err(Abort::Malformed));
    }
}

/// A run in which holder 0 sends a term that moves Gamma_5 by one, and checks with its true point.
fn cheat(p: Profile, without: u64) -> Vec<Result<Share, Abort>> {
    let (keys, mut sent) = (dealt(&p), Vec::new());
    let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
    let start = |j: usize| {
        let (mut party, salt) =
            Keygen::new(&p, &keys[j], &kems(&p), &fixed("keygen/cheat", j as u64)).unwrap();
        party.leave_out(without, CAPS);
        sent.push(salt);
        party
    };
    let mut parties: Vec<Keygen> = (0..p.n).map(start).collect();
    let by = large::inverse(large::lagrange(p.arc(3, 3), 0));
    let mut shift = |l: &Layout, run: &mut Run| {
        if let (2 | 3, Data::Wide(x)) = (run.done(), run.points_mut(l.gamma.0[2])) {
            x[5] = large::sub(by, x[5]);
        }
    };
    for round in 0.. {
        let replies = host.round(&sent).unwrap();
        if parties[0].waits_for_verdict() {
            let end = |(j, s): (usize, Keygen)| s.finish(&keys[j], &replies[j], &[0; 32]);
            return parties.into_iter().enumerate().map(end).collect();
        }
        for j in 0..p.n {
            let cheats = j == 0 && round > 0;
            let party = &mut parties[j];
            let out = if cheats {
                party.step_with(&keys[j], &replies[j], &mut shift)
            } else {
                party.step(&keys[j], &replies[j])
            };
            sent[j] = out.unwrap();
        }
    }
    unreachable!()
}

#[test]
fn a_false_term_of_gamma_is_refused() {
    for p in small() {
        assert!(cheat(p, 0).iter().all(|e| e.is_err()));
        let shares: Vec<_> = cheat(p, rule::KEPT_ROWS).into_iter().flatten().collect();
        assert!(shares.len() == p.n && !agree(shares[0].group(), &open(&shares, 3)));
    }
}

#[test]
fn other_profiles_and_requests_are_refused() {
    let ([p, other], two) = (small(), Profile::row(Form::Two, 3, 3, 1).unwrap());
    let (keys, kems) = (dealt(&p), kems(&p));
    assert!(Keygen::new(&other, &keys[0], &kems, &[0; 64]).is_err());
    assert!(Keygen::new(&Profile { level: 0, ..p }, &keys[0], &kems, &[0; 64]).is_err());
    let run = |profiles: &[Profile], lie: common::Lie| {
        common::generate_with(
            &mut Meter::new(3),
            profiles,
            (&keys, &kems),
            (Seeds::Fixed("other"), 0),
            (0, CAPS),
            lie,
        )
    };
    assert!(matches!(run(&[p, p, two], &mut |_, _, _| {}), Err(Abort::Order)));
    let mut stale = |_: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
        let last = replies[2].len() - 1;
        replies[2][last] ^= (round == 0) as u8;
    };
    assert!(run(&[p; 3], &mut stale).is_err());
    let (mut party, _) = Keygen::new(&p, &keys[0], &kems, &[0; 64]).unwrap();
    assert!(party.step(&keys[0], &[]).is_err() && party.step(&keys[0], &[0; 32]).is_err());
    assert!(party.finish(&keys[0], &[], &[0; 32]).is_err());
}

#[test]
fn dealt_keys_are_refused_and_reports_name_the_origin() {
    let p = small()[0];
    let from_dealer = keys::deal(&terms(&p, Long::Aes), &[5; 64], &fixed("keygen/set-up", 0)).unwrap();
    assert_eq!(Keygen::new(&p, &from_dealer[0], &kems(&p), &[0; 64]).err(), Some(Abort::Order));
    let on = common::set_up(&mut Meter::new(3), &terms(&p, Long::Aes), Seeds::Fixed("report")).unwrap();
    let (shares, keys) =
        (common::generate(&mut Meter::new(3), &p, &on, Seeds::Fixed("report")).unwrap(), on.0);
    let (g, all): (_, Vec<_>) =
        (shares[0].group(), shares.iter().zip(&keys).map(|(s, k)| s.report(k)).collect());
    let (kid, tr, profile, holders, setup) = (g.kid, *g.tr(), p.encode().to_vec(), g.holders, keys[0].name);
    let want = Report { kid, tr, profile, holders, setup, keys: Origin::Run, shares: Origin::Run };
    assert!(all.iter().all(|r| r.as_ref() == Some(&want)));
    assert!(shares[0].report(&keys[1]).is_none() && shares[0].report(&from_dealer[0]).is_none());
    // The same keys under another origin do not fit.
    let (stand_in, shares) = (dealt(&p), lab::deal(&p, &from_dealer, &[1; 64]).0);
    assert!(shares[0].report(&stand_in[0]).is_none());
    assert_eq!(shares[0].report(&from_dealer[0]).unwrap().keys, Origin::Dealt([5; 64]));
}

/// The digest in the terms must be the plain one of the caller's list, with one key for each holder.
#[test]
fn a_set_up_on_another_list_or_a_firm_one_is_refused() {
    let p = small()[1];
    let (own, claims) = (kems(&p), [3; 64]);
    let start = |digest: [u8; 64], list: &[Vec<u8>]| {
        let terms = Terms { holders: digest, ..terms(&p, Long::Aes) };
        let keys = common::as_run(keys::deal(&terms, &[5; 64], &[1; 64]).unwrap(), None);
        Keygen::new(&p, &keys[0], list, &[0; 64]).err()
    };
    let (plain, mut swapped, mut torn) = (holders(&own).unwrap(), own.clone(), own.clone());
    let firm = hash::digest("seed-engine/firm-holders", &[&plain, &claims]);
    swapped.swap(1, 2);
    torn[3].pop();
    let (fewer, more) = (&own[..3], [&own[..], &own[..1]].concat());
    assert_eq!([start(plain, &own), start(holders(&swapped).unwrap(), &swapped)], [None; 2]);
    let refused = [
        start(firm, &own),
        start(plain, &swapped),
        start(plain, &torn),
        start(plain, fewer),
        start(holders(fewer).unwrap(), fewer),
        start(holders(&more).unwrap(), &more),
    ];
    assert_eq!(refused, [Some(Abort::Order); 6]);
}

/// Holder 0 is handed keys with one changed byte of a seed, under the same name, at one call.
#[test]
fn other_keys_are_refused_at_each_call() {
    let (p, seeds) = (small()[0], Seeds::Fixed("lies"));
    let keys = dealt(&p);
    let mut bytes = keys[0].encode().to_vec();
    let last_seed = bytes.len() - 194;
    bytes[last_seed] ^= 1;
    let other = Keys::forged(&bytes);
    let run = |at: usize| {
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        let start = |j: usize| Keygen::new(&p, &keys[j], &kems(&p), &seeds.get("keygen", j, 0)).unwrap();
        let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..3).map(start).unzip();
        for call in 0.. {
            let (replies, own) = (host.round(&sent).unwrap(), if call == at { &other } else { &keys[0] });
            if parties[0].waits_for_verdict() {
                return (call, parties.remove(0).finish(own, &replies[0], &[0; 32]).err());
            }
            for j in 0..3 {
                match parties[j].step(if j == 0 { own } else { &keys[j] }, &replies[j]) {
                    Ok(out) => sent[j] = out,
                    Err(why) => {
                        assert!(parties[j].step(&keys[j], &replies[j]).is_err());
                        return (call, Some(why));
                    }
                }
            }
        }
        unreachable!()
    };
    let (last, end) = run(usize::MAX);
    assert!(end.is_none() && [0, 1, 7, last].iter().all(|&at| run(at) == (at, Some(Abort::Order))));
}

/// The robust form and crates that draw their own pieces refuse them.
#[cfg(all(feature = "whitened", feature = "inner"))]
#[test]
fn whitened_streams_serve_this_crate_alone() {
    let p = Profile::row(Form::Three, 3, 4, 1).unwrap();
    let starts = |long| {
        let keys = common::as_run(keys::deal(&terms(&p, long), &[5; 64], &[1; 64]).unwrap(), None);
        let (new, firm) = (Keygen::new(&p, &keys[0], &kems(&p), &[0; 64]), Keygen::firm(&keys[0], &[0; 64]));
        [new.is_ok(), firm.is_ok(), Keygen::named(&p, &keys[0], &[1; 64], &[0; 64]).is_ok()]
    };
    assert_eq!([starts(Long::Aes), starts(Long::Whitened)], [[true; 3], [true, false, false]]);
}
