//! Import and key generation.
#[path = "common/keys.rs"]
mod common;
#[path = "common/deal.rs"]
mod deal;
#[path = "common/record.rs"]
mod record;

use harness::meter::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::Set::MlDsa65;
use mldsa::ring;
use nunatak_cores::key::{Group, Share};
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, import};
use record::{DEALER, Record};
use seed_engine::fq::{self, F};
use seed_engine::k::K;
use seed_engine::keys::{self, Keys, Long, Origin, Terms};
use seed_engine::program::Place;
use seed_engine::setup::{self, Setup};
use seed_engine::small::Small;
use seed_engine::{rule, wire};

/// The values at 0 from the points of a panel: the key's parts, K_v, sigma_v and K'_v.
fn open(shares: &[Share], panel: u32) -> (Vec<u32>, Vec<F>, Vec<F>, Vec<K>) {
    let (n, e) = (shares.len(), Small::of(shares.len()));
    let (mut s, mut tags, mut sigmas) = (vec![0; 2816], vec![F::ZERO; 256 * n], vec![F::ZERO; 256 * n]);
    let mut bit_tags = vec![K::ZERO; 24 * n];
    for j in (0..n).filter(|j| panel >> j & 1 == 1) {
        let (l, (s1, s2, f, k)) = (fq::lagrange(panel, j), shares[j].opened());
        let points = s1.iter().chain(s2).flatten();
        s.iter_mut().zip(points).for_each(|(x, p)| *x = ring::add(*x, ring::mul(l, *p)));
        tags.iter_mut().zip(f[0]).for_each(|(x, p)| *x = x.plus(&p.scale(l)));
        sigmas.iter_mut().zip(f[1]).for_each(|(x, p)| *x = x.plus(&p.scale(l)));
        let l = K::embed(e, e.lagrange(panel, j));
        bit_tags.iter_mut().zip(k[0]).for_each(|(x, p)| *x = x.plus(&p.times(&l)));
    }
    (s, tags, sigmas, bit_tags)
}

/// Tests that all points fit degree f, that tags are true and that t is A s_1 + s_2. It gives the key's coefficients.
fn check(shares: &[Share]) -> Vec<i32> {
    let (g, n) = (&shares[0].group(), shares.len());
    let (f, all) = (g.profile.f, (1u32 << n) - 1);
    let first = open(shares, (1 << (f + 1)) - 1);
    for from in 1..n {
        let low = ((1u32 << (f + 1)) - 1) << from;
        assert!(open(shares, (low | low >> n) & all) == first, "points off their polynomial");
    }
    assert!(open(shares, (1 << f) - 1).0 != first.0);
    let (s, tags, sigmas, bit_tags) = first;
    let mut polys: Vec<[u32; 256]> = s.chunks(256).map(|c| c.try_into().unwrap()).collect();
    for (v, share) in shares.iter().enumerate() {
        assert!(share.group().encode() == g.encode() && share.me() == v);
        assert!(share.opened().2[2] == &tags[256 * v..256 * (v + 1)]);
        assert!(share.opened().3[1] == &bit_tags[24 * v..24 * (v + 1)]);
        for slot in 0..256 {
            let x =
                F(core::array::from_fn(|i| ring::mul(polys[i][slot], if i < 5 { 8 } else { mldsa::Q - 16 })));
            assert_eq!(sigmas[256 * v + slot], tags[256 * v + slot].times(&x));
        }
    }
    ring::vector_intt(&mut polys, 11);
    let mut t = [[0; 256]; 6];
    g.matrix().times(&polys[..5], &mut t);
    (0..6).for_each(|i| ring::add_assign(&mut t[i], &polys[5 + i]));
    assert_eq!(&t, g.t());
    polys.iter().flatten().map(|&x| ring::centre(x)).collect()
}

#[test]
fn a_dealt_key_is_the_stock_key_of_its_seed() {
    for (f, n) in [(1, 3), (2, 5), (2, 6), (8, 17)] {
        let p = Profile::row(Form::Exact, f, n, 3).unwrap();
        let seed = fixed("keys/seed", n as u64);
        let shares =
            deal::deal(&p, (&dealt(&p, Long::Aes), &Record::dealt(n)), &seed, &fixed("keys/fresh", 0))
                .unwrap();
        assert!(check(&shares).iter().all(|x| x.abs() <= 4));
        let stock = harness::stock::Signer::from_seed(harness::stock::Set::MlDsa65, &seed);
        assert_eq!(shares[0].group().pk(), stock.public_key());
    }
}

fn dealt(p: &Profile, long: Long) -> Vec<Keys> {
    Record::dealt(p.n).deal(&Terms { n: p.n, f: p.f, long, ..TERMS }, &fixed("keys/set-up", 0))
}

#[test]
fn a_generated_key_is_short_uniform_and_signs() {
    for (f, n, long) in [(1, 3, Long::Aes), (2, 5, Long::Keccak), (2, 7, Long::Aes), (4, 9, Long::Aes)] {
        let (p, mut m) = (Profile::row(Form::Coarse, f, n, 3).unwrap(), Meter::new(n));
        let (keys, record) = common::set_up(&mut m, &dealt(&p, long)[0].terms, Seeds::Fixed("keys")).unwrap();
        let shares = common::generate(&mut m, &p, (&keys, &record), Seeds::Fixed("keys"), 0).unwrap();
        let s = check(&shares);
        let counts: Vec<f64> = (-4..5).map(|x| s.iter().filter(|&&y| y == x).count() as f64).collect();
        let mean = 2816.0 / 9.0;
        assert_eq!(counts.iter().sum::<f64>(), 2816.0);
        assert!(counts.iter().map(|c| (c - mean).powi(2) / mean).sum::<f64>() < 35.0, "{counts:?}");
        signs(shares[0].group(), &s);
    }
}

/// Signs with the key in the clear, under the stock verifiers.
fn signs(g: &Group, s: &[i32]) {
    let poly = |i: usize| core::array::from_fn(|j| ring::from_signed(s[256 * i + j]));
    let mut parts = mldsa::encode::SecretParts {
        rho: g.pk()[..32].try_into().unwrap(),
        key: [1; 32],
        tr: *g.tr(),
        s1: [[0; 256]; 7],
        s2: [[0; 256]; 8],
        t0: [[0; 256]; 8],
    };
    (0..5).for_each(|i| parts.s1[i] = poly(i));
    (0..6).for_each(|i| parts.s2[i] = poly(5 + i));
    (0..6).for_each(|i| parts.t0[i] = ring::lifted(&mldsa::round::power2rounds(&g.t()[i]).1));
    let (mut sk, mut sig) = (vec![0; MlDsa65.sk_len()], vec![0; MlDsa65.sig_len()]);
    mldsa::encode::sk_encode(MlDsa65, &parts, &mut sk);
    assert!(mldsa::sign(MlDsa65, &sk, b"", b"m", &[0; 32], &mut sig));
    harness::stock::assert_verifies(g.pk(), b"", b"m", &sig);
}

/// The terms of row, but for the holders.
const TERMS: Terms = Terms { n: 3, f: 1, holders: [0; 64], long: Long::Aes, slots: 1 };

fn row() -> Profile {
    Profile::row(Form::Exact, 1, 3, 3).unwrap()
}

type Ends = Result<Vec<Result<Share, Abort>>, Abort>;

/// A run among three in which the replies at one place change for the listed holders.
fn lie(without: u64, place: fn(&Host) -> Place, to: &[usize], change: &dyn Fn(&mut [u8])) -> Ends {
    let (p, keys) = (row(), dealt(&row(), Long::Aes));
    let mut lie = |host: &Host, round: usize, replies: &mut Vec<Vec<u8>>| {
        let (plan, at) = (host.layout().0, place(host));
        for &v in to.iter().filter(|_| round == plan.round(at) + 1) {
            change(&mut replies[v][plan.reply_at(at, v)]);
        }
    };
    common::generate_with(
        &mut Meter::new(3),
        &[p; 3],
        (&keys, &Record::dealt(3)),
        Seeds::Fixed("lies"),
        0,
        without,
        &mut lie,
    )
}

fn refused(ends: &Ends) -> bool {
    ends.as_ref().map_or(true, |all| all.iter().all(|e| e.is_err()))
}

fn passed(ends: Ends) -> Vec<Share> {
    ends.unwrap().into_iter().collect::<Result<_, _>>().unwrap()
}

/// Changes the first residue of a packed vector.
fn first(b: &mut [u8], change: impl Fn(u32) -> u32) {
    let count = 8 * b.len() / 23;
    let (mut values, mut out) = (wire::take_residues(b, count).unwrap(), Vec::new());
    values[0] = change(values[0]);
    wire::put_values(&mut out, &values, 23);
    b.copy_from_slice(&out);
}

fn coefficients(shares: &[Share]) -> Vec<i32> {
    let mut polys: Vec<[u32; 256]> = open(shares, 3).0.chunks(256).map(|c| c.try_into().unwrap()).collect();
    ring::vector_intt(&mut polys, 11);
    polys.iter().flatten().map(|&x| ring::centre(x)).collect()
}

const SQUARES: fn(&Host) -> Place = |h| h.layout().0.place_of(h.layout().1.trits.1);
const CUBES: fn(&Host) -> Place = |h| h.layout().0.place_of_public(h.layout().1.trits.2);
const SIGMA: fn(&Host) -> Place = |h| h.layout().0.place_of(h.layout().1.sigmas[1]);
const RHO: fn(&Host) -> Place = |h| h.layout().0.place_of_public(h.layout().1.rho);
const T: fn(&Host) -> Place = |h| h.layout().0.place_of_public(h.layout().1.t.1);

#[test]
fn a_run_with_no_lie_passes() {
    check(&passed(lie(0, T, &[0, 1, 2], &|_| {})));
}

#[test]
fn a_false_square_is_refused_and_gives_a_long_key_without_its_row() {
    let shifted = |without, d| lie(without, SQUARES, &[0, 1, 2], &move |b| first(b, |x| ring::add(x, d)));
    let d = (1..40).find(|&d| !refused(&shifted(rule::KEPT_ROWS, d))).unwrap();
    assert!(coefficients(&passed(shifted(rule::KEPT_ROWS, d)))[0].abs() > 4);
    assert!(refused(&shifted(0, d)));
}

#[test]
fn a_false_cube_is_refused_and_gives_a_long_key_without_its_row() {
    let scaled = |without| lie(without, CUBES, &[0, 1, 2], &|b| first(b, |x| ring::mul(x, 8)));
    assert!(coefficients(&passed(scaled(rule::OPEN_ROWS)))[0].abs() > 4);
    assert!(refused(&scaled(0)));
}

#[test]
fn a_reply_that_is_no_cube_fails_the_public_test_and_zeros_use_up_the_spares() {
    let ends = lie(rule::OPEN_ROWS, CUBES, &[0, 1, 2], &|b| first(b, |x| ring::mul(x, 10)));
    assert_eq!(ends.err(), Some(Abort::Test));
    let zeros = |count: usize| lie(rule::OPEN_ROWS, CUBES, &[0, 1, 2], &move |b| b[..23 * count / 8].fill(0));
    assert_eq!(zeros(16).err(), Some(Abort::Test));
    check(&passed(zeros(8)));
    assert!(refused(&lie(0, CUBES, &[0, 1, 2], &|b| b[..23].fill(0))));
}

#[test]
fn a_false_sigma_is_refused_and_stands_without_its_row() {
    let shifted = |without| lie(without, SIGMA, &[0, 1, 2], &|b| first(&mut b[..32], |x| ring::add(x, 1)));
    let (honest, bent) = (passed(lie(0, SIGMA, &[], &|_| {})), passed(shifted(rule::KEPT_ROWS)));
    assert!(open(&honest, 3).0 == open(&bent, 3).0 && open(&honest, 3).2 != open(&bent, 3).2);
    assert!(refused(&shifted(0)));
}

#[test]
fn the_coordinator_cannot_name_rho_or_t() {
    let named = |without| lie(without, RHO, &[0, 1, 2], &|b| b.fill(9));
    assert_eq!(passed(named(rule::OPEN_ROWS))[0].group().pk()[..32], [9; 32]);
    assert!(refused(&named(0)));
    let named = |without| lie(without, T, &[0, 1, 2], &|b| b.fill(0));
    assert_eq!(passed(named(rule::OPEN_ROWS))[0].group().t(), &[[0; 256]; 6]);
    assert!(refused(&named(0)));
}

#[test]
fn split_replies_are_refused_by_all() {
    // With no row for t, only the view can refuse a false t.
    let zero = |to: &[usize]| lie(rule::OPEN_ROWS, T, to, &|b| b.fill(0));
    assert!(!refused(&zero(&[0, 1, 2])) && refused(&zero(&[2])) && refused(&zero(&[0, 1])));
    for place in [SQUARES, CUBES, SIGMA, RHO] {
        assert!(refused(&lie(0, place, &[2], &|b| b[0] ^= 1)));
    }
}

#[test]
fn another_profile_set_up_or_salt_is_refused() {
    let (p, keys, seeds) = (row(), dealt(&row(), Long::Aes), Seeds::Fixed("names"));
    let record = Record::dealt(3);
    let run = |profiles: &[Profile], keys: &[Keys], run, lie: common::Lie| {
        common::generate_with(&mut Meter::new(3), profiles, (keys, &record), seeds, run, 0, lie)
    };
    let mut request = Vec::new();
    let first = passed(run(&[p; 3], &keys, 0, &mut |_, round, r| {
        request.extend(r.clone().into_iter().filter(|_| round == 0))
    }));
    let second = passed(run(&[p; 3], &keys, 1, &mut |_, _, _| {}));
    assert!(first[0].group().pk() != second[0].group().pk() && first[0].group().kid != second[0].group().kid);
    let replay = run(&[p; 3], &keys, 1, &mut |_, round, r| {
        if round == 0 {
            r.clone_from(&request)
        }
    });
    assert_eq!(replay.err(), Some(Abort::Order));
    let other = Profile::row(Form::Exact, 1, 3, 6).unwrap();
    assert_eq!(run(&[p, p, other], &keys, 0, &mut |_, _, _| {}).err(), Some(Abort::Order));
    let mut mixed = dealt(&p, Long::Aes);
    mixed[2] = record.deal(&TERMS, &fixed("keys/set-up", 1)).remove(2);
    assert_eq!(run(&[p; 3], &mixed, 0, &mut |_, _, _| {}).err(), Some(Abort::Order));
    let body = run(&[p; 3], &keys, 0, &mut |_, round, r| {
        if round == 0 {
            r[1][136] = 1;
            r[1].insert(140, 0);
        }
    });
    assert_eq!(body.err(), Some(Abort::Order));
    let larger = Profile::row(Form::Exact, 1, 4, 3).unwrap();
    let bent = Profile { middle: 13, ..p };
    assert!(Keygen::new(&p, record.with(&keys[0]), &[0; 96]).is_ok());
    assert!(
        Keygen::new(&larger, record.with(&keys[0]), &[0; 96]).is_err()
            && Keygen::new(&bent, record.with(&keys[0]), &[0; 96]).is_err()
    );
}

#[test]
fn a_holder_passes_alone_on_its_own_verdict_and_never_early() {
    let (p, keys, record) = (row(), dealt(&row(), Long::Aes), Record::dealt(3));
    let mut last = |host: &Host, _, replies: &mut Vec<Vec<u8>>| {
        if host.group().is_some() {
            replies[1][0] ^= 1;
        }
    };
    let ends = common::generate_with(
        &mut Meter::new(3),
        &[p; 3],
        (&keys, &Record::dealt(3)),
        Seeds::Fixed("last"),
        0,
        0,
        &mut last,
    );
    let ends: Vec<_> = ends.unwrap().iter().map(|e| e.as_ref().err().copied()).collect();
    assert_eq!(ends, [None, Some(Abort::Test), None]);
    assert_eq!(
        Keygen::new(&p, record.with(&keys[0]), &[0; 96]).unwrap().0.finish(&[0; 64]).err(),
        Some(Abort::Order)
    );
    let mut stopped = Keygen::new(&p, record.with(&keys[0]), &[0; 96]).unwrap().0;
    assert_eq!(stopped.step(&keys[0], &[]).err(), Some(Abort::Malformed));
    assert_eq!(stopped.step(&keys[0], &[]).err(), Some(Abort::Order));
}

#[test]
fn the_coordinator_sees_the_group_of_the_holders() {
    let (p, keys, mut seen) = (row(), dealt(&row(), Long::Aes), None);
    let mut look = |host: &Host, _, _: &mut Vec<Vec<u8>>| seen = host.group();
    let ends = common::generate_with(
        &mut Meter::new(3),
        &[p; 3],
        (&keys, &Record::dealt(3)),
        Seeds::Fixed("seen"),
        0,
        0,
        &mut look,
    );
    assert_eq!(passed(ends)[0].group().encode(), seen.unwrap().encode());
}

fn stock() -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut sk) = (vec![0; MlDsa65.pk_len()], vec![0; MlDsa65.sk_len()]);
    assert!(mldsa::keygen(MlDsa65, &fixed("keys/stock", 0), &mut pk, &mut sk));
    (pk, sk)
}

#[test]
fn a_split_refuses_a_key_that_does_not_fit() {
    let ((_, sk), p, three, more) = (stock(), row(), Record::dealt(3), Record::dealt(4));
    let (terms, names) = (three.named(&TERMS), (&three.kems[..], &[9; 64], &[5; 64]));
    let split = |sk: &[u8]| import::split(&p, &terms, names, &import::keep(sk), &[1; 64]).err();
    assert_eq!(split(&sk), None);
    assert_eq!(split(&sk[1..]), Some(Abort::Malformed));
    for (at, byte) in
        [(0, sk[0] ^ 1), (64, sk[64] ^ 1), (128, 0xff), (800, 0xff), (130, sk[130] ^ 1), (4000, sk[4000] ^ 1)]
    {
        let mut bent = sk.clone();
        bent[at] = byte;
        assert_eq!(split(&bent), Some(Abort::Malformed), "{at}");
    }
    // The owner deals only under a row, on the sizes and holders that were reported.
    let kept = import::keep(&sk);
    let on = |p: &Profile, t: Terms, kems: &[Vec<u8>]| {
        import::split(p, &t, (kems, &[9; 64], &[5; 64]), &kept, &[1; 64]).err()
    };
    let (four, wide) = (Profile::row(Form::Exact, 1, 4, 3).unwrap(), more.named(&Terms { n: 4, ..TERMS }));
    let ends = [on(&four, wide, &more.kems), on(&four, Terms { f: 2, ..wide }, &more.kems)];
    assert_eq!(ends, [None, Some(Abort::Order)]);
    assert_eq!(on(&p, wide, &more.kems), Some(Abort::Order));
    let others = [Terms { slots: 2, ..terms }, Terms { holders: [8; 64], ..terms }];
    assert_eq!(others.map(|t| on(&p, t, &three.kems)), [Some(Abort::Order); 2]);
    assert_eq!(on(&Profile { f: 2, ..p }, Terms { f: 2, ..terms }, &three.kems), Some(Abort::Order));
    // The record names other keys, a short key, or as many keys as the digest covers and not as the terms count.
    let mut short = three.kems.clone();
    short[1].pop();
    let ends =
        [on(&p, terms, &more.kems[1..]), on(&p, terms, &short), on(&p, more.named(&TERMS), &more.kems)];
    assert_eq!(ends, [Some(Abort::Order); 3]);
}

/// t_0 and tr fit the changed key, so only the test on the range can refuse it.
#[test]
fn a_split_refuses_a_coefficient_outside_the_range() {
    for (part, value) in [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6)] {
        let (mut pk, mut sk) = stock();
        let mut s = mldsa::encode::sk_decode(MlDsa65, &sk);
        (if part == 0 { &mut s.s1[4] } else { &mut s.s2[5] })[255] = mldsa::Q - value;
        mldsa::sample::expand_a(MlDsa65, &s.rho).times(&s.s1, &mut s.t0);
        (0..6).for_each(|i| ring::add_assign(&mut s.t0[i], &s.s2[i]));
        mldsa::sign::split_public(MlDsa65, &s.rho, &mut s.t0, &mut pk);
        s.tr = mldsa::hash::tr(&pk);
        mldsa::encode::sk_encode(MlDsa65, &s, &mut sk);
        let (record, kept) = (Record::dealt(3), import::keep(&sk));
        let names = (&record.kems[..], &[9; 64], &[5; 64]);
        let end = import::split(&row(), &record.named(&TERMS), names, &kept, &[1; 64]).err();
        assert_eq!(end, (value > 4).then_some(Abort::Malformed));
    }
}

#[test]
fn a_holder_takes_only_what_its_caller_names() {
    let ((pk, sk), p) = (stock(), row());
    let (keys, record, kept) = (dealt(&p, Long::Aes), Record::dealt(3), import::keep(&sk));
    let names = (&record.kems[..], &[9; 64], &keys[0].name);
    let split = |fresh| import::split(&p, &keys[0].terms, names, &kept, &[fresh; 64]).unwrap();
    let dealt = split(1);
    // Keys under the same name, among the holders of the split (7) or among others, who stand in the record too.
    let take = |p: &Profile, holders: usize, me: usize, pk: &[u8], b: &[u8]| {
        let (mut own, mut record) = (Keys::decode(&keys[me].encode()).unwrap(), Record::dealt(3));
        record.kems.rotate_left(holders - 7);
        own.terms = record.named(&own.terms);
        import::take(p, (&[9; 64], &[]), record.with(&own), pk, b, &[2; 32])
    };
    let shares: Vec<Share> = (0..3).map(|j| take(&p, 7, j, &pk, &dealt[j]).unwrap()).collect();
    signs(shares[0].group(), &check(&shares));
    let other = Profile::row(Form::Coarse, 1, 3, 3).unwrap();
    let mut key = pk.clone();
    key[40] ^= 1;
    for end in [
        take(&other, 7, 0, &pk, &dealt[0]),
        take(&p, 8, 0, &pk, &dealt[0]),
        take(&p, 7, 1, &pk, &dealt[0]),
        take(&p, 7, 0, &key, &dealt[0]),
    ] {
        assert_eq!(end.err(), Some(Abort::Order));
    }
    let bent = |at: usize, byte| {
        let mut b = dealt[0].to_vec();
        b[at] = byte;
        assert_eq!(take(&p, 7, 0, &pk, &b).err(), Some(Abort::Malformed));
        let body = b.len() - 64;
        b.truncate(body);
        seed_engine::hash::end("nunatak-cores/string", &mut b);
        take(&p, 7, 0, &pk, &b).err()
    };
    let (head, b) = (nunatak_cores::key::GROUP_BYTES, &dealt[0]);
    assert_eq!(bent(head + 65, b[head + 65] ^ 1), None);
    assert_eq!(
        [bent(70, b[70] ^ 1), bent(164, b[164] ^ 1), bent(head + 9, b[head + 9] ^ 1)],
        [Some(Abort::Order); 3]
    );
    assert_eq!(take(&p, 7, 0, &pk, &b[..b.len() - 1]).err(), Some(Abort::Malformed));
    assert_eq!(take(&p, 7, 0, &pk, &b[..100]).err(), Some(Abort::Malformed));
    // The string comes on the link of another party.
    let other = import::take(&p, (&[8; 64], &[]), record.with(&keys[0]), &pk, &dealt[0], &[2; 32]);
    assert_eq!(other.err(), Some(Abort::Order));
    // The caller trusts a run, or another dealer.
    for from in [None, Some(&[6; 32][..]), Some(&DEALER[1..])] {
        let named = (&keys[0], from, &record.kems[..]);
        let end = import::take(&p, (&[9; 64], &[]), named, &pk, &dealt[0], &[2; 32]);
        assert!(end.err() == Some(Abort::Order) && Keygen::new(&p, named, &[0; 96]).is_err());
    }
    assert!(take(&p, 7, 0, &pk, &split(3)[0]).unwrap().group().kid != shares[0].group().kid);
    assert!(split(1) == dealt);
    let again = |kid| {
        import::take(&p, (&[9; 64], &[kid, [1; 64]]), record.with(&keys[0]), &pk, &dealt[0], &[2; 32]).err()
    };
    assert_eq!([again([2; 64]), again(shares[0].group().kid)], [None, Some(Abort::Used)]);
}

/// A run with strangers under the copied digest of the holders does not start, and a second run of the holders does
/// not fit.
#[test]
fn a_share_takes_the_named_set_up_alone() {
    let ((pk, sk), p) = (stock(), row());
    let secret = [[1; 64], [2; 64], [3; 64]];
    let kems = secret.each_ref().map(setup::kem_key);
    let terms = Terms { n: 3, f: 1, holders: setup::holders(&kems).unwrap(), long: Long::Aes, slots: 1 };
    let strangers = [[1; 64], [4; 64], [5; 64]].each_ref().map(setup::kem_key);
    assert_eq!(Setup::new(&terms, 0, &strangers, &secret[0], &[1; 64]).err(), Some(Abort::Order));
    let run = |others: u8| {
        let start = |j: usize| Setup::new(&terms, j, &kems, &secret[j], &[others + j as u8; 64]).unwrap();
        let mut moves: Vec<_> = (0..3).map(start).collect();
        for round in 1..setup::ROUNDS {
            let (states, sent): (Vec<_>, Vec<_>) = moves.into_iter().unzip();
            let replies = setup::relay(&terms, round, &sent).unwrap();
            moves = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).collect();
        }
        let (mut states, sent): (Vec<_>, Vec<_>) = moves.into_iter().unzip();
        states.remove(0).finish(&setup::relay(&terms, setup::ROUNDS, &sent).unwrap()[0]).unwrap()
    };
    let (own, strange) = (run(10), run(20));
    let dealt =
        import::split(&p, &terms, (&kems, &[9; 64], &own.name), &import::keep(&sk), &[1; 64]).unwrap();
    let take = |keys| import::take(&p, (&[9; 64], &[]), (keys, None, &kems), &pk, &dealt[0], &[2; 32]);
    assert_eq!(take(&strange).err(), Some(Abort::Order));
    let share = take(&own).unwrap();
    assert!(share.fits(&own) && !share.fits(&strange) && share.report(&own).unwrap().keys == Origin::Run);
}

/// The keys of holder 0 after a run on these seeds of ML-KEM keys, firm if there is a digest of keys for claims.
fn ran(secret: &[[u8; 64]; 3], claims: Option<[u8; 64]>) -> Keys {
    let kems = secret.each_ref().map(setup::kem_key);
    let plain = setup::holders(&kems).unwrap();
    let holders = claims.map_or(plain, |c| seed_engine::firm::claims::holders(&plain, &c));
    let terms = Terms { holders, ..TERMS };
    let start = |j: usize| match &claims {
        Some(c) => Setup::firm(&terms, j, (&kems, c), &secret[j], &[j as u8 + 1; 64]).unwrap(),
        None => Setup::new(&terms, j, &kems, &secret[j], &[j as u8 + 1; 64]).unwrap(),
    };
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..3).map(start).unzip();
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(&terms, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
    }
    states.remove(0).finish(&setup::relay(&terms, setup::ROUNDS, &sent).unwrap()[0]).unwrap()
}

/// A firm run among the same holders and a run among strangers do not fit the caller's record, also if the owner's
/// string names their digest, and also under a listed name.
#[test]
fn keys_of_other_holders_are_refused() {
    let ((pk, sk), p, secret) = (stock(), row(), [[1; 64], [2; 64], [3; 64]]);
    let (record, strange, kept) = (Record::run(&secret), [[1; 64], [4; 64], [5; 64]], import::keep(&sk));
    let all = [ran(&secret, None), ran(&secret, Some([6; 64])), ran(&strange, None)];
    let ends = all.each_ref().map(|keys| Keygen::new(&p, record.with(keys), &[0; 96]).err());
    assert_eq!(ends, [None, Some(Abort::Order), Some(Abort::Order)]);
    let names = (&record.kems[..], &[9; 64], &all[1].name);
    assert_eq!(import::split(&p, &all[1].terms, names, &kept, &[1; 64]).err(), Some(Abort::Order));
    for (keys, own, fits) in [(&all[0], &record, true), (&all[2], &Record::run(&strange), false)] {
        let dealt =
            import::split(&p, &keys.terms, (&own.kems, &[9; 64], &keys.name), &kept, &[1; 64]).unwrap();
        let take =
            |list: &[[u8; 64]], named| import::take(&p, (&[9; 64], list), named, &pk, &dealt[0], &[2; 32]);
        let kid = take(&[], own.with(keys)).unwrap().group().kid;
        let ends = [take(&[], record.with(keys)).err(), take(&[kid], record.with(keys)).err()];
        assert_eq!(ends, if fits { [None, Some(Abort::Used)] } else { [Some(Abort::Order); 2] });
        assert_eq!(take(&[kid], (keys, Some(DEALER), &own.kems)).err(), Some(Abort::Order));
    }
}

#[test]
fn a_share_comes_back_from_its_bytes_and_fits_its_set_up() {
    let (p, keys, record) = (row(), dealt(&row(), Long::Aes), Record::dealt(3));
    let shares = deal::deal(&p, (&keys, &record), &[1; 32], &[2; 64]).unwrap();
    let b = shares[1].encode();
    assert!(b.len() == shares[1].stored_bytes() && Share::decode(&b).unwrap().encode() == b);
    let head = nunatak_cores::key::GROUP_BYTES;
    let bent = |at: usize, bytes: &[u8]| {
        let mut c = b.to_vec();
        c[at..at + bytes.len()].copy_from_slice(bytes);
        Share::decode(&c).err()
    };
    assert_eq!([bent(head, &[3]), bent(164, &[1, 0xe0, 0x7f])], [Some(Abort::Malformed); 2]);
    assert_eq!([bent(b.len() - 129, &[0; 65]), bent(b.len() - 129, &[0])], [None, Some(Abort::Malformed)]);
    let rows = [bent(0, &[4]), bent(1, &[5]), bent(2, &[2]), bent(3, &[2]), bent(3, &[11])];
    assert_eq!(rows, [Some(Abort::Order); 5]);
    assert_eq!([bent(1, &[33]), bent(1, &[1]), bent(1, &[65])], [None, rows[0], rows[0]], "the version");
    assert_eq!(bent(b.len() - 129, &[2]), Some(Abort::Malformed));
    let packed = Profile::packed(Form::Exact, 2, 3).unwrap().encode();
    let read = |at: usize, x: u8| {
        let mut c = packed;
        c[at] = x;
        nunatak_cores::key::profile_of(&c).err()
    };
    assert_eq!([read(2, 7), read(2, 8), read(3, 11), read(3, 27)], [None, rows[0], rows[0], rows[0]]);
    assert_eq!(bent(2, &[4]), Some(Abort::Malformed));
    let vectors = head + 33;
    assert_eq!([bent(vectors, &[0, 0xe0, 0x7f]), bent(vectors + 8096, &[0, 0xe0, 0x7f])], [None; 2]);
    for at in [vectors, vectors + 3680, vectors + 8096, vectors + 17056, b.len() - 161] {
        assert_eq!(bent(at, &[1, 0xe0, 0x7f]), Some(Abort::Malformed));
    }
    assert_eq!(bent(b.len() - 130, &[0x20]), Some(Abort::Malformed));
    assert!(Share::decode(&b[..b.len() - 1]).is_err() && Share::decode(&b[..50]).is_err());
    assert!(shares[1].fits(&keys[1]) && !shares[1].fits(&keys[2]));
    let mut none = b.to_vec();
    none[b.len() - 129..].fill(0);
    assert!(Share::decode(&b).unwrap().fits(&keys[1]) && !Share::decode(&none).unwrap().fits(&keys[1]));
    // The report, and a torn group, vector or origin.
    let (report, g) = (shares[1].report(&keys[1]).unwrap(), shares[1].group());
    assert!(
        (report.kid, report.tr, report.holders, report.setup) == (g.kid, *g.tr(), g.holders, keys[1].name)
    );
    assert!(report.profile == g.profile.encode() && report.keys == Origin::of(DEALER));
    assert_eq!(report.shares, Origin::Dealt([9; 64]));
    let whole = shares[1].encode();
    for at in [140, head + 1, vectors, vectors + 8096, whole.len() - 65] {
        let mut torn = whole.to_vec();
        torn[at] ^= 1;
        assert!(!Share::decode(&torn).is_ok_and(|s| s.report(&keys[1]).is_some()));
    }
    let (t, wide) = (keys[0].terms, Profile::row(Form::Exact, 2, 5, 3).unwrap());
    // The owner deals on the degree of the profile, so that the holder refuses.
    let takes = |p: &Profile, t: Terms| {
        let record = Record::dealt(t.n);
        let keys = record.deal(&t, &[6; 64]);
        let terms = Terms { f: p.f, ..keys[0].terms };
        deal::deal_on(p, (&terms, &keys[0].name), (&keys, &record), &[1; 32], &[2; 64]).is_ok()
    };
    assert!(takes(&p, t) && !takes(&p, Terms { n: 4, ..t }));
    assert!(takes(&wide, Terms { n: 5, f: 2, ..t }) && !takes(&wide, Terms { n: 5, ..t }));
}

#[test]
fn keys_on_a_family_are_refused() {
    let pairs = seed_engine::family::Family::covering(5, 1, 2, &[3, 12, 17]).unwrap();
    let record = Record::dealt(5);
    let (terms, dealer) = (record.named(&Terms { n: 5, f: 2, ..TERMS }), record.digest());
    let both = [keys::deal(&terms, &dealer, &[1; 64]), keys::deal_on(&terms, &pairs, &dealer, &[1; 64])];
    for (on, keys) in both.into_iter().map(Option::unwrap).enumerate() {
        let want = (on == 1).then_some(Abort::Order);
        let ((pk, sk), p, own) =
            (stock(), Profile::row(Form::Exact, 2, 5, 3).unwrap(), record.with(&keys[0]));
        let names = (&record.kems[..], &[9; 64], &keys[0].name);
        let dealt = import::split(&p, &terms, names, &import::keep(&sk), &[1; 64]).unwrap();
        assert_eq!(import::take(&p, (&[9; 64], &[]), own, &pk, &dealt[0], &[2; 32]).err(), want);
        let kid = dealt[0][68..132].try_into().unwrap();
        let listed = import::take(&p, (&[9; 64], &[kid]), own, &pk, &dealt[0], &[2; 32]);
        assert_eq!(listed.err(), want.or(Some(Abort::Used)));
        assert_eq!(Keygen::new(&p, own, &[3; 96]).err(), want);
    }
}
