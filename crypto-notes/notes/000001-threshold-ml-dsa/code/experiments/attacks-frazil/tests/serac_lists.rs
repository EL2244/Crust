//! Serac beside second lists, second dealers and lasting links. Machines whose names start with h are honest.
//! variants/serac-copied-digest.toml plays the last test on a set-up that does not test the digest of its holders.
mod serac_rig;

use attacks_frazil::{each, forges, outcome};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use kem::Set::MlKem1024;
use mldsa::ring;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Report, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::{Set, gr};
use serac::coordinator::Want;
use serac::dealer::{self, Known};
use serac::key::{GROUP_BYTES, Group, Share};
use serac::order::{Order, Task};
use serac::profile::Profile;
use serac::view::Limits;
use serac::{Abort, Approval, Party, nonces};
use serac_rig::common::{World, clear, keys};
use serac_rig::{Cell, name, row};

fn kems(machines: &[&str]) -> Vec<Vec<u8>> {
    machines.iter().map(|x| setup::kem_key(&fixed(x, 0))).collect()
}

fn digest(machines: &[&str]) -> Digest {
    setup::holders(&kems(machines)).unwrap()
}

/// A set-up among these machines, under a digest of holders.
fn set_up(p: &Profile, machines: &[&str], holders: Digest) -> Result<Vec<Keys>, Abort> {
    let terms = Terms { n: p.cores.n, f: p.cores.f, holders, long: Long::Keccak, slots: p.cores.slots };
    let kems = kems(machines);
    let start = |(j, x): (usize, &&str)| Setup::new(&terms, j, &kems, &fixed(x, 0), &fixed(x, 1));
    let all: Vec<_> = machines.iter().enumerate().map(start).collect::<Result<_, _>>()?;
    let (mut all, mut sent): (Vec<_>, Vec<_>) = all.into_iter().unzip();
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(&terms, round, &sent)?;
        (all, sent) = all.into_iter().zip(&replies).map(|(x, r)| x.step(r).unwrap()).unzip();
    }
    all.into_iter().zip(&setup::relay(&terms, setup::ROUNDS, &sent)?).map(|(x, r)| x.finish(r)).collect()
}

fn generate(p: &Profile, stored: &[Keys], machines: &[&str]) -> Vec<Share> {
    let record = keys::Record::of(None, kems(machines));
    keys::generate(&mut Meter::new(p.cores.n), p, (stored, &record), Seeds::Fixed("key")).unwrap()
}

/// Whether the shares of this panel give a key that signs.
fn reads(shares: &[Share], panel: Set) -> bool {
    let g = shares[0].group();
    forges(g.pk(), g.t(), clear::open(shares, panel).polys()[..5].as_flattened())
}

fn again(share: &Share) -> Share {
    Share::decode(&share.encode()).unwrap()
}

#[test]
fn reports_of_kid_and_tr_alone_name_no_list() {
    let (first, second) = (["h0", "h1", "c2"], ["h0", "h1", "x2", "x3", "x4"]);
    let (p, wide) = (row((2, 3, 1), 2), row((3, 5, 2), 2));
    let stored = set_up(&wide, &second, digest(&second)).unwrap();
    let shares = generate(&wide, &stored, &second);
    // A reader with the record of the first list tests three reports.
    let read = |reports: [Report; 3]| {
        let one = reports.iter().all(|x| (x.kid, x.tr) == (reports[0].kid, reports[0].tr));
        (one, one && reports.iter().all(|x| x.profile == p.encode() && x.holders == digest(&first)))
    };
    let own = set_up(&p, &first, digest(&first)).unwrap();
    let fit = generate(&p, &own, &first);
    // The cheater of the first list copies the report of h0.
    let foreign = read([0, 1, 0].map(|j| shares[j].report(&stored[j]).unwrap()));
    let lines = [
        format!(
            "the key of the list of five passes on kid and tr: {}; with profile and holders: {}",
            foreign.0, foreign.1
        ),
        format!(
            "a key of the first list passes both: {:?}",
            read([0, 1, 2].map(|j| fit[j].report(&own[j]).unwrap()))
        ),
        format!(
            "three foreign lines read the key: {}; two: {}",
            reads(&shares, 0b11100),
            reads(&shares, 0b11000)
        ),
    ];
    outcome("serac-reports", &lines);
}

#[test]
fn a_second_dealer_gets_another_kid() {
    let play = |&cell: &Cell| {
        let (p, machines) = (row(cell, 2), &["h0", "c1", "h2", "h3"][..cell.1]);
        let stored = set_up(&p, machines, digest(machines)).unwrap();
        let names = (&stored[0].name, &[1; 64]);
        let deal = |i| dealer::deal(&p, &stored[0].terms, &kems(machines), names, &fixed("bytes", i)).ok();
        let strings = (0..).find_map(deal).unwrap();
        let take = |j: usize, dealer, b: &[u8], held: &[Digest]| {
            let known = Known { profile: p, kems: kems(machines), setup: None, dealer: [dealer; 64] };
            dealer::take(&known, held, &stored[j], b, &fixed("own", j as u64))
        };
        let shares: Vec<_> = (0..cell.1).map(|j| take(j, 1, &strings[j], &[]).unwrap()).collect();
        let g = shares[0].group().clone();
        // It copies rho, t, holders, set-up and salt from the string of a corrupt holder, and deals zeros.
        let zeros = |j: usize| {
            let mut b = [&strings[1][..GROUP_BYTES], &[j as u8]].concat();
            b.resize(strings[1].len() - 64, 0);
            hash::end("serac/string", &mut b);
            b
        };
        let copied = |j: usize| take(j, 2, &zeros(j), &[g.kid]).unwrap();
        let (other, same) =
            (copied(0).group().clone(), take(0, 1, &zeros(0), &[]).unwrap().group().kid == g.kid);
        let mut w = World::of(shares, stored.iter().map(keys::again).collect(), Seeds::Fixed("true"));
        let signers = ((1 << cell.0) - 1) << (cell.1 - cell.0);
        let approve = |g: &Group| Approval::new(g, signers, b"", b"m").unwrap();
        let [crossed, own] = [&other, &g].map(|x| w.parties[cell.1 - 1].sign(&approve(x), &[]).err());
        let before =
            core::mem::replace(&mut w.parties[0], Party::new(copied(0), keys::again(&stored[0])).unwrap());
        let joined = w.batch(&mut Meter::new(cell.1), Want::Kits, 4);
        w.parties[0] = before;
        format!(
            "{}, the same tr {}, the same kid {}, and {same} under the name of the first dealer; at a true share its \
             approval ends in {crossed:?} and the true one in {own:?}; a batch under the true kid ends in {joined:?} \
             with its share and in {:?} with the true one",
            name(cell),
            other.tr() == g.tr(),
            other.kid == g.kid,
            w.batch(&mut Meter::new(cell.1), Want::Kits, 4)
        )
    };
    outcome("serac-second-dealer", &each(&[(2, 3, 1), (3, 4, 1)], play));
}

/// A model of the link, which is the caller's: a string under a secret for an ML-KEM key.
fn send(key: &[u8; 64], coins: u64, string: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let ek = kem::public_key(MlKem1024, key);
    let (ciphertext, secret) = kem::encapsulate(MlKem1024, &ek, &fixed("coins", coins)).unwrap();
    (ciphertext, covered(&secret[..], string))
}

fn covered(secret: &[u8], b: &[u8]) -> Vec<u8> {
    let mut pad = vec![0; b.len()];
    hash::oracle("link", &[secret]).squeeze(&mut pad);
    pad.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

fn receive(key: &[u8; 64], sent: &(Vec<u8>, Vec<u8>)) -> Vec<u8> {
    covered(&kem::decapsulate(MlKem1024, key, &sent.0).unwrap()[..], &sent.1)
}

#[test]
fn a_lasting_link_key_opens_a_dealt_string() {
    let play = |&cell: &Cell| {
        let (p, n, f) = (row(cell, 2), cell.1, cell.2);
        let stored = keys::set_up(&p, Long::Keccak, Seeds::Fixed("holders"));
        let (kems, names) = (keys::known(&p).kems, (&stored[0].name, &[9; 64]));
        let deal = |i| dealer::deal(&p, &stored[0].terms, &kems, names, &fixed("bytes", i)).ok();
        let bytes = (0..).find(|&i| deal(i).is_some()).unwrap();
        let (strings, link) =
            (deal(bytes).unwrap(), |j: usize, turn: u64| fixed("link", 2 * j as u64 + turn));
        let record: Vec<_> = (0..n).map(|j| send(&link(j, 0), j as u64, &strings[j])).collect();
        let take = |keys: &Keys, b: &[u8]| dealer::take(&keys::known(&p), &[], keys, b, &[1; 32]);
        let shares: Vec<_> =
            (0..n).map(|j| take(&stored[j], &receive(&link(j, 0), &record[j])).unwrap()).collect();
        // Holder 0 erases its share and keys, and falls later. The last f holders are corrupt.
        let mut own = keys::set_up(&p, Long::Keccak, Seeds::Fixed("reader")).remove(0);
        own.name = stored[0].name;
        let corrupt: Set = ((1 << f) - 1) << (n - f);
        let with = |string: Vec<u8>| {
            let read = take(&own, &string);
            read.map(|x| {
                reads(&[x].into_iter().chain(shares[1..].iter().map(again)).collect::<Vec<_>>(), corrupt | 1)
            })
        };
        let retry = send(&link(0, 0), 99, &deal(bytes).unwrap()[0]);
        format!(
            "{}, f corrupt shares and a link key that lasts: the key from the recorded string {:?}, from a retry of a \
             dealer that kept its bytes {:?}; from the record under a link key that was replaced {:?}; from f shares \
             alone {}",
            name(cell),
            with(receive(&link(0, 0), &record[0])),
            with(receive(&link(0, 0), &retry)),
            with(receive(&link(0, 1), &record[0])),
            reads(&shares, corrupt)
        )
    };
    outcome("serac-link-key", &each(&[(2, 3, 1), (3, 4, 1), (3, 5, 2), (5, 7, 2)], play));
}

/// A polynomial modulo 2^17 and X^256 + 1, cut when it is read.
type Wide = [u64; 256];

fn times(a: &Wide, b: &Wide) -> Wide {
    let mut out = [0u64; 256];
    for (i, k) in (0..256).flat_map(|i| (0..256).map(move |k| (i, k))) {
        let (x, at) = (a[i].wrapping_mul(b[k]), (i + k) % 256);
        out[at] = if i + k < 256 { out[at].wrapping_add(x) } else { out[at].wrapping_sub(x) };
    }
    out
}

fn minus(a: &Wide, b: &Wide) -> Wide {
    core::array::from_fn(|i| a[i].wrapping_sub(b[i]))
}

/// The solution of rows of ten factors and a right side. A polynomial is a unit if the sum of its coefficients is odd.
fn solve(mut rows: Vec<Vec<Wide>>) -> Option<Vec<Wide>> {
    let number = |x| core::array::from_fn(|i| if i == 0 { x } else { 0 });
    for c in 0..10 {
        let at = (c..rows.len()).find(|&i| rows[i][c].iter().fold(0, |s, x| s ^ x) & 1 == 1)?;
        rows.swap(c, at);
        let over = (0..14).fold(number(1), |y, _| times(&y, &minus(&number(2), &times(&rows[c][c], &y))));
        let pivot: Vec<_> = rows[c].iter().map(|x| times(x, &over)).collect();
        for row in rows.iter_mut() {
            let by = row[c];
            (c..11).for_each(|k| row[k] = minus(&row[k], &times(&by, &pivot[k])));
        }
        rows[c] = pivot;
    }
    Some(rows[..10].iter().map(|x| x[10]).collect())
}

/// One batch of nonces among h0 and two lines of the adversary, whose points of the key are zero. The adversary reads
/// the points of h0 of s_1 modulo 2^17 from the reply e_u and the points of its own lines.
fn points_of_h0(honest: &mut Party, own: [(Share, &Keys); 2], count: usize, run: u64) -> Option<Vec<u64>> {
    let (g, terms) = (honest.group().clone(), own[0].1.terms);
    let (limits, e) = (Limits::new(&g.profile), terms.small());
    let (layout, plan) = nonces::Layout::new(&limits, &terms, 7, 7, count).unwrap();
    let salt = |k: usize| Salt::draw(own[k].1, &g.kid, &[k as u8 + 1; 64]);
    let first = honest.salt(&fixed("h0", 2 + run), &[]).unwrap().try_into().unwrap();
    let (body, salts) = (
        Order { signers: 7, task: Task::Nonces(count, None) },
        vec![first, salt(0).bytes(), salt(1).bytes()],
    );
    let request =
        Request { kid: g.kid, setup: g.setup, preparers: 7, outsiders: 0, body: body.encode(), salts };
    let start =
        |k: usize| nonces::Batch::start(&own[k].0, own[k].1, salt(k), &request, &limits, 7, count).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..2).map(start).unzip();
    sent.insert(0, honest.join(&[0; 48], &request.encode()).unwrap());
    let (l, mut relay) = (&layout.slots[0], Relay::new(plan.clone(), &request.name(&[])));
    let (mut x, mut mask) = (vec![0; e.m * 1280 * count], vec![0; e.m * 256 * count]);
    let last = plan.round(plan.place_of_public(l.shown));
    for r in 0..last {
        let replies = relay.round(&sent).unwrap();
        sent[0] = honest.step(&replies[0]).unwrap();
        for k in 0..2 {
            let mut read = |_: &nonces::Layout, run: &mut Run| {
                if r + 1 == last {
                    gr::add_scaled(e, &mut x, run.wide(l.x), &gr::lagrange(e, 6, k + 1, 1), 17);
                    gr::add_scaled(e, &mut mask, run.wide(l.mask[0]), &gr::lagrange(e, 6, k + 1, 0), 17);
                }
            };
            sent[k + 1] = runs[k].step_with(&own[k].0, own[k].1, &replies[k + 1], &mut read).unwrap();
        }
    }
    relay.round(&sent).unwrap();
    let plane = |i: usize| {
        let unit = core::array::from_fn(|a| (a == i) as u64);
        gr::first(e, &x, &gr::mul(e, &gr::lagrange(e, 7, 0, 0), &unit))
    };
    let (planes, shown) = ([plane(0), plane(1)], relay.public_wide(l.shown));
    let row = |y: usize| {
        let factors = planes.iter().flat_map(|v| v[1280 * y..][..1280].as_chunks().0.iter().copied());
        factors
            .chain([core::array::from_fn(|i| shown[256 * y + i].wrapping_add(mask[256 * y + i]))])
            .collect()
    };
    let back =
        |v: Wide| (0..256).map(move |i| if i == 0 { v[0] } else { v[256 - i].wrapping_neg() } & gr::mask(17));
    Some(solve((0..count).map(row).collect())?.into_iter().flat_map(back).collect())
}

#[test]
fn a_set_up_under_a_copied_digest() {
    let (p, fit, list) = (row((3, 3, 1), 2), digest(&["h0", "h1", "c2"]), kems(&["h0", "h1", "c2"]));
    let play = |&run: &u64| {
        let stored = match set_up(&p, &["h0", "x1", "c2"], fit) {
            Ok(stored) => stored,
            Err(why) => return format!("run {run}, the set-up with a stranger's line ends in {why:?}"),
        };
        // An honest dealer that does not wait for reports of h1 deals on this set-up. c2 gets its true string.
        let names = (&stored[0].name, &[9; 64]);
        let deal = |i| dealer::deal(&p, &stored[0].terms, &list, names, &fixed("bytes", i)).ok();
        let (strings, known) = (
            (0..).find_map(deal).unwrap(),
            Known { profile: p, kems: list.clone(), setup: None, dealer: [9; 64] },
        );
        let take =
            |j: usize| dealer::take(&known, &[], &stored[j], &strings[j], &fixed("own", j as u64)).unwrap();
        let (mut honest, corrupt) = (Party::new(take(0), keys::again(&stored[0])).unwrap(), take(2));
        let zero = |j: usize| {
            let mut b = corrupt.encode().to_vec();
            let end = b.len() - 129;
            b[GROUP_BYTES..end].fill(0);
            b[GROUP_BYTES] = j as u8;
            let mut out = Share::decode(&b).unwrap();
            out.forge(&stored[j]);
            (out, &stored[j])
        };
        let (found, e, g) =
            (points_of_h0(&mut honest, [zero(1), zero(2)], 16, run), p.cores.small(), corrupt.group());
        let key = found.is_some_and(|points| {
            let mut s = vec![0; e.m * 1280];
            gr::add_scaled(e, &mut s, &points, &gr::lagrange(e, 5, 0, 0), 17);
            gr::add_scaled(e, &mut s, &corrupt.points().2[0], &gr::lagrange(e, 5, 2, 0), 17);
            let signed = |x: &u64| ring::reduce_signed((*x as i64) << 47 >> 47);
            forges(g.pk(), g.t(), &s[..1280].iter().map(signed).collect::<Vec<_>>())
        });
        format!("run {run}, one batch of 16 nonces, no approval: the key {key}")
    };
    outcome("serac-copied-digest", &each(&[1, 2, 3, 4], play));
}
