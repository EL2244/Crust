//! A true share beside keys that others hold: set-ups among strangers, forms from other dealers, slips of a dealer and
//! writes to a store. The crate has no call that lets a share admit keys again, so Share::forge of the feature lab stands
//! for it. It binds the share to any keys with no test, and Party::new then tests profile, holders and number.
mod kit;
#[path = "strangers/read.rs"]
mod read;

use harness::seed::Seeds;
use kit::common::replay::started;
use kit::common::{OWNER, stock_key};
use kit::*;
use read::*;
use seed_engine::keys::{Keys, Origin, Terms, deal, take};
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, hash};
use std::sync::LazyLock;
use yedoma::Party;
use yedoma::import;
use yedoma::key::Share;
use yedoma::profile::Profile;

static DEALER: LazyLock<[u8; 64]> = LazyLock::new(|| dealer(0));
static OTHER: LazyLock<[u8; 64]> = LazyLock::new(|| dealer(1));

/// The terms of dealt set-ups.
fn terms(p: &Profile) -> Terms {
    terms_for(p, &kit::common::keys::Record::run(p.n, Seeds::Fixed("dealt")).kems)
}

/// A set-up on these terms and seeds of ML-KEM keys. Holder j starts first, and holder cut_off gets no last reply.
fn run(t: &Terms, own: &[[u8; 64]], j: usize, cut_off: usize) -> Result<Vec<Option<Keys>>, Refused> {
    let (kems, seeds): (Vec<_>, _) = (own.iter().map(setup::kem_key).collect(), Seeds::Fixed("second"));
    let start = |l: usize| Setup::new(t, l, &kems, &own[l], &seeds.get("set-up", l, j as u64));
    start(j).map_err(|e| ("Setup::new", e))?;
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..t.n).map(|l| start(l).unwrap()).unzip();
    for round in 1..setup::ROUNDS {
        let replies = setup::relay(t, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(x, r)| x.step(r).unwrap()).unzip();
    }
    let replies = setup::relay(t, setup::ROUNDS, &sent).unwrap();
    let end = |(l, (x, r)): (usize, (Setup, &Vec<u8>))| (l != cut_off).then(|| x.finish(r).unwrap());
    Ok(states.into_iter().zip(&replies).enumerate().map(end).collect())
}

/// Whether a host lets a share admit keys again, and whether it first tests their origin against that of the first keys.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Admits {
    Once,
    Again,
    AgainByOrigin,
}

/// Holders 0 to f each get keys of which the adversary holds all other lines. The most attempts that a holder's points
/// took, the true points among those read, and whether f + 1 and f of these holders give the key.
fn read_all(
    m: &Made,
    admits: Admits,
    keys: impl Fn(usize) -> Result<Vec<Keys>, Refused>,
) -> Result<(usize, usize, bool, bool), Refused> {
    let (mut most, mut right, mut got) = (0, 0, Vec::new());
    for j in 0..=m.p.f {
        let ((own, others), mut share) = (without(keys(j)?, j), copy(&m.shares[j]));
        if admits == Admits::AgainByOrigin && own.origin() != m.keys[j].origin() {
            return Err(("the host's test of the origin", Abort::Order));
        }
        if admits != Admits::Once {
            share.forge(&own);
        }
        let (count, x) = points(share, own, &others)?;
        (most, right) = (most.max(count), right + equal(&x, &short(&m.shares[j]).1));
        got.push((j, x));
    }
    Ok((most, right, key(&m.group, &got), key(&m.group, &got[1..])))
}

const ALL_READ: &str = "attempts, true points, key from f + 1 holders, key from f";
const ONE_READ: &str = "attempts, true points, key beside f cheaters";

/// A host runs a set-up on its own ML-KEM key and those of strangers, under the digest of the holders of its key or under
/// the digest of this list. Under the first it takes terms and keys from two records, which the specification bars. The
/// test of Setup::new on the digest and the one admission of a share each stop the move.
#[test]
fn set_ups_among_strangers() {
    for f in [1, 2] {
        let (up, m) = Made::new(&Profile::least(f), 1);
        let among = |copied: bool, j: usize| {
            let mut own: Vec<[u8; 64]> =
                (0..m.p.n).map(|l| Seeds::Fixed("stranger").get("kem", l, j as u64)).collect();
            own[j] = up.own[j];
            let digest = setup::holders(&own.iter().map(setup::kem_key).collect::<Vec<_>>()).unwrap();
            let t = Terms { holders: if copied { up.terms.holders } else { digest }, ..up.terms };
            Ok(run(&t, &own, j, t.n)?.into_iter().flatten().collect())
        };
        for (copied, admits) in
            [(true, Admits::AgainByOrigin), (true, Admits::Once), (false, Admits::AgainByOrigin)]
        {
            let (digest, call) = if copied { ("copied", "Setup::new") } else { ("own", "Party::new") };
            let play = format!("f = {f}, {digest} digest, admits {admits:?}: {ALL_READ}");
            report(&play, read_all(&m, admits, |j| among(copied, j)), Err((call, Abort::Order)));
        }
    }
}

/// A dealer gives a set-up on the terms of a generated key. On a deal no step tests the digest of the holders against a
/// list of keys.
#[test]
fn a_dealer_that_comes_later() {
    for f in [1, 2] {
        let (up, m) = Made::new(&Profile::least(f), 2);
        let dealt = |j: usize| {
            let mut all = deal(&up.terms, &OTHER, &[j as u8 + 1; 64]).unwrap();
            all[j] = take(&up.terms, j, &OTHER, &[], &all[j].sent().unwrap()).unwrap();
            Ok(all)
        };
        let ends = [
            (Admits::Again, Ok((3, 1536 * (f + 1), true, false))),
            (Admits::AgainByOrigin, Err(("the host's test of the origin", Abort::Order))),
            (Admits::Once, Err(("Party::new", Abort::Order))),
        ];
        for (admits, end) in ends {
            report(&format!("f = {f}, admits {admits:?}: {ALL_READ}"), read_all(&m, admits, dealt), end);
        }
    }
}

/// The adversary reads the points of holder 2 of three. The attempts, the true points, and whether they give the key
/// beside the share of this cheater.
fn read_one(shares: &[Share], keys: Vec<Keys>, cheater: usize) -> Result<(usize, usize, bool), Refused> {
    let (own, others) = without(keys, 2);
    let (count, x) = points(copy(&shares[2]), own, &others)?;
    Ok((count, equal(&x, &short(&shares[2]).1), key(shares[2].group(), &[short(&shares[cheater]), (2, x)])))
}

/// A second dealer copies the name of the set-up of a generated key. The host of holder 2 replaces its keys by what it gets
/// under this name, and starts the share on them. They come through keys::take, with the name of the run on the caller's
/// list or off it, or as a stored form that the host reads from the link. The specification bars the replacing, the short
/// list and this read.
#[test]
fn a_second_dealer_copies_the_name() {
    let (up, m) = Made::new(&Profile::least(1), 3);
    let (name, all) = (up.keys[0].name, deal(&up.terms, &OTHER, &[1; 64]).unwrap());
    let taken = |held: &[[u8; 64]]| {
        let one =
            |k: &Keys| take(&up.terms, k.me, &OTHER, if k.me == 2 { held } else { &[] }, &salted(k, &name));
        read_one(&m.shares, all.iter().map(one).collect::<Result<_, _>>().map_err(|e| ("take", e))?, 0)
    };
    let stored = |k: &Keys| {
        let mut b = k.encode();
        b[NAME].copy_from_slice(&name);
        Keys::decode(&Keys::forged(&b).encode()).unwrap()
    };
    let mut mixed: Vec<_> = all.iter().map(stored).collect();
    mixed[2] = started(&up.keys[2]);
    let refused = Err(("Party::new", Abort::Order));
    let plays = [
        ("a string, with the name on the list", taken(&[name]), refused),
        ("a string, with the name off the list", taken(&[]), refused),
        ("a stored form from the link", read_one(&m.shares, all.iter().map(stored).collect(), 0), refused),
        (
            "control, the true keys at the holder",
            read_one(&m.shares, mixed, 0),
            Err(("the batch", Abort::Test)),
        ),
    ];
    plays.into_iter().for_each(|(play, end, want)| report(&format!("{play}: {ONE_READ}"), end, want));
}

/// The shares of an import, which holder j takes on keys[j] under the origin from[j]. The owner first tests the reports on
/// the set-up for one name and terms and, if by_origin names one, for this origin, which it then finds in the reports on
/// the shares too. Its trial follows these reports and comes before any run, so it stops none of the plays.
fn imported(
    p: &Profile,
    keys: &[Keys],
    from: &[Origin],
    by_origin: Option<Origin>,
) -> Result<Vec<Share>, Refused> {
    let one = keys.iter().all(|k| k.name == keys[0].name && k.terms == keys[0].terms);
    if !one || keys.iter().any(|k| by_origin.is_some_and(|x| x != k.origin())) {
        return Err(("the owner's test of the reports", Abort::Order));
    }
    let ((pk, sk), t) = (stock_key(&[1; 32]), &keys[0].terms);
    let strings =
        import::split(p, t, (&record(t, from[0]).kems, OWNER, &keys[0].name), &import::keep(&sk), &[2; 64])
            .unwrap();
    let one = |j: usize| import::take(p, (OWNER, &[]), record(t, from[j]).with(&keys[j]), &pk, &strings[j]);
    (0..p.n).map(|j| one(j).map_err(|e| ("import::take", e))).collect()
}

/// The echo of a run is held back at holder 2, and a dealer hands it a form under the name of this run. An import follows.
#[test]
fn a_deal_under_the_name_of_a_run_comes_first() {
    let p = Profile::least(1);
    let up = SetUp::new(&p, Seeds::Run(4));
    let ran = run(&up.terms, &up.own, 0, 2).unwrap();
    let (name, all) = (ran[0].as_ref().unwrap().name, deal(&up.terms, &OTHER, &[1; 64]).unwrap());
    let taken = |k: &Keys| take(&up.terms, k.me, &OTHER, &[], &salted(k, &name)).unwrap();
    for (holder, owner, who) in
        [(false, false, "nobody"), (true, false, "the holder"), (false, true, "the owner")]
    {
        let held: Vec<_> = (0..3).map(|j| ran[j].as_ref().map_or_else(|| taken(&all[j]), started)).collect();
        let from: Vec<_> = held.iter().map(|k| if holder { Origin::Run } else { k.origin() }).collect();
        let end = imported(&p, &held, &from, owner.then_some(Origin::Run));
        let end = end.and_then(|shares| read_one(&shares, all.iter().map(taken).collect(), 0));
        let play = format!("{who} tests the origin: {ONE_READ}");
        report(&play, end, Err(("the owner's test of the reports", Abort::Order)));
    }
}

/// The dealer's test before its clearance, which no crate makes: each holder forms its string again from its store, and
/// the digests match those of the dealer.
fn cleared(held: &[Keys], sent: &[Vec<u8>]) -> Result<(), Refused> {
    let digest = |b: &[u8]| hash::digest("seed-engine/dealt-report", &[b]);
    let good = held.iter().zip(sent).all(|(k, b)| digest(&k.sent().unwrap()) == digest(b));
    if good { Ok(()) } else { Err(("the dealer's test of the digests", Abort::Test)) }
}

/// Cheater 1 reads the salt in its string, deals under it and comes first at holder 2, whose caller names the dealer from
/// its record or from the link. The clearance is a second rule that stops the move.
#[test]
fn a_false_form_under_the_true_name() {
    let p = Profile::least(1);
    let (t, sent) = (terms(&p), strings(&p, 1));
    let (all, own) = (deal(&t, &DEALER, &[1; 64]).unwrap(), deal(&t, &OTHER, &[2; 64]).unwrap());
    for (named, from, clearance) in
        [(*DEALER, "record", false), (*DEALER, "record", true), (*OTHER, "link", false)]
    {
        let one = |k: &Keys| take(&t, k.me, &named, &[], &salted(k, &sent[1][NAME])).unwrap();
        let forms: Vec<_> = own.iter().map(one).collect();
        let late = take(&t, 2, &DEALER, &[forms[2].name], &sent[2]).err();
        let held = [started(&all[0]), started(&all[1]), started(&forms[2])];
        let play = || {
            if clearance {
                cleared(&held, &sent)?;
            }
            let s = imported(&p, &held, &[Origin::Dealt(*DEALER); 3], Some(Origin::Dealt(*DEALER)))?;
            let equal = (0..3).all(|j| s[j].report(&held[j]) == s[0].report(&held[0]));
            Ok((late, equal, read_one(&s, forms.iter().map(started).collect(), 1)?))
        };
        let want = match (from, clearance) {
            ("record", false) => Ok((Some(Abort::Used), true, (3, 1536, true))),
            ("record", true) => Err(("the dealer's test of the digests", Abort::Test)),
            _ => Err(("the owner's test of the reports", Abort::Order)),
        };
        let with = if clearance { "a" } else { "no" };
        let name =
            format!("the dealer from the {from}, {with} clearance: true string, equal reports, {ONE_READ}");
        report(&name, play(), want);
    }
}

/// The keys, the request and the shares.
type Generated = (Vec<Keys>, Vec<u8>, Vec<Share>);

/// A key generation on a dealt set-up, which each holder takes from what reaches it, with or with no clearance.
fn generated(p: &Profile, got: &[Vec<u8>], sent: Option<&[Vec<u8>]>) -> Result<Generated, Refused> {
    let (t, seeds, mut request) = (terms(p), Seeds::Run(5), Vec::new());
    let one = |j: usize| take(&t, j, &DEALER, &[], &got[j]).map_err(|e| ("take", e));
    let keys = (0..p.n).map(one).collect::<Result<Vec<_>, _>>()?;
    sent.map_or(Ok(()), |sent| cleared(&keys, sent))?;
    let mut keep = |_: &_, round, replies: &mut Vec<Vec<u8>>| {
        if round == 0 {
            request.clone_from(&replies[0])
        }
    };
    let (meter, all) = (&mut harness::Meter::new(p.n), vec![*p; p.n]);
    let ends = kit::common::keys::generate_with(
        meter,
        &all,
        (&keys, &record(&t, Origin::Dealt(*DEALER))),
        seeds,
        0,
        0,
        &mut keep,
    );
    let shares = ends.and_then(|x| x.into_iter().collect()).map_err(|e| ("key generation", e))?;
    Ok((keys, request, shares))
}

fn strings(p: &Profile, seed: u8) -> Vec<Vec<u8>> {
    deal(&terms(p), &DEALER, &[seed; 64]).unwrap().iter().map(|k| k.sent().unwrap().to_vec()).collect()
}

/// The string of holder 0 goes to a cheater, and the dealer sends the same deal again or a new one.
#[test]
fn a_slip_of_the_dealer_and_a_retry() {
    for f in [1, 2] {
        let p = Profile::least(f);
        let stray = take(&terms(&p), 0, &DEALER, &[], &strings(&p, 1)[0]).unwrap();
        for (seed, deal) in [(1, "the same"), (2, "a new")] {
            let sent = strings(&p, seed);
            let (keys, request, shares) = generated(&p, &sent, Some(&sent)).unwrap();
            let known: Vec<_> = keys[1..=f].iter().chain([&stray]).collect();
            let end = again(shares[0].group(), &keys[1].name, &keys[1].terms, &seeds(&known), &request);
            report(&format!("f = {f}, {deal} deal: key"), end, seed == 1);
        }
    }
}

/// The last seed and the digest of some strings are zeros. The last f holders cheat, and the seed that they lack is the
/// last one in each other string. The clearance is a second rule that stops the move.
#[test]
fn torn_strings() {
    for f in [1, 2] {
        let p = Profile::least(f);
        for (torn, clearance) in [(f + 1, false), (f + 1, true), (1, false), (0, true)] {
            let (sent, mut all) = (strings(&p, 1), strings(&p, 1));
            all[..torn].iter_mut().for_each(|b| b.iter_mut().rev().take(32 + 64).for_each(|x| *x = 0));
            let end = generated(&p, &all, clearance.then_some(&sent)).map(|(keys, request, shares)| {
                let known: Vec<_> = keys[f + 1..].iter().collect();
                again(shares[0].group(), &keys[0].name, &keys[0].terms, &seeds(&known), &request)
            });
            let want = if torn == 0 { Ok(false) } else { Err(("take", Abort::Malformed)) };
            let with = if clearance { "a" } else { "no" };
            report(&format!("f = {f}, torn strings {torn}, {with} clearance: key"), end, want);
        }
    }
}

/// What guards the file of a host: the digest that ends it, a tag whose key is kept apart, the tag and a stop for good at
/// a refused load, or the tag on encrypted bytes.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Guard {
    Digest,
    Tag,
    Stop,
    Stream,
}

struct Host {
    guard: Guard,
    file: Vec<u8>,
    tag: [u8; 32],
    stopped: bool,
    loads: usize,
}

impl Host {
    fn new(keys: &Keys, guard: Guard) -> Host {
        let mut host = Host { guard, file: keys.encode().to_vec(), tag: [0; 32], stopped: false, loads: 0 };
        host.file = host.plus_stream();
        host.tag = hash::short(&[7; 32], "host/tag", &[&host.file]);
        host
    }

    /// The file plus the stream, which hides plain bytes and opens hidden ones.
    fn plus_stream(&self) -> Vec<u8> {
        let mut stream = vec![0; self.file.len()];
        if self.guard == Guard::Stream {
            hash::prf(&[9; 32], "host/stream", &[]).squeeze(&mut stream);
        }
        self.file.iter().zip(stream).map(|(a, b)| a ^ b).collect()
    }

    /// Whether the host starts.
    fn load(&mut self) -> bool {
        self.loads += 1;
        let fits =
            self.guard == Guard::Digest || self.tag == hash::short(&[7; 32], "host/tag", &[&self.file]);
        let good = !self.stopped && fits && Keys::decode(&self.plus_stream()).is_ok();
        self.stopped |= self.guard == Guard::Stop && !good;
        good
    }
}

/// A writer that reads nothing sets one byte after another in the keys of holder 0, and sees whether the host starts. It
/// takes the last seed, which the last f holders lack. Their seeds and the recorded request then give a generated key.
#[test]
fn blind_writes_and_loads() {
    let guards = [Guard::Digest, Guard::Tag, Guard::Stop, Guard::Stream];
    for (f, loads) in [(1, [4235, 4235, 8192, 4586]), (2, [3616, 3616, 8192, 3996])] {
        let (up, m) = Made::new(&Profile::least(f), 6);
        for (guard, loads) in guards.into_iter().zip(loads) {
            let mut host = Host::new(&up.keys[0], guard);
            let (at, mut seed) = (host.file.len() - TAIL - 32, [0; 32]);
            for i in 0..32 {
                let mut passes = |x: &u8| {
                    host.file[at + i] = *x;
                    host.load()
                };
                seed[i] = (0..=255).find(&mut passes).unwrap_or(0);
            }
            let known: Vec<_> = up.keys[f + 1..].iter().collect();
            let all = |u| known.iter().find_map(|k| k.seed(u)).unwrap_or(seed);
            let end = again(&m.group, &known[0].name, &up.terms, &all, &m.rec.request);
            let want = (loads, matches!(guard, Guard::Digest | Guard::Tag));
            report(&format!("f = {f}, {guard:?}: loads for 32 bytes, key"), (host.loads, end), want);
        }
    }
}

/// A writer puts keys of its own making, and then a share too, in the place of those of holder 2.
#[test]
fn a_false_store_loads() {
    let (up, mut m) = Made::new(&Profile::least(1), 7);
    let mut b = deal(&up.terms, &OTHER, &[1; 64]).unwrap()[2].encode();
    b[NAME].copy_from_slice(&up.keys[0].name);
    let keys = Keys::forged(&b);
    let loads = |guard| Host { file: keys.encode().to_vec(), ..Host::new(&up.keys[2], guard) }.load();
    report(
        "false keys load under the digest, and under a tag",
        [Guard::Digest, Guard::Tag].map(loads),
        [true, false],
    );
    let start = |share: &Share| Party::new(copy(share), started(&keys)).err();
    report("the refusal of a start on them, with the true share", start(&m.shares[2]), Some(Abort::Order));
    let share = zeros(&m.group, &keys);
    let same = share.report(&keys) == m.shares[2].report(&up.keys[2]);
    report("with a false share: refusal, equal report", (start(&share), same), (None, true));
    let signs = |m: &Made| m.world(0).sign(&mut harness::Meter::new(3), b"", b"m", 16).map(drop).map_err(why);
    let before = signs(&m);
    (m.shares[2], m.keys[2]) = (share, keys);
    report("signing before and after these writes", (before, signs(&m)), (Ok(()), Err(Abort::Test)));
}
