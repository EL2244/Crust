//! Records that name too little: reports to a taker of a key, strings of an import, approvals and words to erase. The
//! taker, the owner and the hosts are steps of callers, which no crate makes, so the plays hold short forms of them.
mod kit;
#[path = "strangers/read.rs"]
mod read;

use harness::{Meter, seed::Seeds};
use kit::common::replay::started;
use kit::common::{OWNER, World, stock_key};
use kit::*;
use mldsa::{Set::MlDsa65, encode::sk_decode};
use read::*;
use seed_engine::keys::{Keys, Origin, Report, deal};
use seed_engine::{Abort, Set, fq, hash, wire};
use yedoma::Approval;
use yedoma::coordinator::Turn;
use yedoma::import::{holds, split, take};
use yedoma::key::{GROUP_BYTES, Share};
use yedoma::profile::{KEY, Profile};

const OTHER: &[u8] = &[8; 32];

/// s_1 from the points modulo q of these holders.
fn opened(points: &[(usize, &[u32])]) -> Vec<u32> {
    let set: Set = points.iter().map(|x| 1 << x.0).sum();
    let term = |i, x: &(usize, &[u32])| mldsa::ring::mul(fq::lagrange(set, x.0), x.1[i]);
    (0..1280).map(|i| points.iter().fold(0, |s, x| mldsa::ring::add(s, term(i, x)))).collect()
}

fn sign(shares: &[&Share]) -> bool {
    signs(shares[0].group(), &opened(&shares.iter().map(|x| (x.me(), x.opened().0)).collect::<Vec<_>>()))
}

/// A taker wants one kid and tr in all reports, and tests the named fields against its record of a generated key.
fn takes(reports: &[Report], p: &Profile, holders: &[u8; 64], fields: &str) -> bool {
    let fits = |r: &Report| {
        (r.kid, r.tr) == (reports[0].kid, reports[0].tr)
            && (!fields.contains("holders") || r.holders == *holders)
            && (!fields.contains("profile") || r.profile == p.encode())
            && (!fields.contains("keys") || r.keys == Origin::Run)
            && (!fields.contains("shares") || r.shares == Origin::Run)
    };
    reports.len() == p.n && reports.iter().all(fits)
}

/// The tests under which the taker takes the key, among these: no field, each alone, all but one, and all. Cheaters repeat
/// the report of an honest member.
fn taken(honest: Vec<Report>, p: &Profile, holders: &[u8; 64]) -> Vec<&'static str> {
    let reports: Vec<_> = (0..p.n).map(|j| honest[j.min(honest.len() - 1)].clone()).collect();
    let all = ["", "holders", "profile", "keys", "shares", "profile keys shares", "holders keys shares"];
    let more = ["holders profile shares", "holders profile keys", "holders profile keys shares"];
    all.into_iter().chain(more).filter(|x| takes(&reports, p, holders, x)).collect()
}

fn reports(m: &Made, count: usize) -> Vec<Report> {
    (0..count).map(|j| m.shares[j].report(&m.keys[j]).unwrap()).collect()
}

#[test]
fn reports_that_name_too_little() {
    let seeds = Seeds::Run(1);
    let (three, five) = (Profile::least(1), Profile::least(2));
    let draw = |label, n| (0..n).map(|j| seeds.get(label, j, 0)).collect::<Vec<_>>();
    let made = |p: &Profile, own| Made::on(p, &SetUp::among(p, own, draw("again", p.n), seeds).keys, seeds);
    // The two honest members of a list of three also sit in a list of five, beside three strangers.
    let up = SetUp::new(&three, seeds);
    let m = made(&five, [&up.own[..2], &draw("stranger", 3)].concat());
    let end =
        (taken(reports(&m, 2), &three, &up.terms.holders), sign(&[&m.shares[2], &m.shares[3], &m.shares[4]]));
    report("a list of five: taken under, strangers sign", end, (vec!["", "keys", "shares"], true));
    // They also sit in another list of three, beside one stranger.
    let m = made(&three, [&up.own[..2], &draw("stranger", 1)].concat());
    let end = (taken(reports(&m, 2), &three, &up.terms.holders), sign(&[&m.shares[2]]));
    let under = vec!["", "profile", "keys", "shares", "profile keys shares"];
    report("another list of three: taken under, the stranger signs", end, (under, false));
    // The holders of a list of five with f = 2, two of them cheaters, also make a key with f = 1.
    let (weak, up) = (Profile { n: 5, m: 5, t: 5, ..three }, SetUp::new(&five, seeds));
    let m = made(&weak, up.own.clone());
    let end = (taken(reports(&m, 3), &five, &up.terms.holders), sign(&[&m.shares[3], &m.shares[4]]));
    let under = vec!["", "holders", "keys", "shares", "holders keys shares"];
    report("a lower threshold: taken under, two cheaters sign", end, (under, true));
    // A dealer gives a set-up on the terms of this list.
    let dealt = deal(&up.terms, &dealer(1), &[1; 64]).unwrap();
    let (m, known) = (Made::on(&five, &dealt, seeds), dealt.iter().collect::<Vec<_>>());
    let key = again(&m.group, &dealt[0].name, &up.terms, &read::seeds(&known), &m.rec.request);
    let under = vec!["", "holders", "profile", "shares", "holders profile shares"];
    let end = (taken(reports(&m, 3), &five, &up.terms.holders), key);
    report("a dealt set-up: taken under, the dealer signs", end, (under, true));
    // An owner imports a key of its own on the set-up of this list.
    let held = Import::new(&five, 1);
    let shares = held.shares(&held.strings);
    let honest = (0..3).map(|j| shares[j].report(&held.keys[j]).unwrap()).collect();
    let key = signs(shares[0].group(), sk_decode(MlDsa65, &held.sk).s1[..5].as_flattened());
    let under = vec!["", "holders", "profile", "keys", "holders profile keys"];
    report(
        "an import: taken under, the owner signs",
        (taken(honest, &five, &up.terms.holders), key),
        (under, true),
    );
    let m = Made::on(&five, &up.keys, seeds);
    let end = (taken(reports(&m, 3), &five, &up.terms.holders).len(), sign(&[&m.shares[3], &m.shares[4]]));
    report("control, a key of the list: tests that it passes, two cheaters sign", end, (10, false));
}

/// A set-up among the holders, and a split of a stock key on it.
struct Import {
    p: Profile,
    keys: Vec<Keys>,
    pk: Vec<u8>,
    sk: Vec<u8>,
    strings: Vec<Vec<u8>>,
}

impl Import {
    fn new(p: &Profile, seed: u64) -> Import {
        let ((pk, sk), keys) = (stock_key(&[1; 32]), SetUp::new(p, Seeds::Run(seed)).keys);
        let mut out = Import { p: *p, keys, pk, sk: sk.to_vec(), strings: Vec::new() };
        out.strings = out.split(1);
        out
    }

    fn split(&self, bytes: u8) -> Vec<Vec<u8>> {
        let t = &self.keys[0].terms;
        let all = split(
            &self.p,
            t,
            (&record(t, Origin::Run).kems, OWNER, &self.keys[0].name),
            &yedoma::import::keep(&self.sk),
            &[bytes; 64],
        );
        all.unwrap().iter().map(|b| b.to_vec()).collect()
    }

    fn take(&self, j: usize, owner: &[u8], stored: &[[u8; 64]], string: &[u8]) -> Result<Share, Abort> {
        let k = &self.keys[j];
        take(&self.p, (owner, stored), record(&k.terms, Origin::Run).with(k), &self.pk, string)
    }

    fn shares(&self, strings: &[Vec<u8>]) -> Vec<Share> {
        (0..self.p.n).map(|j| self.take(j, OWNER, &[], &strings[j]).unwrap()).collect()
    }

    fn world(&self, shares: Vec<Share>) -> World {
        World::of(shares, self.keys.iter().map(started).collect(), Seeds::Run(0))
    }
}

/// Cheater 0 writes a string for holder 1 from its own, with vectors of zeros. It may name itself as the owner.
fn forged(held: &Import, owner: Option<&[u8]>) -> Vec<u8> {
    let mut b = held.strings[0][..held.strings[0].len() - 64].to_vec();
    b[GROUP_BYTES] = 1;
    b[GROUP_BYTES + HEAD..].fill(0);
    if let Some(owner) = owner {
        b[KID].fill(0);
        let (group, name) = (&b[..GROUP_BYTES], &b[GROUP_BYTES + 1..GROUP_BYTES + HEAD]);
        let kid = hash::digest(
            "yedoma/import",
            &[&Origin::of(owner).encode()[1..], &held.keys[0].name, name, group],
        );
        b[KID].copy_from_slice(&kid);
    }
    hash::end("yedoma/string", &mut b);
    b
}

/// The false string comes first at holder 1. The test on the string that comes again and the digest beside a report show
/// it to the owner, which then makes a new split and sends no trial. The last play signs with no trial.
#[test]
fn a_false_string_comes_first() {
    let held = Import::new(&Profile::least(1), 3);
    let (mut shares, string) = (held.shares(&held.strings), forged(&held, None));
    report("the owner from the link", held.take(1, OTHER, &[], &string).err(), Some(Abort::Order));
    let first = held.take(1, OWNER, &[], &string).unwrap();
    let same = first.report(&held.keys[1]) == shares[1].report(&held.keys[1]);
    let late = held.take(1, OWNER, &[first.group().kid], &held.strings[1]).err();
    report(
        "the owner from the record: equal report, the true string",
        (same, late),
        (true, Some(Abort::Used)),
    );
    let handed = |x: &Share| {
        let b = x.encode();
        hash::digest("yedoma/handed", &[&x.group().kid, &b[GROUP_BYTES..b.len() - END]])
    };
    let tests = (holds(&first, &held.keys[1], &held.strings[1]), handed(&first) == handed(&shares[1]));
    report(
        "the true string holds the stored vectors, the digest beside the report fits",
        tests,
        (false, false),
    );
    shares[1] = first;
    let end = held.world(shares).sign(&mut Meter::new(3), b"", b"m", 16).map(drop).map_err(why);
    report("signing", end, Err(Abort::Test));
}

/// Holder 1 has its true share, and takes a second string under this public key, which the rules on one record for each
/// public key, on the link of its known owner and on a trial bar. Its application approves a message for the second
/// record. The host forms the approval on the first record with the same kid, or with the same public key, and hands it
/// to the process of the true share, which approves beside cheater 0. Whether the true key signs the message.
fn approved(held: &Import, owner: &[u8], string: &[u8], lists: bool, by_kid: bool) -> Result<bool, Refused> {
    let mut w = held.world(held.shares(&held.strings));
    let own = w.parties[1].group().clone();
    let second =
        held.take(1, owner, &[own.kid][..lists as usize], string).map_err(|e| ("import::take", e))?;
    let (named, both) = (second.group(), [&own, second.group()]);
    let filed =
        both.into_iter().find(|g| if by_kid { g.kid == named.kid } else { g.pk == named.pk }).unwrap();
    w.coordinator.choose(0b111, 0b011).unwrap();
    w.batch(&mut Meter::new(3), 32).unwrap();
    let words = [Approval::new(&own, b"", b"m"), Approval::new(filed, b"", b"m"), None];
    let mut turn = w.coordinator.begin(b"", b"m").unwrap();
    while let Turn::Send(messages) = turn {
        let answer = |j: usize| w.parties[j].sign(words[j].as_ref(), &messages[j]);
        let answers = (0..3).map(answer).collect::<Result<Vec<_>, _>>().map_err(|e| ("Party::sign", e))?;
        turn = w.coordinator.round(&answers).unwrap();
    }
    Ok(matches!(turn, Turn::Signed(sig) if harness::stock::verifies(&held.pk, b"", b"m", &sig)))
}

/// A false record under the true kid equals the true one in all that an approval names, so its approval serves the true
/// share with no further move. Under another kid the true share refuses an approval that reaches it.
#[test]
fn approvals_for_a_second_record() {
    let held = Import::new(&Profile::least(1), 3);
    let (same, other) = (forged(&held, None), forged(&held, Some(OTHER)));
    let plays = [
        (
            "the true kid, the owner from the link",
            OTHER,
            &same,
            false,
            true,
            Err(("import::take", Abort::Order)),
        ),
        (
            "the owner from the record, a list of kids",
            OWNER,
            &same,
            true,
            true,
            Err(("import::take", Abort::Used)),
        ),
        ("the owner from the record, no list of kids", OWNER, &same, false, true, Ok(true)),
        ("another kid, filed by kid", OTHER, &other, true, true, Err(("Party::sign", Abort::Order))),
        ("another kid, filed by public key", OTHER, &other, true, false, Ok(true)),
    ];
    for (play, owner, string, lists, by_kid, want) in plays {
        report(&format!("{play}: signed"), approved(&held, owner, string, lists, by_kid), want);
    }
}

/// The string of holder 0 goes to a cheater, which refuses nothing. Then all get a string of the same split or a new one.
#[test]
fn a_string_on_a_wrong_link_and_a_retry() {
    let points = |b: &[u8]| wire::take_residues(&b[GROUP_BYTES + HEAD..][..KEY * 23 / 8], KEY).unwrap();
    for f in [1, 2] {
        let held = Import::new(&Profile::least(f), 4);
        for (bytes, split) in [(1, "the same"), (2, "a new")] {
            let (retry, stray) = (held.split(bytes), points(&held.strings[0]));
            let (shares, mut known) = (held.shares(&retry), vec![(0, &stray[..])]);
            known.extend(shares[1..=f].iter().map(|x| (x.me(), x.opened().0)));
            report(
                &format!("f = {f}, {split} split: key"),
                signs(shares[0].group(), &opened(&known)),
                bytes == 1,
            );
        }
    }
}

/// The hosts of an import among three, with one record each, and the owner.
struct Hosts<'a> {
    held: &'a Import,
    records: Vec<Option<Share>>,
    /// Whether the owner has its copy of the key, has marked the latest split as dead, and has its strings.
    copy: bool,
    dead: bool,
    strings: bool,
    /// The reports whose digests have matched a string.
    matched: usize,
}

impl Hosts<'_> {
    /// All take a new split, and the honest holders 1 and 2 report. It gives the kid.
    fn hand(&mut self, bytes: u8) -> [u8; 64] {
        self.records = self.held.shares(&self.held.split(bytes)).into_iter().map(Some).collect();
        (self.dead, self.strings, self.matched) = (false, true, 2);
        self.records[0].as_ref().unwrap().group().kid
    }

    /// Cheater 0 reports.
    fn report(&mut self) {
        self.matched += self.strings as usize;
    }

    /// It refuses, and the mark erases the strings or keeps them.
    fn refuse(&mut self, keeps: bool) {
        (self.dead, self.strings) = (true, keeps);
    }

    /// A word to erase reaches the honest holders. With no name it means the record under this public key.
    fn erase(&mut self, kid: Option<[u8; 64]>) {
        for x in &mut self.records[1..] {
            x.take_if(|x| kid.is_none_or(|kid| kid == x.group().kid));
        }
    }

    /// After all reports and a trial that verifies the owner erases the key. Under the rule it spares it on a dead split.
    fn finish(&mut self, rule: bool) {
        let shares = self.records.iter().flatten().map(copy).collect();
        let tried = self.held.world(shares).sign(&mut Meter::new(3), b"", b"trial", 16).is_ok();
        if self.matched == 3 && tried && !(rule && self.dead) {
            self.copy = false;
        }
    }

    /// The owner has no copy, and the shares that are left do not give the key.
    fn lost(&self) -> bool {
        !self.copy && !sign(&self.records.iter().flatten().collect::<Vec<_>>())
    }
}

#[test]
fn words_to_erase_come_late() {
    let held = Import::new(&Profile::least(1), 5);
    let new =
        || Hosts { held: &held, records: Vec::new(), copy: true, dead: false, strings: false, matched: 0 };
    // The word on a refused split goes out twice, and one copy comes after the next split.
    for (named, names) in [(false, "no kid"), (true, "its kid")] {
        let mut hosts = new();
        let word = named.then_some(hosts.hand(1));
        hosts.refuse(false);
        hosts.erase(word);
        hosts.hand(2);
        hosts.report();
        hosts.finish(true);
        hosts.erase(word);
        report(&format!("the word names {names}: no copy and no two shares are left"), hosts.lost(), !named);
    }
    // The words are held back until the owner has ended.
    let plays = [
        ("a late report, strings kept, erasure on any split", true, true, false, true),
        ("a late report, strings kept, erasure on a live split", true, true, true, false),
        ("a late report, strings erased, erasure on any split", true, false, false, false),
        ("a refusal after all reports, erasure on any split", false, false, false, true),
        ("a refusal after all reports, erasure on a live split", false, false, true, false),
    ];
    for (play, late, keeps, rule, want) in plays {
        let mut hosts = new();
        let word = Some(hosts.hand(1));
        if late {
            hosts.refuse(keeps);
            hosts.report();
        } else {
            hosts.report();
            hosts.refuse(keeps);
        }
        hosts.finish(rule);
        hosts.erase(word);
        report(&format!("{play}: no copy and no two shares are left"), hosts.lost(), want);
    }
}
