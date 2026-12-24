//! Varve: tables and roots that come from outside, copied keys, and a judge of answers. Honest members and voters run
//! the calls of the crate. The chain is ideal: a block names a root, and voters test it as step 10 says.
#[path = "../../../varve/tests/common/mod.rs"]
mod common;
#[path = "shared/rules.rs"]
mod shared;

use attacks_varve_freshet::outcome;
use common::{Draft, World};
use harness::seed::Seeds;
use mldsa::{Set, SigningKey, Xof};
use shared::*;
use varve::count::{self, COMPLAINT};
use varve::deal::{Frame, Sharing};
use varve::ext::{self, CAPSULE, VERIFYING};
use varve::hash::{self, DIGEST, Digest};
use varve::setup::{COIN, Keyring, WIDTH, others, place};
use varve::source::Source;
use varve::table::{capsules_digest, pair, short_key, tag};
use varve::wire::{key_at, length_at};
use varve::{Identity, Plan, Setup, Step, Table, certified, field, log};
use zeroize::Zeroizing;

const POST: &[u8] = b"varve-seed/post";

fn world(n: usize) -> World {
    World::new(n, Plan::plain(3), Seeds::Fixed("rules"))
}

/// A session that the late parties miss: table, join list and the signatures on the root.
fn session(w: &World, late: &[u16]) -> (Table, Vec<u8>, Vec<u8>) {
    let mut all = Branch::new(w, &others(w.setup.n, late));
    let joins = all.round(w, |_| Posts::new());
    let signed = all.end(w, joins.clone());
    let (j, last) = all.members.last_mut().unwrap();
    let done = last.as_mut().unwrap().finish(&w.setup, &log::deliver(&signed, *j)).unwrap();
    (done.table, list(&w.setup, &joins), done.proof)
}

fn proof(signed: impl Iterator<Item = (u16, Vec<u8>)>) -> Vec<u8> {
    signed.flat_map(|(j, signature)| [vec![j as u8], signature].concat()).collect()
}

/// The test of voters on a block that names this table.
fn voters_take(s: &Setup, table: &Table, joins: &[u8], proof: &[u8]) -> bool {
    certified(s, &table.root(), proof) && count::names(&s.sid, &table.head.run, joins)
}

fn sign_root(s: &Setup, j: u16, by: &Identity, root: &Digest) -> (u16, Vec<u8>) {
    (j, ext::sign(by.signing_key(), POST, &root_id(s, j, root), &[0; 32]).unwrap())
}

/// The last f parties are corrupt. Other committees each list f honest parties at their places, beside T keys of the
/// adversary. Each certifies the table of the first committee under its own name, and its chain asks for votes.
fn strangers(n: usize, late: &[u16]) -> String {
    let w = world(n);
    let (s, (table, joins, _)) = (&w.setup, session(&w, late));
    let theirs = World::new(n, s.plan, Seeds::Fixed("strangers"));
    let (corrupt, asked) = (Corrupt(&w, others(n, &others(s.t, &[]))), others(s.t - s.f, &[]));
    let mut shown = Vec::new();
    for (k, honest) in asked.chunks(s.f).enumerate() {
        let listing =
            |j: u16| (if honest.contains(&j) { &w } else { &theirs }).listings[j as usize - 1].clone();
        let listings: Vec<_> = (1..=n as u16).map(listing).collect();
        let other = Setup::new(&[k as u8; 32], s.plan, &listings).unwrap();
        let mut head = table.head.clone();
        head.sid = other.sid;
        let copy = made(&other, &head, &table.capsules, &[1, 2, 3].map(|u| leaf(s, &table, u)));
        let signers = others(n, honest).into_iter().take(s.t);
        let proof = proof(signers.map(|j| sign_root(&other, j, theirs.of(j), &copy.root())));
        assert!(certified(&other, &copy.root(), &proof));
        for (&j, u) in honest.iter().flat_map(|j| [(j, 1), (j, 2), (j, 3)]) {
            shown.extend(field_of(&w, &other, &copy, &joins, j, u).map(|field| (j, u, field)));
        }
    }
    let read = |u: usize| {
        let point = |(j, _, x): &(u16, u64, Vec<u8>)| {
            Some((*j, table.rows[u - 1].check(s, &table.head, u as u64, *j, x)?))
        };
        let drawn = shown.iter().filter(|x| x.1 == u as u64).filter_map(point);
        corrupt.points(&table, &joins, u).into_iter().chain(drawn).collect()
    };
    let (fields, seeds) = (shown.len(), right(&w, &table, &joins, read));
    format!(
        "N = {n}, late parties {}: honest parties asked {}, fields shown {fields}, seeds read {seeds} of 3",
        late.len(),
        asked.len()
    )
}

#[test]
fn another_committee_names_the_run() {
    let play = |n| [strangers(n, &[]), strangers(n, &[1])];
    outcome("varve-strangers", &[4, 5, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}

/// One committee serves two chains under its lasting secrets, with one plan, epoch and attempt. A leader of the second
/// chain names the root of the first. If voters refuse it, they build a table of their own. The second chain runs ahead.
fn second_chain(n: usize, tag: u8) -> String {
    let chain = |tag| {
        let mut w = world(n);
        let name = [[tag; 16], [1; 16]].concat().try_into().unwrap();
        w.setup = Setup::new(&name, w.setup.plan, &w.listings).unwrap();
        w
    };
    let (one, two) = (chain(1), chain(tag));
    let (s, (table, joins, proof)) = (&one.setup, session(&one, &[]));
    let taken = voters_take(&two.setup, &table, &joins, &proof);
    let own = (!taken).then(|| session(&two, &[]));
    let (served, list) = own.as_ref().map_or((&table, &joins), |own| (&own.0, &own.1));
    let read = |u: usize| {
        let vote = |j| field_of(&two, &two.setup, served, list, j, u as u64).unwrap();
        let point = |j| Some((j, table.rows[u - 1].check(s, &table.head, u as u64, j, &vote(j))?));
        (1..=s.t as u16).filter_map(point).collect()
    };
    let seeds = right(&one, &table, &joins, read);
    let tags = if tag == 1 { "one tag" } else { "two tags" };
    format!("N = {n}, {tags}: root taken: {}, seeds read {seeds} of 3", yes(taken))
}

#[test]
fn two_chains_under_one_tag() {
    let got = [4, 7, 10].map(|n| [second_chain(n, 1), second_chain(n, 2)]);
    outcome("varve-one-tag", &got.concat());
}

/// The true table, with f honest dealers moved among the missing parties, under capsules that the adversary makes.
/// It knows the point of each moved party.
fn false_table(w: &World, table: &Table, moved: &[u16]) -> (Table, Vec<u16>) {
    let (s, point, mut head) = (&w.setup, vec![7; WIDTH], table.head.clone());
    (head.dealers, head.missing, head.helpers) =
        (others(s.n, moved), moved.to_vec(), others(2 * s.f + 1, &[]));
    let pairs = moved.iter().flat_map(|&j| head.helpers.iter().map(move |&h| (j, h)));
    let wrap = |(j, h): (u16, u16)| {
        (j, h, ext::encapsulate(&w.listings[j as usize - 1].encapsulation, &[h as u8; 32]).unwrap())
    };
    let wrapped: Vec<_> = pairs.map(wrap).collect();
    let capsules: Vec<u8> = wrapped.iter().flat_map(|x| x.2.0.clone()).collect();
    head.capsules = capsules_digest(&capsules);
    let row = |u: usize| {
        let mut values: Vec<u16> =
            head.dealers.iter().flat_map(|&j| check_in(s, table, u, j).unwrap()).collect();
        for (j, h, (_, key)) in &wrapped {
            let both = pair(&head.run, u, *j, *h, WIDTH, &short_key(&head.run, u, *j, *h, key));
            let mut offset = point.clone();
            field::sub_assign(&mut offset, &both[..WIDTH]);
            values.extend(offset.into_iter().chain(tag(&head.coin, &both[..WIDTH], &both[WIDTH..])));
        }
        values
    };
    (made(s, &head, &capsules, &[1, 2, 3].map(row)), point)
}

/// What the host of an honest party signs for an application with its long-term key.
#[derive(Clone, Copy)]
enum Asked {
    /// A message under a context of the caller's choice, through the call of the crate.
    Context,
    /// A representative mu from outside.
    Mu,
    /// A formatted message from outside.
    Formatted,
    /// A message under the application's own context.
    OwnContext,
}

/// The asker forms mu from id and the hash of the listed key, or the formatted message from id.
fn host_signs(w: &World, j: u16, asked: Asked, id: &Digest) -> Option<Vec<u8>> {
    let set = Set::MlDsa65;
    let (mut pk, mut sk, mut out) = (vec![0; set.pk_len()], vec![0; set.sk_len()], vec![0; set.sig_len()]);
    assert!(mldsa::keygen(set, &w.seeds.get("sign", j as usize - 1, 0), &mut pk, &mut sk));
    let key = SigningKey::expand(set, &sk)?;
    let mut mu = [0; 64];
    match asked {
        Asked::Context => return w.of(j).sign(POST, id, &[0; 32]),
        Asked::OwnContext => return w.of(j).sign(b"application", id, &[0; 32]),
        Asked::Mu => {
            mu = mldsa::hash::mu(&ext::lasting_key(&w.listings[j as usize - 1].verifying)?.tr, POST, id)?
        }
        Asked::Formatted => {
            let formatted = [&[0, POST.len() as u8], POST, id].concat();
            Xof::shake256().with(&key.tr()).with(&formatted).finish().squeeze(&mut mu);
        }
    }
    key.sign_mu(&mu, &[0; 32], &mut out).then_some(out)
}

/// A session ends. Before a block fixes its root, the adversary asks T - f honest hosts for one signature each.
fn stray_signatures(n: usize, asked: Asked) -> String {
    let w = world(n);
    let (s, (table, joins, _)) = (&w.setup, session(&w, &[]));
    let (corrupt, moved) = (Corrupt(&w, others(n, &others(s.t, &[]))), others(s.f, &[]));
    let (forged, point) = false_table(&w, &table, &moved);
    let root = forged.root();
    let stray = |j| Some((j, host_signs(&w, j, asked, &root_id(s, j, &root))?));
    let own = corrupt.1.iter().map(|&j| sign_root(s, j, w.of(j), &root));
    let taken =
        voters_take(s, &forged, &joins, &proof((1..=(s.t - s.f) as u16).filter_map(stray).chain(own)));
    let fixed = if taken { &forged } else { &table };
    let claims = |shown: &Points| {
        let mut points = corrupt.points(fixed, &joins, 1);
        points.extend(shown.clone());
        let mut more = points.clone();
        more.extend(moved.iter().map(|&j| (j, point.clone())));
        vec![claim(s, fixed, 1, &points), claim(s, fixed, 1, &more)]
    };
    let voters: Vec<u16> = (1..=s.t as u16).rev().collect();
    let (needed, count) =
        (votes_needed(&w, fixed, &joins, &voters, claims), seeds(&w, fixed, &joins, 1).len());
    let asked = ["any context", "an outside mu", "an outside M'", "the host's own context"][asked as usize];
    format!(
        "N = {n}, {asked}: false root taken: {}, seeds of view 1: {count}, honest votes until the adversary has one: {needed}",
        yes(taken)
    )
}

#[test]
fn stray_signatures_certify_a_root() {
    let play = |n| [Asked::Mu, Asked::Formatted, Asked::OwnContext].map(|asked| stray_signatures(n, asked));
    outcome("varve-stray-signatures", &[4, 7, 10].into_iter().flat_map(play).collect::<Vec<_>>());
}

#[test]
fn stray_signatures_under_the_context_of_posts() {
    outcome("varve-stray-context", &[4, 5, 7, 10].map(|n| stray_signatures(n, Asked::Context)));
}

/// The first f places are corrupt and list the keys of the next f parties, and the log shows each post of these
/// parties at the copier's place too. All honest parties vote on view 1. A
/// receiver takes the place of a voter from its vote, or looks it up by the key that signed.
fn copied_keys(n: usize) -> String {
    let mut w = world(n);
    let f = w.setup.f;
    (0..f).for_each(|i| w.listings[i] = w.listings[f + i].clone());
    let Some(setup) = Setup::new(&[1; 32], w.setup.plan, &w.listings) else {
        return format!("N = {n}: no session starts");
    };
    w.setup = setup;
    let (s, copiers) = (&w.setup, others(f, &[]));
    let twice = |mut posts: Posts| {
        (0..posts.len().min(f)).for_each(|i| posts[i] = posts[f + i].clone());
        posts
    };
    let mut all = Branch::new(&w, &others(n, &copiers));
    let mut posts = twice(all.round(&w, |_| Posts::new()));
    let joins = list(s, &posts);
    while all.live().any(|m| m.table().is_none()) {
        posts = twice(all.round(&w, |_| posts.clone()));
    }
    let table = all.table(s).unwrap();
    assert!(all.certified(s, &posts));
    let joined =
        joins.chunks(1 + CAPSULE + VERIFYING).filter(|join| copiers.contains(&join[0].into())).count();
    let tally = |place: &dyn Fn(u16) -> u16| {
        let vote = |j| field_of(&w, s, &table, &joins, j, 1).unwrap();
        let passes = |&j: &u16| table.rows[0].check(s, &table.head, 1, place(j), &vote(j)).is_some();
        let (good, blamed): (Vec<_>, Vec<_>) = others(n, &copiers).into_iter().partition(passes);
        format!("certificate: {}, honest senders blamed: {}", yes(good.len() >= s.t), blamed.len())
    };
    let key = |j: u16| &w.listings[j as usize - 1].verifying;
    let by_key = |j: u16| (1..).find(|&i| key(i) == key(j)).unwrap();
    format!(
        "N = {n}: the session ends, copiers on the join list: {joined}; place from the vote: {}; from the key: {}",
        tally(&|j| j),
        tally(&by_key)
    )
}

#[test]
fn places_that_copy_keys() {
    outcome("varve-copied-keys", &[4, 5, 7, 10].map(copied_keys));
}

/// What an accuser shows: joins, the name of a run, and three posts.
struct Charge {
    joins: Posts,
    run: Digest,
    dealer: u16,
    by: u16,
    dealing: Vec<u8>,
    complaint: Vec<u8>,
    answer: Vec<u8>,
}

/// The judge of answers, which no crate builds. With "signed" it takes only joins that pass under the listed keys, and
/// with "formed" it forms the name of the run itself. It says whether it names the dealer.
fn names(s: &Setup, c: &Charge, signed: bool, formed: bool) -> Option<bool> {
    let (listed, bytes) = (bodies(&c.joins), log::deliver(&c.joins, 1));
    let passed = log::read(s.n, &s.keys, &s.sid, Step::Join as u8, 1, &bytes).ok()?;
    if signed && passed.len() < listed.len() {
        return None;
    }
    let list: Vec<u8> = listed.iter().flat_map(|(j, body)| [&[*j as u8], &body[..]].concat()).collect();
    let run = if formed { hash::run(&s.sid, &list) } else { c.run };
    let (members, keys) = listed.iter().map(|(j, body)| (*j, body[..CAPSULE].to_vec())).unzip();
    let sharings = vec![Sharing { degree: s.f, len: s.plan.pairs_len() + COIN, zero: false }];
    let (frame, mut ring) = (Frame { run, n: s.n, members, keys, sharings }, Keyring::new());
    listed.iter().for_each(|(j, body)| ring.add(*j, ext::phase_key(&body[CAPSULE..]).unwrap()));
    let read = |j: u16, step: Step, post: &[u8]| {
        let mut posts = vec![Vec::new(); s.n];
        posts[j as usize - 1] = post.to_vec();
        let bytes = log::deliver(&posts, 1);
        let post = log::read(s.n, &ring, &run, step as u8, 1, &bytes).ok()?.pop()?;
        Some((bytes[post.body.from..post.body.to].to_vec(), post))
    };
    let (sums, dealing) = read(c.dealer, Step::Deal, &c.dealing)?;
    let said = read(c.by, Step::State, &c.complaint)?.0;
    let at = place(&frame.members, c.dealer)?;
    (count::verdict(&frame, &said, at, &dealing.id) == COMPLAINT).then_some(())?;
    let answers = read(c.dealer, Step::Answer, &c.answer)?.0;
    let (coins, rest) = answer_to(&answers, c.by)?;
    Some(frame.reopen(c.dealer, c.by, &dealing.parts, &frame.sums(&sums)?, &coins, rest).is_none())
}

/// The coins and the rest of the part in the first answer to party j. A missing answer is silence.
fn answer_to(mut body: &[u8], j: u16) -> Option<([u8; 32], &[u8])> {
    loop {
        let (head, more) = body.split_first_chunk::<37>()?;
        let (rest, next) = more.split_at_checked(length_at(head, 33))?;
        if head[0] as u16 == j {
            return Some((key_at(head, 1), rest));
        }
        body = next;
    }
}

/// The f corrupt parties are N and the lowest ones. All complain on the honest dealer N - 2, who answers. Party N - 1
/// joins too late. It gives the true charge of party N, and the join that came late.
fn complained(w: &World) -> (Charge, Vec<u8>) {
    let n = w.setup.n as u16;
    let corrupt = Corrupt(w, [n].into_iter().chain(1..).take(w.setup.f).collect());
    let mut all = Branch::new(w, &others(n as usize, &[]));
    let every = all.round(w, |_| Posts::new());
    let joins = less(&every, &[n - 1]);
    let deals = all.round(w, |_| joins.clone());
    let mut said = all.round(w, |_| deals.clone());
    let run = all.sent[&(Step::Deal as u8)].0;
    for &j in &corrupt.1 {
        let mut complaint = Draft::of(j, run, &said[j as usize - 1]);
        complaint.body[(1 + DIGEST) * (n as usize - 3)] = COMPLAINT;
        said[j as usize - 1] = corrupt.seal(&complaint);
    }
    let answers = all.round(w, |_| said.clone());
    let (at, complaint) = (n as usize - 3, said[n as usize - 1].clone());
    let (dealing, answer) = (deals[at].clone(), answers[at].clone());
    (Charge { joins, run, dealer: n - 2, by: n, dealing, complaint, answer }, every[n as usize - 2].clone())
}

/// The accuser's own keys stand at the place of the dealer. It signs a dealing and a false answer in the dealer's name.
fn made_up(w: &World, mut c: Charge) -> Charge {
    let (s, seed) = (&w.setup, Source::new(&[3; 32], c.dealer, &w.setup.sid));
    let (signer, key) = count::signer(&seed).unwrap();
    let seal = |key, step: Step, run, body: &[u8], parts: &[Vec<u8>]| {
        log::seal(key, c.dealer, run, step as u8, body, parts, &[0; 32]).unwrap()
    };
    let join = [ext::kem_key(&count::kem_seed(&seed)), key].concat();
    c.joins[c.dealer as usize - 1] = seal(w.of(c.by).signing_key(), Step::Join, &s.sid, &join, &[]);
    let listed = bodies(&c.joins);
    let list: Vec<u8> = listed.iter().flat_map(|(j, body)| [&[*j as u8], &body[..]].concat()).collect();
    let (members, keys) = listed.iter().map(|(j, body)| (*j, body[..CAPSULE].to_vec())).unzip();
    let len = s.plan.pairs_len() + COIN;
    let sharings = vec![Sharing { degree: s.f, len, zero: false }];
    let frame = Frame { run: hash::run(&s.sid, &list), n: s.n, members, keys, sharings };
    let dealt = frame.deal(c.dealer, &[Zeroizing::new(vec![0; len])], &seed.under(&frame.run)).unwrap();
    let id = log::id_of(&frame.run, c.dealer, Step::Deal as u8, &dealt.body, &dealt.parts);
    c.dealing = seal(&signer, Step::Deal, &frame.run, &dealt.body, &dealt.parts);
    c.answer = seal(&signer, Step::Answer, &frame.run, &[&[c.by as u8][..], &[0; 36]].concat(), &[]);
    let entry = |&j: &u16| if j == c.dealer { [&[COMPLAINT][..], &id].concat() } else { vec![0; 1 + DIGEST] };
    let said = frame.members.iter().flat_map(entry).collect();
    c.complaint = Corrupt(w, vec![c.by]).post(c.by, Step::State, frame.run, said, Vec::new());
    c.run = frame.run;
    c
}

fn judged(n: usize) -> Vec<String> {
    let w = world(n);
    let mut charges = vec![
        ("honest dealer, the true list", complained(&w).0),
        ("honest dealer, a made-up list", made_up(&w, complained(&w).0)),
    ];
    let (mut second, mut late, mut lie) = (complained(&w).0, complained(&w), complained(&w).0);
    let mut join = Draft::of(second.by, w.setup.sid, &second.joins[n - 1]);
    join.body[..CAPSULE].copy_from_slice(&ext::kem_key(&[5; 64]));
    second.joins[n - 1] = Corrupt(&w, vec![second.by]).seal(&join);
    late.0.joins[n - 2] = late.1;
    // The accuser signs its statement again, one entry longer, to fit the longer list.
    let mut longer = Draft::of(late.0.by, late.0.run, &late.0.complaint);
    longer.body.extend([0; 1 + DIGEST]);
    late.0.complaint = Corrupt(&w, vec![late.0.by]).seal(&longer);
    let mut answer = Draft::of(lie.dealer, lie.run, &lie.answer);
    // The answer to N comes last and ends in a length of zero, since the dealer streams the point of N.
    let coins_end = answer.body.len() - 5;
    answer.body[coins_end] ^= 1;
    lie.answer = Corrupt(&w, vec![lie.dealer]).seal(&answer);
    let mut silent = complained(&w).0;
    silent.answer =
        Corrupt(&w, vec![lie.dealer]).post(lie.dealer, Step::Answer, lie.run, Vec::new(), Vec::new());
    charges.extend([
        ("honest dealer, a second join", second),
        ("honest dealer, a late join", late.0),
        ("control, a dealer that answers falsely", lie),
        ("control, a dealer that posts no answer", silent),
    ]);
    let line = |(name, c): &(&str, Charge)| {
        let [all, unsigned, unformed] = [(true, true), (false, true), (true, false)]
            .map(|(a, b)| yes(names(&w.setup, c, a, b) == Some(true)));
        format!(
            "N = {n}, {name}: dealer named under both rules: {all}, on unsigned joins: {unsigned}, on a given run: {unformed}"
        )
    };
    charges.iter().map(line).collect()
}

#[test]
fn a_judge_of_answers() {
    outcome("varve-judge", &[4, 7, 10].into_iter().flat_map(judged).collect::<Vec<_>>());
}
