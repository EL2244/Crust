//! Lies and faults that the coordinator of key generation outlasts. Each test asserts a promise of
//! proofs/stateless-keygen.md, and each twin_ test runs a like play with a lie or fault removed or changed.
#![allow(clippy::type_complexity)]
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;
mod lies;

use common::Ends;
use common::{first_coordinator, keygen_parties, last_step, taking_over};
use harness::seed::Seeds;
use lies::{Lie, tell};
use nunatak_stateless::Abort;
use nunatak_stateless::bytes::Code;
use nunatak_stateless::engine;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::Party;
#[cfg(feature = "cheat")]
use nunatak_stateless::keygen::Step;
use nunatak_stateless::keygen::coordinator::{Coordinator, Status};
use nunatak_stateless::keygen::key;
use nunatak_stateless::keygen::seeds::{self, Hello, Purpose};
use nunatak_stateless::keygen::wire::{self, Reply, Request};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::tags::LASTING;

const SEEDS: Seeds = Seeds::Fixed("keygen outlast");

type Out = Result<Vec<u8>, Abort>;
type Hook<'a> = &'a mut dyn FnMut(usize, &[u8], &mut [Party]) -> Out;

/// A reply as party p sends it, naming the request m.
fn named(p: usize, m: &[u8], r: Reply) -> Vec<u8> {
    static PI: std::sync::OnceLock<[u8; 64]> = std::sync::OnceLock::new();
    let pi = PI.get_or_init(|| keygen_parties(SEEDS).0.digest());
    r.named(&wire::answers(pi, p, m))
}

fn ask(p: usize, m: &[u8], parties: &mut [Party]) -> Out {
    parties[p].answer(m)
}

fn give(p: usize, m: &[u8], parties: &mut [Party]) -> Out {
    parties[p].end(m).map(|keys| keys.to_vec())
}

fn secret(i: usize) -> Vec<u8> {
    ext::identity(&SEEDS.get("identity", i, 0)).1.to_vec()
}

fn ids() -> [Vec<u8>; 4] {
    [0, 1, 2, 3].map(|i| ext::identity(&SEEDS.get("identity", i, 0)).0)
}

struct Drive {
    purpose: Purpose,
    c: Coordinator,
    parties: Vec<Party>,
    log: Vec<(usize, Option<Request>, Option<Reply>)>,
    stored: [Option<Vec<u8>>; 4],
    rounds: usize,
}

impl Drive {
    fn new(lies: &[(usize, Lie)]) -> Drive {
        let (purpose, mut parties) = keygen_parties(SEEDS);
        for &(i, l) in lies {
            tell(&mut parties[i], l);
        }
        let c = first_coordinator(&purpose);
        Drive { purpose, c, parties, log: Vec::new(), stored: [None, None, None, None], rounds: 0 }
    }

    /// The first coordinator starts again with nothing, as one that lies may do.
    fn new_coordinator(&mut self) {
        self.c = first_coordinator(&self.purpose);
        self.log = Vec::new();
        self.rounds = 0;
    }

    fn step(&mut self, a: Hook, g: Hook) -> bool {
        match self.c.status() {
            Status::Going => {
                self.rounds += 1;
                for (p, m) in self.c.requests() {
                    let reply = a(p, &m, &mut self.parties);
                    let seen = reply.as_ref().ok().and_then(|b| Reply::decode_named(b).map(|x| x.1).ok());
                    self.log.push((p, bare(&m).ok(), seen));
                    self.c.take(p, reply);
                }
                true
            }
            Status::Deliver => {
                self.rounds += 1;
                let all = self.c.deliveries();
                if all.is_empty() {
                    return false;
                }
                for (p, m) in all {
                    let out = g(p, &m, &mut self.parties);
                    if let Ok(b) = &out {
                        self.stored[p] = Some(b.clone());
                    }
                    self.c.delivered(p, &common::names(&self.parties[p], &m), out.map(|_| ()));
                }
                true
            }
            _ => false,
        }
    }

    fn run(&mut self, a: Hook, g: Hook) {
        for _ in 0..400 {
            if !self.step(a, g) {
                return;
            }
        }
    }

    fn until(&mut self, a: Hook, kind: fn(&Request) -> bool) {
        while !self.log.iter().any(|(_, r, _)| r.as_ref().is_some_and(kind)) {
            assert!(self.step(a, &mut give), "the run ended early: {}", self.summary());
        }
    }

    fn summary(&self) -> String {
        let holders: Vec<usize> = (0..4).filter(|&i| self.stored[i].is_some()).collect();
        let marks: Vec<Option<u8>> = (0..4).map(|i| self.parties[i].disk().mark().map(|m| m[0])).collect();
        let opened: Vec<bool> = (0..4).map(|i| self.parties[i].disk().committed.is_some()).collect();
        let r = self.c.refusals();
        format!(
            "status {:?}, rounds {}, {:?}, named {:?}, holders {:?}, marks {:?}, cubes opened {:?}, last refusals {:?}",
            self.c.status(),
            self.rounds,
            self.c.counts(),
            self.c.named(),
            holders,
            marks,
            opened,
            &r[r.len().saturating_sub(4)..]
        )
    }

    /// Runs to the end, repairs each honest party without keys (two tries), and tests Theorem 2: every honest party
    /// holds one key, within f + 1 lists, and no honest party is named.
    fn settle(&mut self, corrupt: usize, a: Hook, g: Hook) -> Result<(), String> {
        self.run(a, g);
        for _ in 0..2 {
            for i in 0..4 {
                if i != corrupt && self.stored[i].is_none() && self.c.repair(i) {
                    self.run(a, g);
                }
            }
        }
        self.judge(corrupt)
    }

    fn judge(&self, corrupt: usize) -> Result<(), String> {
        let mut first: Option<Keys> = None;
        for i in 0..4 {
            if i == corrupt {
                continue;
            }
            if self.c.named()[i] {
                return Err(format!("honest party {i} named: {}", self.summary()));
            }
            let Some(b) = &self.stored[i] else {
                return Err(format!("honest party {i} has no keys: {}", self.summary()));
            };
            let k = Keys::decode(b).unwrap();
            match &first {
                Some(f) if (f.kd, &f.pk) != (k.kd, &k.pk) => {
                    return Err(format!("two keys: {}", self.summary()));
                }
                Some(_) => {}
                None => first = Some(k),
            }
        }
        if self.c.counts().lists > 2 {
            return Err(format!("more than f + 1 lists: {}", self.summary()));
        }
        Ok(())
    }
}

fn must(r: Result<(), String>) {
    if let Err(e) = r {
        panic!("{e}");
    }
}

fn plain(lies: &[(usize, Lie)], corrupt: usize) -> Result<(), String> {
    Drive::new(lies).settle(corrupt, &mut ask, &mut give)
}

/// Party c's decoded reply passed through change, for requests of which pick holds.
fn changed(
    c: usize,
    mut change: impl FnMut(&Request, Reply) -> Option<Reply>,
) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    move |p, m, parties| {
        let out = parties[p].answer(m);
        if p != c {
            return out;
        }
        let r = bare(m)?;
        let (answers, reply) = Reply::decode_named(&out?)?;
        match change(&r, reply) {
            Some(x) => Ok(x.named(&answers)),
            None => Err(Abort::Link),
        }
    }
}

#[test]
fn twin_honest() {
    must(plain(&[], 0));
}

// A false deal by a dealer that is not listed.

#[cfg(feature = "cheat")]
#[test]
fn a_false_deal_by_an_unlisted_dealer_to_one() {
    must(plain(&[(3, Lie::FalseDeal(Some(2)))], 3));
}

#[cfg(feature = "cheat")]
#[test]
fn a_false_deal_by_an_unlisted_dealer_to_all() {
    must(plain(&[(2, Lie::FalseDeal(None))], 2));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_false_deal_by_a_listed_dealer() {
    must(plain(&[(1, Lie::FalseDeal(Some(2)))], 1));
    must(plain(&[(0, Lie::FalseDeal(None))], 0));
}

// A party that says Missing at each list.

#[test]
fn a_party_that_lacks_bytes_at_each_list() {
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| {
        if p == 3 && matches!(common::kind(m), 2 | 16) {
            Ok(named(p, m, Reply::Missing(vec![(0, 1)])))
        } else {
            parties[p].answer(m)
        }
    };
    must(Drive::new(&[]).settle(3, &mut hook, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_silent_at_each_list() {
    must(plain(&[(3, Lie::Silent(Step::Accept))], 3));
}

// Points of a wrong length under a valid accept or commit.

#[test]
fn short_points_with_the_accept() {
    let mut hook = changed(3, |_, r| match r {
        Reply::Accept { sig, mut points } if !points.is_empty() => {
            points[0].pop();
            Some(Reply::Accept { sig, points })
        }
        r => Some(r),
    });
    must(Drive::new(&[]).settle(3, &mut hook, &mut give));
}

#[test]
fn short_points_with_the_commit() {
    let mut hook = changed(3, |_, r| match r {
        Reply::Commit { sig, mut points } if !points.is_empty() => {
            points[0].pop();
            Some(Reply::Commit { sig, points })
        }
        r => Some(r),
    });
    must(Drive::new(&[]).settle(3, &mut hook, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_false_points_of_the_right_length() {
    must(plain(&[(3, Lie::FalsePoint(1))], 3));
    must(plain(&[(3, Lie::FalsePoint(2))], 3));
}

// Items that name another key than the hello's.

#[test]
fn items_under_another_key() {
    let pi = Drive::new(&[]).purpose.digest();
    let mut hook = changed(0, move |_, r| match r {
        Reply::Deal(mut d) => {
            for it in &mut d.items {
                it.key_hash[0] ^= 1;
            }
            d.resign(&secret(0), &ids(), &pi).unwrap();
            Some(Reply::Deal(d))
        }
        Reply::Forward(_) => None,
        r => Some(r),
    });
    must(Drive::new(&[]).settle(0, &mut hook, &mut give));
}

// Its twin is twin_false_deal_by_a_listed_dealer: false items under the right key.

// A signed hello whose ML-KEM keys fail the check of FIPS 203.

fn hello_with(keys_ok: bool) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let pi = Drive::new(&[]).purpose.digest();
    changed(3, move |_, r| match r {
        Reply::Hello(h) => {
            let mut h: Hello = h;
            if !keys_ok {
                for i in 0..3 {
                    h.keys[i] = vec![0xff; ext::EK_LEN];
                }
            }
            let mut bytes = Vec::new();
            h.put(&mut bytes);
            let body = &bytes[1..bytes.len() - ext::ID_SIG_LEN];
            h.sig = seeds::sign(&secret(3), &ids(), &pi, 3, b"hello", body).unwrap();
            Some(Reply::Hello(h))
        }
        _ => None,
    })
}

#[test]
fn a_hello_with_keys_that_fail_the_check() {
    must(Drive::new(&[]).settle(3, &mut hello_with(false), &mut give));
}

#[test]
fn twin_a_true_hello_then_silence() {
    must(Drive::new(&[]).settle(3, &mut hello_with(true), &mut give));
}

// A reply of another kind, or a proof of another length, at the proof.

#[test]
fn a_reply_of_another_kind_at_the_proof() {
    let mut hook = changed(2, |q, r| match q {
        Request::Prove { .. } => Some(Reply::Missing(Vec::new())),
        _ => Some(r),
    });
    must(Drive::new(&[]).settle(2, &mut hook, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_silent_at_the_proof() {
    must(plain(&[(2, Lie::SilentAt(Step::Prove))], 2));
}

fn signed_proof(short: bool) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let pi = Drive::new(&[]).purpose.digest();
    let (mut lambda, mut o1, mut ctx, mut bytes) = ([0u8; 64], Vec::new(), [0u8; 64], Vec::new());
    changed(2, move |q, r| {
        match q {
            Request::List { list, .. } => lambda = seeds::list_digest(&pi, list),
            Request::Commit { opened, .. } => o1 = opened.clone(),
            Request::Prove { opened, windows } => {
                let v0 = key::first_view(&seeds::first_digest(&pi, &lambda), 0);
                ctx = engine::gamma(&key::next_view(&key::next_view(&v0, &o1), opened), windows).0;
            }
            _ => {}
        }
        match r {
            Reply::Proof { mut proof, .. } => {
                if short {
                    proof.rounds.pop();
                    proof.rounds.pop();
                }
                bytes = Vec::new();
                proof.put(&mut bytes);
                Some(Reply::Proof { proof, tags: [[0; 32]; 4] })
            }
            Reply::ProofSig(_) => {
                let body = Code::new().fixed(&ctx).string(&bytes).bytes;
                Some(Reply::ProofSig(seeds::sign(&secret(2), &ids(), &pi, 2, b"proof", &body).unwrap()))
            }
            r => Some(r),
        }
    })
}

#[test]
fn a_signed_proof_of_another_length() {
    must(Drive::new(&[]).settle(2, &mut signed_proof(true), &mut give));
}

#[test]
fn twin_a_signed_proof_of_the_right_length() {
    must(Drive::new(&[]).settle(2, &mut signed_proof(false), &mut give));
}

// The dispute over key tags.

#[cfg(feature = "cheat")]
#[test]
fn a_false_hash_of_key_tags_then_silence() {
    let mut hook = changed(0, |q, r| match q {
        Request::Tags { .. } => None,
        _ => Some(r),
    });
    must(Drive::new(&[(0, Lie::FalseKeyTags)]).settle(0, &mut hook, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_false_key_tags_served_in_full() {
    must(plain(&[(0, Lie::FalseKeyTags)], 0));
}

fn tags_of_value(value: u32) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let mut twin = Drive::new(&[]);
    twin.run(&mut ask, &mut give);
    let k = Keys::decode(twin.stored[0].as_ref().unwrap()).unwrap();
    let (pair, kd) = (*k.pair, k.kd);
    let mut t = k.key_tags[1][2].clone();
    assert_eq!(t.len(), LASTING);
    t[0][0] = value;
    changed(0, move |_, r| match r {
        Reply::Final { sig, mut given } => {
            for g in &mut given {
                if g.full {
                    *g = key::give_one(&pair[g.to], &kd, 0, g.to, g.about, true, &t);
                }
            }
            Some(Reply::Final { sig, given })
        }
        Reply::Given(g) => Some(Reply::Given(key::give_one(&pair[g.to], &kd, 0, g.to, g.about, true, &t))),
        r => Some(r),
    })
}

#[test]
fn key_tags_out_of_range_under_a_valid_mac() {
    must(Drive::new(&[]).settle(0, &mut tags_of_value(8_380_417), &mut give));
}

#[test]
fn twin_false_key_tags_in_range_under_a_valid_mac() {
    must(Drive::new(&[]).settle(0, &mut tags_of_value(8_380_416), &mut give));
}

// One honest party late once, and one lie of the corrupt party.

#[cfg(feature = "cheat")]
const LATE_AND_LIE: [(Step, Lie); 14] = [
    (Step::Hello, Lie::Silent(Step::Commit)),
    (Step::Hello, Lie::FalsePoint(1)),
    (Step::Deal, Lie::FalseProof),
    (Step::Accept, Lie::Silent(Step::Accept)),
    (Step::Accept, Lie::FalseShare(2)),
    (Step::Commit, Lie::Silent(Step::Commit)),
    (Step::Commit, Lie::FalseEnds),
    (Step::Prove, Lie::FalseEndsTags),
    (Step::Prove, Lie::FalseOpening(3)),
    (Step::Ends, Lie::FalseEnds),
    (Step::Ends, Lie::Silent(Step::Cubes)),
    (Step::Cubes, Lie::FalseOpening(3)),
    (Step::Cubes, Lie::FalseOpening(4)),
    (Step::Key, Lie::Silent(Step::Key)),
];

fn sweep(plays: &[(Vec<(usize, Lie)>, usize)]) -> Vec<String> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                loop {
                    let k = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if k >= plays.len() {
                        return;
                    }
                    if let Err(e) = plain(&plays[k].0, plays[k].1) {
                        out.lock().unwrap().push((k, format!("{:?}: {e}", plays[k].0)));
                    }
                }
            });
        }
    });
    let mut v = out.into_inner().unwrap();
    v.sort();
    v.into_iter().map(|x| x.1).collect()
}

#[cfg(feature = "cheat")]
#[test]
fn one_late_party_and_one_lie() {
    let plays: Vec<_> = LATE_AND_LIE.iter().map(|&(s, l)| (vec![(3, Lie::Late(s)), (0, l)], 0)).collect();
    let bad = sweep(&plays);
    assert!(bad.is_empty(), "{} of {} plays end without a key:\n{}", bad.len(), plays.len(), bad.join("\n"));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_the_late_party_alone_and_the_lie_alone() {
    let mut plays: Vec<_> = LATE_AND_LIE.iter().map(|&(s, _)| (vec![(3, Lie::Late(s))], 0)).collect();
    plays.dedup();
    plays.extend(LATE_AND_LIE.iter().map(|&(_, l)| (vec![(0, l)], 0)));
    let bad = sweep(&plays);
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

fn no_macs_on_t() -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    changed(0, |q, r| match (q, r) {
        (Request::Key { .. }, Reply::Vector { values, .. }) => {
            Some(Reply::Vector { values, tags: [[0; 32]; 4] })
        }
        (_, r) => Some(r),
    })
}

#[cfg(feature = "cheat")]
#[test]
fn no_macs_on_t_beside_a_late_party() {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Commit))]);
    must(d.settle(0, &mut no_macs_on_t(), &mut give));
}

#[test]
fn twin_no_macs_on_t_with_nobody_late() {
    must(Drive::new(&[]).settle(0, &mut no_macs_on_t(), &mut give));
}

// Silence taken as proof.

fn complain_of_one(late: bool) -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let (mut complained, mut missed) = (false, !late);
    move |p, m, parties| match (p, bare(m)) {
        (0, Ok(Request::Ends { .. })) if !complained => {
            complained = true;
            Ok(named(p, m, Reply::Complain(vec![1])))
        }
        (1, Ok(Request::SignProof)) if !missed => {
            missed = true;
            Err(Abort::Link)
        }
        _ => parties[p].answer(m),
    }
}

/// Party 2 is late at the ends, so that the check waits and prover 1 is asked to sign its proof.
#[cfg(feature = "cheat")]
fn asked_to_sign(late: bool) {
    let mut d = Drive::new(&[(2, Lie::Late(Step::Ends))]);
    must(d.settle(0, &mut complain_of_one(late), &mut give));
    let first =
        d.log.iter().find(|x| x.0 == 1 && x.1 == Some(Request::SignProof)).expect("a request to sign");
    assert_eq!(first.2.is_none(), late);
}

#[cfg(feature = "cheat")]
#[test]
fn a_late_prover_is_not_named() {
    asked_to_sign(true);
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_prompt_prover_is_not_named() {
    asked_to_sign(false);
}

// One certificate for a purpose, and f + 1 lists.

/// Listed dealer 0 deals to parties 1 and 2 alone, and is silent once it has seen a certificate, so that the run
/// needs party 3, which gets the dealer's bytes by forwards.
fn deals_to_two() -> impl FnMut(usize, &[u8], &mut [Party]) -> Out {
    let (mut dealt, mut certified) = (false, false);
    move |p, m, parties| match (p, bare(m)) {
        (0, Ok(Request::Hellos(mut h))) if !dealt => {
            dealt = true;
            h.retain(|x| x.from != 3);
            let out = parties[0].answer(&Request::Hellos(h).encode())?;
            Ok(named(p, m, Reply::decode_named(&out)?.1))
        }
        (0, Ok(r)) => {
            certified = certified || matches!(r, Request::Commit { .. });
            if certified || matches!(r, Request::Hellos(_)) { Err(Abort::Link) } else { parties[0].answer(m) }
        }
        _ => parties[p].answer(m),
    }
}

/// Whether party 3 answered each request of the commit, in a run that ends well on one list with one mark.
fn one_mark(lies: &[(usize, Lie)]) -> Vec<bool> {
    let mut d = Drive::new(lies);
    must(d.settle(0, &mut deals_to_two(), &mut give));
    let marks: Vec<_> = (1..4).map(|i| d.parties[i].disk().mark()).collect();
    assert!(marks[0].is_some() && marks.iter().all(|m| *m == marks[0]), "{}", d.summary());
    assert_eq!(d.c.counts().lists, 1);
    let commits = d.log.iter().filter(|x| x.0 == 3 && matches!(x.1, Some(Request::Commit { .. })));
    commits.map(|x| x.2.is_some()).collect()
}

#[cfg(feature = "cheat")]
#[test]
fn the_honest_coordinator_does_not_split_the_marks() {
    assert_eq!(one_mark(&[(3, Lie::Late(Step::Commit))])[..2], [false, true]);
}

#[test]
fn twin_the_same_dealer_with_nobody_late() {
    assert_eq!(one_mark(&[]), [true]);
}

#[cfg(feature = "cheat")]
#[test]
fn a_late_hello_beside_a_false_dealer_costs_no_third_list() {
    must(plain(&[(0, Lie::Late(Step::Hello)), (1, Lie::FalseDeal(None))], 1));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_two_lists() {
    must(plain(&[(3, Lie::Late(Step::Hello)), (1, Lie::FalseDeal(None))], 1));
}

// Repair beside a corrupt dealer, after a lost seed, and after a lost delivery.

#[cfg(feature = "cheat")]
fn repair_beside(lies: &[Lie]) -> Result<(), String> {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask, &mut give);
    assert_eq!(d.c.status(), Status::Done);
    d.parties[3].honest();
    for &l in lies {
        d.parties[0].cheat(l);
    }
    d.settle(0, &mut ask, &mut give)
}

#[cfg(feature = "cheat")]
#[test]
fn repair_beside_a_false_deal() {
    must(repair_beside(&[Lie::FalseDeal(Some(3))]));
}

#[cfg(feature = "cheat")]
#[test]
fn repair_beside_a_false_forward() {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask, &mut give);
    d.parties[3].honest();
    d.parties[0].cheat(Lie::FalseForward);
    let mut hook = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)) {
        (0, Ok(Request::Hellos(_))) => Err(Abort::Link),
        _ => parties[p].answer(m),
    };
    must(d.settle(0, &mut hook, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_repair_beside_a_dealer_that_serves_nothing() {
    must(repair_beside(&[]));
    must(repair_beside(&[Lie::NoServe]));
}

#[cfg(feature = "cheat")]
fn lost_seed(from: Step) -> Result<(), String> {
    let mut d = Drive::new(&[(1, Lie::Silent(from))]);
    d.run(&mut ask, &mut give);
    assert_eq!(d.c.status(), Status::Done);
    d.parties[1] = common::named(Party::redraw(1, &d.purpose, &secret(1), 1, &[5; 32]).unwrap());
    d.settle(4, &mut ask, &mut give)
}

#[cfg(feature = "cheat")]
#[test]
fn repair_under_a_new_seed_after_a_dealing() {
    must(lost_seed(Step::Accept));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_repair_under_a_new_seed_with_no_dealing() {
    must(lost_seed(Step::Hello));
}

fn delivery_lost(lose: bool) -> Result<(), String> {
    let mut lost = !lose;
    let mut g = move |p: usize, m: &[u8], parties: &mut [Party]| {
        if p == 2 && !lost {
            lost = true;
            return Err(Abort::Link);
        }
        give(p, m, parties)
    };
    Drive::new(&[]).settle(4, &mut ask, &mut g)
}

#[test]
fn a_late_last_delivery_is_made_again() {
    must(delivery_lost(true));
}

#[test]
fn twin_the_last_delivery_arrives() {
    must(delivery_lost(false));
}

#[test]
fn a_finished_party_that_lost_its_writes_is_repaired() {
    let mut d = Drive::new(&[]);
    d.run(&mut ask, &mut give);
    let disk = d.parties[2].disk().encode();
    d.parties[2] = common::named(Party::after_loss(2, &d.purpose, &secret(2), &disk).unwrap());
    d.stored[2] = None;
    must(d.settle(4, &mut ask, &mut give));
}

#[cfg(feature = "cheat")]
#[test]
fn a_repaired_party_serves_a_later_repair() {
    // Party 3 missed the run and was repaired. The design makes it a holder like the others: it must forward.
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask, &mut give);
    d.parties[3].honest();
    must(d.settle(4, &mut ask, &mut give));
    let list = d.log.iter().find_map(|(_, r, _)| match r {
        Some(Request::List { list, .. }) => Some(list.clone()),
        _ => None,
    });
    let hello = d.log.iter().find_map(|(p, _, r)| match r {
        Some(Reply::Hello(h)) if *p == 1 => Some(h.clone()),
        _ => None,
    });
    let r = Request::Forward { list: list.unwrap(), hello: hello.unwrap() }.encode();
    assert!(d.parties[2].answer(&r).is_ok(), "a party of the run forwards");
    assert!(d.parties[3].answer(&r).is_ok(), "the repaired party forwards");
}

// Theorem 3: an opened key can be finished.

fn marked_then_asked(marked: bool) -> Out {
    let mut d = Drive::new(&[]);
    if marked {
        // A lying coordinator lists dealers 1 and 2 and shows the certificate to party 3 alone.
        let mut a = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)) {
            (0, Ok(Request::Hellos(_))) => Err(Abort::Link),
            (0..=2, Ok(Request::Commit { .. })) => Err(Abort::Link),
            _ => parties[p].answer(m),
        };
        d.until(&mut a, |r| matches!(r, Request::Commit { .. }));
        assert!(d.parties[3].disk().marked.is_some() && d.parties[1].disk().marked.is_none());
        d.new_coordinator();
    }
    // Then it runs the list of dealers 0 and 1 with parties 0, 1 and 2 up to the opening of the cubes.
    let mut b = |p: usize, m: &[u8], parties: &mut [Party]| match (p, bare(m)) {
        (3, Ok(Request::Commit { .. })) => Err(Abort::Link),
        _ => parties[p].answer(m),
    };
    d.until(&mut b, |r| matches!(r, Request::Cubes { .. }));
    assert!(d.parties[1].disk().committed.is_some() && d.parties[2].disk().committed.is_some());
    // Party 0 now falls silent, and the opening needs party 3, which accepted this list: it must make the cubes.
    let commit = d.log.iter().find_map(|(p, r, _)| match r {
        Some(x @ Request::Commit { .. }) if *p == 3 => Some(x.clone()),
        _ => None,
    });
    d.parties[3].answer(&commit.unwrap().encode())
}

#[test]
fn a_party_with_another_mark_takes_part_in_the_committed_list() {
    let r = marked_then_asked(true);
    assert!(r.is_ok(), "{:?}", r.err());
}

#[test]
fn twin_a_party_with_no_mark_takes_part() {
    assert!(marked_then_asked(false).is_ok());
}

#[cfg(feature = "cheat")]
fn takeover(silent: bool) -> Result<(), String> {
    let mut d = Drive::new(&[]);
    d.until(&mut ask, |r| matches!(r, Request::Key { .. }));
    d.new_coordinator();
    d.c = taking_over(&d.purpose, 1);
    if silent {
        d.parties[0].cheat(Lie::Silent(Step::Hello));
    }
    d.settle(0, &mut ask, &mut give)
}

#[cfg(feature = "cheat")]
#[test]
fn a_new_coordinator_after_the_key_was_seen() {
    must(takeover(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_a_new_coordinator_with_the_same_dealers() {
    must(takeover(false));
}

// A restart with the disk whole keeps the mark.

fn two_runs(restart: bool) -> (Option<Vec<u8>>, Option<Vec<u8>>) {
    let mut d = Drive::new(&[]);
    let mut a = |p: usize, m: &[u8], parties: &mut [Party]| {
        if p == 3 { Err(Abort::Link) } else { parties[p].answer(m) }
    };
    d.run(&mut a, &mut give);
    let first = d.stored[2].as_ref().map(|b| Keys::decode(b).unwrap().pk.clone());
    d.parties[0] = common::named(Party::new(0, &d.purpose, &secret(0), &[9; 32]).unwrap());
    if restart {
        d.parties[1] = Party::restore(1, &d.purpose, &secret(1), &d.parties[1].disk().encode()).unwrap();
        assert!(d.parties[1].disk().marked.is_some());
    }
    d.new_coordinator();
    d.stored = [None, None, None, None];
    let mut b = |p: usize, m: &[u8], parties: &mut [Party]| {
        if p == 2 { Err(Abort::Link) } else { parties[p].answer(m) }
    };
    d.run(&mut b, &mut give);
    (first, d.stored[3].as_ref().map(|b| Keys::decode(b).unwrap().pk.clone()))
}

#[test]
fn a_restart_with_the_disk_whole_gives_no_second_key() {
    let (one, two) = two_runs(true);
    assert!(one.is_some());
    assert!(two.is_none() || two == one, "parties 2 and 3 hold two public keys for one purpose");
}

#[test]
fn twin_with_no_restart_the_second_list_opens_no_key() {
    let (one, two) = two_runs(false);
    assert!(one.is_some() && two.is_none());
}

// Each lie that can act alone under the first coordinator with no late or repaired party, at each place.

#[cfg(feature = "cheat")]
#[test]
fn sweep_each_lie_at_each_place() {
    let steps = [
        Step::Hello,
        Step::Deal,
        Step::Accept,
        Step::Commit,
        Step::Prove,
        Step::Ends,
        Step::Cubes,
        Step::Key,
        Step::Final,
    ];
    let mut plays = Vec::new();
    for c in 0..4 {
        let mut lies = vec![
            Lie::FalseDeal(None),
            Lie::FalseDeal(Some((c + 1) % 4)),
            Lie::FalseComplaint,
            Lie::FalsePoint(1),
            Lie::FalsePoint(2),
            Lie::FalseShare(1),
            Lie::FalseShare(2),
            Lie::FalseProof,
            Lie::FalseProofTags,
            Lie::FalseEnds,
            Lie::FalseEndsTags,
            Lie::FalseOpening(3),
            Lie::FalseOpening(4),
            Lie::FalseKeyTags,
        ];
        for s in steps {
            lies.push(Lie::Silent(s));
            lies.push(Lie::SilentAt(s));
        }
        for l in lies {
            plays.push((vec![(c, l)], c));
        }
    }
    let bad = sweep(&plays);
    assert!(bad.is_empty(), "{} of {} plays fail:\n{}", bad.len(), plays.len(), bad.join("\n"));
}

// More plays.

fn after_hellos_served(count: u8) -> Result<(), String> {
    // An earlier coordinator showed count hellos of party 3, which then says another hello at the last draw.
    let mut d = Drive::new(&[]);
    let (pi, sigma) = (d.purpose.digest(), d.parties[3].disk().sigma);
    for draw in 0..count {
        let h = Hello::make(3, draw, &sigma, &secret(3), &ids(), &pi).unwrap();
        for p in 0..3 {
            d.parties[p].answer(&Request::Hellos(vec![h.clone()]).encode()).unwrap();
        }
    }
    d.parties[3] = common::named(Party::redraw(3, &d.purpose, &secret(3), 3, &[9; 32]).unwrap());
    d.settle(3, &mut ask, &mut give)
}

#[test]
fn a_fifth_hello_blocks_no_dealing() {
    must(after_hellos_served(4));
}

#[test]
fn twin_a_fourth_hello_is_served() {
    must(after_hellos_served(3));
}

#[cfg(feature = "cheat")]
#[test]
fn no_delivery_goes_to_nobody() {
    let mut d = Drive::new(&[(3, Lie::Late(Step::Commit)), (0, Lie::Silent(Step::Final))]);
    d.run(&mut no_macs_on_t(), &mut give);
    assert!(d.c.status() != Status::Deliver || !d.c.deliveries().is_empty(), "{}", d.summary());
}

#[cfg(feature = "cheat")]
fn list_after_the_end(show: bool) -> Result<(), String> {
    let mut d = Drive::new(&[(3, Lie::SilentAt(Step::Hello))]);
    d.run(&mut ask, &mut give);
    d.parties[3].honest();
    if show {
        let mut headers = Vec::new();
        let mut items = vec![Vec::new(); 4];
        for (_, _, r) in &d.log {
            if let Some(Reply::Deal(x)) = r {
                headers.push(x.header.clone());
                for it in &x.items {
                    items[it.to].push((x.header.clone(), it.clone()));
                }
            }
        }
        let list = vec![headers[1].clone(), headers[2].clone()];
        for p in 0..3 {
            let r = Request::List {
                list: list.clone(),
                deals: items[p].clone(),
                forwards: Vec::new(),
                windows: Vec::new(),
            };
            // A party that wrote the commits of its list shows them in answer to another one.
            let _ = d.parties[p].answer(&r.encode());
        }
    }
    d.settle(4, &mut ask, &mut give)
}

#[cfg(feature = "cheat")]
#[test]
fn another_list_shown_after_the_end_spoils_no_repair() {
    must(list_after_the_end(true));
}

#[cfg(feature = "cheat")]
#[test]
fn twin_no_list_after_the_end() {
    must(list_after_the_end(false));
}

#[cfg(feature = "cheat")]
#[test]
fn a_failed_check_costs_no_more_when_the_liar_is_listed() {
    let mut rounds = Vec::new();
    for c in [3, 0] {
        let mut d = Drive::new(&[(c, Lie::FalseProof)]);
        d.until(&mut ask, |r| matches!(r, Request::Cubes { .. }));
        rounds.push(d.rounds);
    }
    assert_eq!(rounds[0], rounds[1], "rounds to the cubes with an unlisted liar, then a listed one");
}

/// The step that a request asks for.
fn bare(m: &[u8]) -> Result<Request, Abort> {
    last_step(m).ok_or(Abort::Malformed)
}
