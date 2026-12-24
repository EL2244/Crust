//! Keys that all parties report and that do not sign, and stalls (specification, section 12), with three helpers and,
//! unless a play says otherwise, at 2 of 3. Key generation, hand-off and signing are real. Batches are dealt, but for
//! the plays on a lost helper. A signature counts if the stock verifiers take it. Each test holds a run with no change.
#[path = "support/mover.rs"]
mod mover;
#[path = "support/store.rs"]
mod store;
use attacks_gyre_helped::dealer::{Tape, round};
use attacks_gyre_helped::judge::report;
use attacks_gyre_helped::lock::{APPROVED, less};
use attacks_gyre_helped::world::{Keys, copy, hand_off, request};
use gyre_helped::extension::{Ext, F11};
use gyre_helped::field::{add, inverse, mul, neg};
use gyre_helped::hash::{bytes_of, digest, short};
use gyre_helped::image::image;
use gyre_helped::key::{HelperKey, M_VALUES, N1, N2, Public, V_LEN, inner, poly_of, vector};
use gyre_helped::keygen::{Committee, K_VALUES, SIGMA_VALUES, Step};
use gyre_helped::pack::{point, weights};
use gyre_helped::shows::apply;
use gyre_helped::sign::Signer;
use gyre_helped::wire::{Abort, Reader, Writer};
use mldsa::Poly;
use mldsa::ring::{intt, ntt, product};
use store::{
    DEAL, FINAL, Opened, Taken, changed, generate, generate_honest, links, nothing, party, prepare, run_name,
    shape_bytes, two_rounds,
};

fn setting_b() -> Committee {
    Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap()
}

/// Honest attempts of the set s. second(c) and third(attempt) are added to the last signer's messages of rounds 2 and
/// 3. It gives the challenge of each attempt that passes the test, and its end.
fn attempts(
    keys: &Keys,
    s: &[u32],
    count: usize,
    second: impl Fn(&Poly) -> Vec<u32>,
    third: impl Fn(&Opened) -> Vec<u32>,
) -> Vec<(Poly, Result<(), Abort>)> {
    let (public, mut batch) = (&keys.public, keys.dealt_batch("tests", count));
    let (mut senders, mut signers, mut out) = (keys.senders(&mut batch), keys.signers(), Vec::new());
    for g in 0..count {
        let request = request(&mut signers, g as u32, s, 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let mut o = two_rounds(public, &handed, 0, &mut signers, &second).unwrap();
        let (three, true) = o.session.claim_two(public, &o.psi, &o.psi2).unwrap() else { continue };
        let (mut replies, more) = (round(&mut signers, s, |p| p.round3(public, &three)).unwrap(), third(&o));
        let last = replies.last_mut().unwrap();
        *last = changed(last, |i, v| add(v, more.get(i).copied().unwrap_or(0)));
        let sig = o.session.finish(public, &replies);
        intt(&mut o.c_hat);
        out.push((o.c_hat, sig.map(|sig| harness::stock::assert_verifies(public.pk(), b"", APPROVED, &sig))));
    }
    out
}

fn counted(passes: &[(Poly, Result<(), Abort>)]) -> String {
    format!("{} of {} passes sign", passes.iter().filter(|p| p.1.is_ok()).count(), passes.len())
}

fn none(_: &Opened) -> Vec<u32> {
    Vec::new()
}

/// A change of the lock at place q of the set.
fn on_lock(q: usize, by: F11) -> Vec<u32> {
    [vec![0; M_VALUES + 11 * q], by.0.to_vec()].concat()
}

/// Corrupt helper 2 moves its last message to the holders, under true MACs. The shares of all holders move by shift,
/// or with alone set those of holder 1 alone, whose points of the helper's masks are sent.
fn shifted(c: Committee, shift: &[u32], alone: bool) -> Keys {
    let by = inverse(weights(&[1, 2, 3], &[0])[0][2]);
    let change = |p: usize, taken: &Taken, reply: Vec<u8>| {
        if p != 2 || reply.first() != Some(&FINAL) {
            return reply;
        }
        let (mut r, mut w, name) = (Reader::new(&reply), Writer::new(), run_name(&c));
        let (head, rho) = (r.bytes(1 + 32 * 3).unwrap(), r.short().unwrap());
        let (t, dg, mut points) = (r.values(N2).unwrap(), r.digest().unwrap(), r.values(c.handed()).unwrap());
        let moves =
            |list: &mut [u32]| (0..shift.len()).for_each(|v| list[v] = add(list[v], mul(by, shift[v])));
        if !alone {
            moves(&mut points);
        }
        let public = Public::new(&rho, &t, &[0; 64], c.shape()).unwrap();
        let kid = digest(b"gyre-helped/kid", &[&name, &dg, &shape_bytes(&c), public.pk()]);
        w.bytes(&[head, &rho].concat());
        w.values(&t);
        w.bytes(&dg);
        w.values(&points);
        for j in 3..c.parties() {
            let (mut masks, _) = (r.list(1 << 20).unwrap(), r.short().unwrap());
            if alone && j == 4 {
                moves(&mut masks);
            }
            let body =
                [image(&public), rho.to_vec(), bytes_of(&t), bytes_of(&points), bytes_of(&masks)].concat();
            let [from, to, stage] = [2, j as u32, 3].map(u32::to_le_bytes);
            let pair = links(&c, 2, taken).lasting[j];
            w.values(&masks);
            w.bytes(&short(b"gyre-helped/seal", &[&pair, &name, &from, &to, &stage, &kid, &body]));
        }
        w.finish()
    };
    generate(&c, |_, _, m| vec![m], change).keys().expect("all parties are done")
}

/// What a shift of s1 adds in round 2, with the other sign: 8 c shift and 16 c A shift.
fn unshift(keys: &Keys, shift: &[u32]) -> impl Fn(&Poly) -> Vec<u32> {
    let both: Vec<u32> = shift.iter().map(|&v| mul(8, v)).collect();
    let both = [both, apply(&keys.public.stock().a, shift).iter().map(|&v| mul(16, v)).collect()].concat();
    move |c_hat| {
        let one = |i: usize| {
            let mut p = poly_of(&both, i);
            ntt(&mut p);
            p = product(c_hat, &p);
            intt(&mut p);
            p.map(neg)
        };
        (0..11).flat_map(one).collect()
    }
}

#[test]
fn a_helper_shifts_the_shares_of_s1() {
    let shift = Tape::new("shift", 0).values(N1);
    let keys = shifted(setting_b(), &shift, false);
    let back = unshift(&keys, &shift);
    report("s1 shifted", &counted(&attempts(&keys, &[0, 1], 40, nothing, none)), "0 of 8 passes sign");
    report(
        "s1 shifted, taken back in round 2",
        &counted(&attempts(&keys, &[0, 1], 40, back, none)),
        "5 of 5 passes sign",
    );
    let alone = shifted(setting_b(), &shift, true);
    for (s, expected) in [([0, 1], "0 of 8 passes sign"), ([0, 2], "5 of 5 passes sign")] {
        let passes = attempts(&alone, &s, 40, nothing, none);
        report(&format!("share of holder 1 alone shifted, set {s:?}"), &counted(&passes), expected);
    }
    let passes = attempts(&shifted(setting_b(), &[], false), &[0, 1], 40, nothing, none);
    report("no shift", &counted(&passes), "5 of 5 passes sign");
}

/// The shift of sigma_1 whose product with the transform of c holds the first k coefficients of c.
fn sparse(k: usize) -> Vec<F11> {
    let slot = |p: usize| {
        let mut unit: Poly = std::array::from_fn(|n| u32::from(n == p));
        intt(&mut unit);
        Ext(std::array::from_fn(|r| if r < k { unit[r] } else { 0 }))
    };
    (0..256).map(slot).collect()
}

#[test]
fn a_helper_shifts_the_shares_of_sigma() {
    let keys = |d: &[F11]| {
        shifted(
            setting_b(),
            &[vec![0; N1 + SIGMA_VALUES], d.iter().flat_map(|e| e.0).collect()].concat(),
            false,
        )
    };
    // A pass signs exactly if these coefficients of c are zero. The chance of this is computed.
    let play = |k: usize| {
        let passes = attempts(&keys(&sparse(k)), &[0, 1], 400, nothing, none);
        assert!(passes.iter().all(|(c, end)| end.is_ok() == c[..k].iter().all(|&v| v == 0)));
        let chance: f64 = (0..k).map(|i| (207 - i) as f64 / (256 - i) as f64).product();
        format!("{}, at a chance of {chance:.3} each", counted(&passes))
    };
    report(
        "shift that reads one coefficient of c, 400 attempts",
        &play(1),
        "57 of 72 passes sign, at a chance of 0.809 each",
    );
    report(
        "shift that reads eleven coefficients of c, 400 attempts",
        &play(11),
        "3 of 72 passes sign, at a chance of 0.092 each",
    );
    report("no shift, 400 attempts", &play(0), "72 of 72 passes sign, at a chance of 1.000 each");
    let mut tape = Tape::new("dense", 0);
    let dense: Vec<F11> = (0..256).map(|_| tape.ext()).collect();
    let back =
        |o: &Opened| on_lock(1, (0..256).fold(F11::ZERO, |s, p| s.plus_scaled(dense[p], neg(o.c_hat[p]))));
    let keys = keys(&dense);
    report("dense shift", &counted(&attempts(&keys, &[0, 1], 40, nothing, none)), "0 of 5 passes sign");
    report(
        "dense shift, taken back in round 3",
        &counted(&attempts(&keys, &[0, 1], 40, nothing, back)),
        "5 of 5 passes sign",
    );
    report(
        "dense shift, a set without holder 1",
        &counted(&attempts(&keys, &[0, 2], 40, nothing, none)),
        "5 of 5 passes sign",
    );
}

/// A move of a lock key.
fn delta() -> Vec<u32> {
    Tape::new("move", 0).values(K_VALUES)
}

/// The dealing of party p with e(x) delta added to both forms of K at each helper that gets its points sent. The
/// line e is 1 at the lane and 0 at the given helper.
fn moved(dealing: &[u8], zero_at: usize) -> Vec<u8> {
    let (mut r, mut w, delta) = (Reader::new(&dealing[1..]), Writer::new(), delta());
    let parties = r.number(64).unwrap();
    w.bytes(&dealing[..1]);
    w.number(parties);
    for b in 0..parties {
        let (mut list, e) = (r.list(1 << 20).unwrap(), weights(&[0, point(zero_at)], &[point(b)])[0][0]);
        (0..list.len().min(2 * K_VALUES)).for_each(|v| list[v] = add(list[v], mul(e, delta[v / 2])));
        w.values(&list);
    }
    w.finish()
}

/// What takes the move back from the locks at the given places of the set: <delta, P(c) - V>, from public values.
fn back<'a>(keys: &'a Keys, places: usize) -> impl Fn(&Opened) -> Vec<u32> + 'a {
    let delta: Vec<F11> = (0..V_LEN).map(|p| F11::at(&delta(), 11 * p)).collect();
    move |o| {
        let gap = less(&keys.public.public_part(&o.c_hat), &vector(&o.e, &o.psi, &o.psi2));
        [vec![0; M_VALUES], inner(&delta, &gap).0.repeat(places)].concat()
    }
}

// At 3 of 4 the coordinator alone moves K_0, K_2 and K_3 on the wire. If corrupt holder 1 is among the shared holders
// of each test, the specified tests run on the three sets that hold it, and it takes the moves back in its message.
#[test]
fn the_coordinator_moves_lock_keys_and_a_holder_keeps_a_veto() {
    let c = Committee::setting_b(4, 3, 3, 1, 1, 1).unwrap();
    let change = |p: usize, _: &Taken, reply: Vec<u8>| match p {
        3 | 5 | 6 if reply.first() == Some(&DEAL) => moved(&reply, c.seeds(p)[0]),
        _ => reply,
    };
    let keys = generate(&c, |_, _, m| vec![m], change).keys().expect("all parties are done");
    for s in [[0, 2, 1], [0, 3, 1], [2, 3, 1]] {
        let (with, without) =
            (attempts(&keys, &s, 40, nothing, back(&keys, 2)), attempts(&keys, &s, 40, nothing, none));
        let outcome = format!("taken back, {}; not taken back, {}", counted(&with), counted(&without));
        report(
            &format!("three keys moved, set {s:?}"),
            &outcome,
            "taken back, 5 of 5 passes sign; not taken back, 0 of 5 passes sign",
        );
    }
    let passes = attempts(&keys, &[0, 2, 3], 40, nothing, none);
    report("three keys moved, set [0, 2, 3]", &counted(&passes), "0 of 5 passes sign");
    let passes = attempts(&generate_honest(&c).keys().unwrap(), &[0, 2, 3], 40, nothing, none);
    report("no move, set [0, 2, 3]", &counted(&passes), "5 of 5 passes sign");
}

// The same for a shift of all shares of s1 by helper 2, which holder 1 knows and takes back in round 2.
#[test]
fn a_helper_shifts_the_shares_and_a_holder_keeps_a_veto() {
    let shift = Tape::new("shift", 0).values(N1);
    let keys = shifted(Committee::setting_b(4, 3, 3, 1, 1, 1).unwrap(), &shift, false);
    for s in [[0, 2, 1], [0, 3, 1], [2, 3, 1]] {
        let passes = attempts(&keys, &s, 40, unshift(&keys, &shift), none);
        report(&format!("s1 shifted, taken back, set {s:?}"), &counted(&passes), "5 of 5 passes sign");
    }
    let passes = attempts(&keys, &[0, 2, 3], 40, nothing, none);
    report("s1 shifted, set [0, 2, 3]", &counted(&passes), "0 of 7 passes sign");
}

// Party 0 keeps its own point and seeds party 1. The coordinator moves the points of party 2, and party 1 moves its own
// if it is corrupt.
#[test]
fn a_move_in_setting_a_with_a_seeded_helper() {
    let c = Committee::setting_a(3, 2, 1, 1).unwrap();
    let play = |corrupt: bool| {
        let by: Vec<u32> = delta().iter().map(|&v| neg(v)).collect();
        let mut mover = mover::Mover::new(c, by);
        let change = |p: usize, taken: &Taken, reply: Vec<u8>| match p {
            0 if reply.first() == Some(&DEAL) => moved(&reply, 0),
            1 if corrupt => mover.reply(taken, reply),
            _ => reply,
        };
        let mut run = generate(&c, |_, _, m| vec![m], change);
        if run.parties[0].step() != Step::Done {
            return format!("key generation is refused at {:?}", run.refused.unwrap());
        }
        let (holder, helper) = mover.keys.unwrap();
        let [a, _, b] = &mut run.parties[..] else { unreachable!() };
        let holders = vec![a.holder_key().unwrap(), holder, b.holder_key().unwrap()];
        let helpers = vec![a.helper_key().unwrap(), helper, b.helper_key().unwrap()];
        let keys = Keys { public: a.take_public().unwrap(), holders, helpers };
        let plain = |s| counted(&attempts(&keys, s, 40, nothing, none));
        let taken_back = counted(&attempts(&keys, &[0, 2], 40, nothing, back(&keys, 1)));
        format!("set [0, 2], {}; taken back, {taken_back}; set [1, 2], {}", plain(&[0, 2]), plain(&[1, 2]))
    };
    report(
        "K_0 moved with party 1",
        &play(true),
        "set [0, 2], 0 of 12 passes sign; taken back, 12 of 12 passes sign; set [1, 2], 12 of 12 passes sign",
    );
    report("K_0 moved with party 1 honest", &play(false), "key generation is refused at (Form, Fit)");
    let passes = attempts(&generate_honest(&c).keys().unwrap(), &[0, 2], 40, nothing, none);
    report("no move, set [0, 2]", &counted(&passes), "12 of 12 passes sign");
}

/// What befalls party 1 before the true last message reaches it.
#[derive(Clone, Copy, PartialEq)]
enum Before {
    Nothing,
    /// The message of the round before arrives again.
    Repeat,
    /// The last message arrives with one false byte.
    FalseByte,
    /// The process starts anew. Its fresh seed was wiped, so it draws another, and then takes the recorded messages.
    Restart,
}

/// The keys that are left, and the end of a real batch. Where a helper has no key, or is silent, the coordinator has no
/// reply to relay and can only let a stranger with other pair keys stand in.
fn last_step(c: Committee, event: Before) -> String {
    let (mut before, mut held_back) = (Vec::new(), Vec::new());
    let deliver = |p: usize, step: Step, m: Vec<u8>| match (p, step, event) {
        (1, Step::Final, Before::Repeat) => vec![before.clone(), m],
        (1, Step::Final, Before::FalseByte) => vec![[&m[..m.len() - 1], &[!m[m.len() - 1]]].concat(), m],
        (1, Step::Final, Before::Restart) => {
            held_back = m;
            Vec::new()
        }
        (1, ..) => {
            before.clone_from(&m);
            vec![m]
        }
        _ => vec![m],
    };
    let mut run = generate(&c, deliver, |_, _, r| r);
    if event == Before::Restart {
        run.parties[1] = party(&c, 1, &[9; 32]);
        for message in run.taken[1].iter().map(|t| &t.1).chain([&held_back]) {
            let _ = run.parties[1].round(message);
        }
    }
    let public = run.parties[0].take_public().unwrap();
    let stranger = || {
        HelperKey::from_parts(&public, 1, vec![vec![F11::ZERO; V_LEN]; 3], vec![[7; 32]; 3], vec![[7; 32]; 3])
    };
    let held: Vec<_> = (0..3).map(|a| run.parties[a].helper_key()).collect();
    let count = held.iter().flatten().count();
    let helpers: Vec<HelperKey> = held.into_iter().map(|k| k.or_else(stranger).unwrap()).collect();
    let holders: Vec<_> = run.parties.iter_mut().filter_map(|p| p.holder_key()).collect();
    let reports = holders.len();
    // The set {0, 2} signs, so a holder that has lost its key leaves a place that is not read.
    let copy = |j: usize| Signer::new(copy(&public, &holders[j.min(reports - 1)]));
    let mut signers: Vec<Signer> = (0..3).map(copy).collect();
    let end = prepare((&helpers, &[&public; 3]), (&mut signers, &public), &[0, 2], [1; 32]);
    let end = end.map_or_else(|why| why, |_| "handed off".into());
    format!("{reports} holders report the key, {count} of 3 helpers hold theirs, a batch is {end}")
}

#[test]
fn a_helper_loses_its_key_at_the_last_step() {
    let lost =
        |n| format!("{n} holders report the key, 2 of 3 helpers hold theirs, a batch is refused (Echo)");
    let whole = "3 holders report the key, 3 of 3 helpers hold theirs, a batch is handed off";
    report("setting B, a repeated delivery", &last_step(setting_b(), Before::Repeat), &lost(3));
    report("setting B, one false byte", &last_step(setting_b(), Before::FalseByte), &lost(3));
    report("setting B, a restart", &last_step(setting_b(), Before::Restart), &lost(3));
    report("setting B, no change", &last_step(setting_b(), Before::Nothing), whole);
    let setting_a = Committee::setting_a(3, 2, 1, 1).unwrap();
    report("setting A, one false byte", &last_step(setting_a, Before::FalseByte), &lost(2));
    report("setting A, no change", &last_step(setting_a, Before::Nothing), whole);
}

// The attempts end alike whichever signer cheats.
#[test]
fn a_signer_spoils_attempts() {
    let keys = generate_honest(&setting_b()).keys().unwrap();
    let ends = |passes: Vec<(Poly, Result<(), Abort>)>| {
        assert!(passes.iter().all(|p| p.1 == passes[0].1));
        format!("{}, each ends with {:?}", counted(&passes), passes[0].1)
    };
    for s in [[1, 0], [0, 1]] {
        let (value, lock) = (|_: &Poly| vec![1], |_: &Opened| on_lock(0, F11::of(1)));
        let spoiled = "0 of 5 passes sign, each ends with Err(Signature)";
        let two = ends(attempts(&keys, &s, 40, value, none));
        report(&format!("signer {} moves a value in round 2", s[1]), &two, spoiled);
        let three = ends(attempts(&keys, &s, 40, nothing, lock));
        report(&format!("signer {} moves a lock in round 3", s[1]), &three, spoiled);
    }
    let honest = ends(attempts(&keys, &[0, 1], 40, nothing, none));
    report("no change", &honest, "5 of 5 passes sign, each ends with Ok(())");
}
