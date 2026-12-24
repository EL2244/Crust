//! The refusals of the signers' exchange (Algorithm 7), each met on its own: a corrupt signer sends a changed body
//! under a good pad and MAC, and the test names the body that the honest signer refuses and its abort. The twin of
//! each case is the same run with no change, which must pass.
#[path = "common/plain.rs"]
mod plain;

use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use nunatak::{Abort, engine, hash};
use plain::{Batch, Body, N1, N2, OPENINGS, Side, plan, reseal, start};
use std::sync::{Arc, Mutex};

#[global_allocator]
static WATCH: Watch = Watch;

/// The bodies of an honest run: E1's first is body 0 and E2's body 1. Body 30 holds E1's last two halves and body
/// 31 E2's last half and first coin. Bodies 32 to 40 hold a coin and a level each, body 41 E2's last level and its
/// end, and body 42 E1's end.
const BODIES: usize = 43;

/// The batch of a test and its honest bodies, in the layout above.
fn batch(label: &'static str) -> (Batch, Vec<Body>) {
    let batch = Batch::new(Seeds::Fixed(label));
    let honest = batch.honest();
    assert_eq!(honest.len(), BODIES);
    assert!(honest[30].halves.len() == 2 && honest[31].halves.len() == 1 && honest[31].coin.is_some());
    assert!(honest[41].level.is_some() && honest[41].end.is_some() && honest[42].end.is_some());
    (batch, honest)
}

/// Where a run stops when its sender, the corrupt signer, puts body in place of body k.
fn stop(batch: &Batch, k: usize, body: &Body) -> Option<(usize, Abort)> {
    batch
        .run(Some(k % 2), |at, plain| {
            if at == k {
                *plain = body.bytes()
            }
        })
        .stop
}

/// A false half at each opening by the signer at place liar. If agree holds, the liar goes on from the value that
/// the honest signer opened, so that one relation alone is false; otherwise it goes on from its true half.
fn false_halves(label: &'static str, liar: usize, agree: bool) {
    let (batch, honest) = batch(label);
    for opening in 0..OPENINGS {
        let run = batch.run(Some(liar), |k, plain| {
            let first = honest[k].opening;
            if (k % 2 == liar || agree) && (first..first + honest[k].halves.len()).contains(&opening) {
                let mut body = Body::read(plain, first);
                body.halves[opening - first][29] ^= 2;
                *plain = body.bytes();
            }
        });
        // The honest signer tests the liar's proof on the body that holds its last level.
        assert_eq!(run.stop, Some((40 + liar, Abort::Proof)), "opening {opening}");
        assert!(!run.sides[1 - liar].finished(), "opening {opening}");
    }
    assert!(batch.run(Some(liar), |_, _| {}).passed(), "the twin passes");
}

#[test]
fn e2_refuses_a_false_half_of_e1_at_each_opening_beside_a_twin() {
    false_halves("exchange-half", 0, false);
}

#[test]
fn e1_refuses_a_false_half_of_e2_at_each_opening_beside_a_twin() {
    false_halves("exchange-half", 1, false);
}

#[test]
fn e2_refuses_one_false_relation_of_e1_at_each_opening_beside_a_twin() {
    false_halves("exchange-relation", 0, true);
}

#[test]
fn e1_refuses_one_false_relation_of_e2_at_each_opening_beside_a_twin() {
    false_halves("exchange-relation", 1, true);
}

#[test]
fn a_first_flag_out_of_place_is_malformed_beside_a_twin() {
    let (batch, honest) = batch("exchange-flag");
    for k in [0, 1] {
        let without = Body { swap: None, ..honest[k].clone() };
        assert_eq!(stop(&batch, k, &without), Some((k, Abort::Malformed)), "body {k} with no pair");
        let again = Body { swap: honest[k].swap.clone(), ..honest[k + 2].clone() };
        assert_eq!(stop(&batch, k + 2, &again), Some((k + 2, Abort::Malformed)), "a second pair");
    }
}

#[test]
fn a_byte_left_over_is_malformed_beside_a_twin() {
    let (batch, _) = batch("exchange-over");
    for k in [0, 1, 2, 31, 40] {
        let run = batch.run(Some(k % 2), |at, plain| {
            if at == k {
                plain.push(0)
            }
        });
        assert_eq!(run.stop, Some((k, Abort::Malformed)), "body {k}");
    }
}

#[test]
fn a_half_after_the_last_opening_is_malformed_beside_a_twin() {
    let (batch, honest) = batch("exchange-after");
    for k in [30, 31, 32, 33] {
        let mut body = honest[k].clone();
        body.halves.push(vec![0; 384]);
        assert_eq!(stop(&batch, k, &body), Some((k, Abort::Malformed)), "body {k}");
    }
}

#[test]
fn each_signer_refuses_another_last_point_or_a_false_pair_of_the_dealers_proof_beside_a_twin() {
    let (batch, honest) = batch("exchange-swap");
    // The last point, and the two values of the pair.
    for k in [0, 1] {
        for byte in [5, 32 + 5, 64 + 5] {
            let mut body = honest[k].clone();
            body.swap.as_mut().unwrap()[byte] ^= 1;
            assert_eq!(stop(&batch, k, &body), Some((k, Abort::Proof)), "body {k}, byte {byte}");
        }
    }
}

#[test]
fn a_coin_out_of_order_is_refused_beside_a_twin() {
    let (batch, honest) = batch("exchange-coins");
    // The true first coin with its tag, one half before the receiver's last.
    let early = Body { coin: honest[31].coin.clone(), ..honest[29].clone() };
    assert_eq!(stop(&batch, 29, &early), Some((29, Abort::Order)));
    let early =
        Body { coin: honest[32].coin.clone(), halves: honest[30].halves[..1].to_vec(), ..honest[30].clone() };
    assert_eq!(stop(&batch, 30, &early), Some((30, Abort::Order)));
    // A sixth coin.
    for k in [41, 42] {
        let sixth = Body { coin: honest[k - 2].coin.clone(), ..honest[k].clone() };
        assert_eq!(stop(&batch, k, &sixth), Some((k, Abort::Order)), "body {k}");
    }
}

#[test]
fn a_level_out_of_order_is_refused_beside_a_twin() {
    let (batch, honest) = batch("exchange-levels");
    // The true first level in the body that ends the receiver's openings, before the receiver has shown its coin.
    for k in [30, 31] {
        let early = Body { level: honest[k + 2].level.clone(), ..honest[k].clone() };
        assert_eq!(stop(&batch, k, &early), Some((k, Abort::Order)), "body {k}");
    }
    let sixth = Body { level: honest[40].level.clone(), ..honest[42].clone() };
    assert_eq!(stop(&batch, 42, &sixth), Some((42, Abort::Order)));
}

#[test]
fn a_false_or_second_end_is_refused_beside_a_twin() {
    let (batch, honest) = batch("exchange-end");
    for k in [41, 42] {
        let false_end = Body { end: Some(vec![1; 32]), ..honest[k].clone() };
        assert_eq!(stop(&batch, k, &false_end), Some((k, Abort::Mac)), "body {k}");
    }
    // A good end in an earlier body, and then the end in its place.
    for (early, k) in [(39, 41), (38, 42)] {
        let first = Body { end: Some(vec![0; 32]), ..honest[early].clone() };
        assert_eq!(stop(&batch, early, &first), Some((k, Abort::Mac)), "body {k}");
    }
    // The twin of the second end: the early end alone is taken.
    let run = batch.run(Some(1), |k, plain| match k {
        39 => *plain = Body { end: Some(vec![0; 32]), ..honest[39].clone() }.bytes(),
        41 => *plain = Body { end: None, ..honest[41].clone() }.bytes(),
        _ => {}
    });
    assert!(run.passed());
}

#[test]
fn a_signer_shows_no_coin_before_it_holds_what_the_coin_follows_beside_a_twin() {
    let (batch, honest) = batch("exchange-gate");
    let reply = |k: usize, body: &Body| {
        let run = batch.run(Some(k % 2), |at, plain| {
            if at == k {
                *plain = body.bytes()
            }
        });
        Body::read(&run.log[k + 1], honest[k + 1].opening)
    };
    // Levels 1 to 4 of E1 lie in bodies 32 to 38, and those of E2 in bodies 33 to 39.
    for k in 32..40 {
        let next = reply(k, &Body { level: None, ..honest[k].clone() });
        assert!(next.coin.is_none() && next.level == honest[k + 1].level, "level withheld in body {k}");
        assert!(honest[k + 1].coin.is_some(), "the twin shows the coin after body {k}");
    }
    // The seed of the weights waits for the last half.
    let next = reply(30, &Body { halves: honest[30].halves[..1].to_vec(), ..honest[30].clone() });
    assert!(next.coin.is_none() && next.halves == honest[31].halves);
}

#[test]
fn an_empty_body_is_malformed_beside_a_twin() {
    let (batch, _) = batch("exchange-empty");
    for k in [2, 3, 32, 33, 41, 42] {
        assert_eq!(stop(&batch, k, &Body::default()), Some((k, Abort::Malformed)), "body {k}");
    }
}

#[test]
fn a_body_that_leaves_an_unfinished_signer_nothing_to_send_is_refused_beside_a_twin() {
    let (batch, honest) = batch("exchange-stall");
    // E1 gets its first coin but not the last half; E2 gets the last level but not its last coin.
    let stalled = Body { halves: Vec::new(), ..honest[31].clone() };
    assert_eq!(stop(&batch, 31, &stalled), Some((31, Abort::Order)));
    let stalled = Body { coin: None, ..honest[40].clone() };
    assert_eq!(stop(&batch, 40, &stalled), Some((40, Abort::Order)));
}

#[test]
fn a_signer_that_has_refused_a_body_takes_no_other_and_prepares_nothing_beside_twins() {
    let (batch, _) = batch("exchange-failed");
    for broken in [true, false] {
        let (mut sides, first) = start(&batch.all, &batch.parts);
        let reply = sides[1].take(&first).unwrap().unwrap();
        let framed = sides[0].frame(&reply);
        let signer = sides[0].signer.as_mut().unwrap();
        if broken {
            let mut changed = framed.clone();
            changed[7] ^= 1;
            assert_eq!(signer.exchange(&changed).err(), Some(Abort::Mac));
        }
        assert_eq!(signer.exchange(&framed).err(), broken.then_some(Abort::Order));
    }
    for broken in [true, false] {
        let [one, _] = batch.run(None, |_, _| {}).sides;
        let mut signer = one.signer.unwrap();
        if broken {
            assert_eq!(signer.exchange(&[0; 40]).err(), Some(Abort::Mac));
        }
        assert_eq!(signer.finished(), !broken);
        assert_eq!(signer.prepared().err(), broken.then_some(Abort::Order));
    }
}

/// E2 on a first message of this part from the dealer and this body of E1.
fn open_second(batch: &Batch, part: &[u8], body: &[u8]) -> Option<Abort> {
    let message = [&(part.len() as u32).to_le_bytes()[..], part, body].concat();
    engine::open_second(&batch.all[plan().roles.second].keys(), plan(), &N1, &N2, Vec::new(), &message).err()
}

#[test]
fn e2_refuses_a_forged_first_body_before_it_works_on_the_dealers_proof_beside_a_twin() {
    let (batch, _) = batch("exchange-order");
    let (mut sides, first) = start(&batch.all, &batch.parts);
    let good = sides[1].frame(&first);
    let mut bad = good.clone();
    bad[9] ^= 1;
    // Processor time of this thread, which the load on the machine leaves nearly alone. The hashes take about a
    // thirtieth of the time of the whole step.
    let time = |body: &[u8], abort: Option<Abort>| {
        let mut meter = Meter::new(2);
        meter.begin(Phase::Offline);
        assert_eq!(meter.coordinator(|| open_second(&batch, &batch.parts.1, body)), abort);
        meter.of(Phase::Offline).coordinator_cpu
    };
    let (refused, taken) = (time(&bad, Some(Abort::Mac)), time(&good, None));
    assert!(5.0 * refused < taken, "{refused} s to refuse, {taken} s to take");
}

/// A change to the plain bytes of a part, by the place of its signing tags.
type Edit = fn(&mut Vec<u8>, usize);

#[test]
fn each_signer_refuses_signing_tags_of_another_form_at_the_dealers_part_beside_twins() {
    let (batch, _) = batch("exchange-tags");
    let (roles, e1) = (plan().roles, &batch.all[plan().roles.first]);
    let rq = engine::request(&e1.tr, &plan(), &N1, &N2);
    let (mut sides, first) = start(&batch.all, &batch.parts);
    let body = sides[1].frame(&first);
    /// Writes a value of three bytes.
    fn set(plain: &mut [u8], at: usize, value: u32) {
        plain[at..at + 3].copy_from_slice(&value.to_le_bytes()[..3]);
    }
    const Q: u32 = 8380417;
    // 256 key tags of 27 bytes, and then for each of two attempts 32 bytes and two tags of 27.
    const SECOND: usize = 256 * 27 + 86;
    let cases: [(Edit, bool); 10] = [
        (|_, _| {}, true),
        (|p, _| p.truncate(p.len() - 1), false),
        (|p, _| p.push(0), false),
        (|p, at| set(p, at, Q), false),
        (|p, at| set(p, at, Q - 1), true),
        (|p, at| set(p, at + 256 * 27 - 3, Q), false),
        (|p, at| set(p, at + SECOND + 32, Q), false),
        (|p, at| set(p, at + SECOND + 83, 0xff_ffff), false),
        (|p, at| set(p, at + SECOND + 83, Q - 1), true),
        (|p, at| p[at + SECOND..at + SECOND + 32].fill(0xff), true),
    ];
    for (i, (edit, taken)) in cases.into_iter().enumerate() {
        let want = (!taken).then_some(Abort::Malformed);
        let change = |plain: &mut Vec<u8>| edit(plain, plain.len() - SECOND - 86);
        let one = reseal(&e1.pair[roles.a()], &hash::sid(&rq), &batch.parts.0, change);
        let got = engine::open_first(&e1.keys(), &rq, Vec::new(), &one, &batch.parts.1).err();
        assert_eq!(got, want, "E1, case {i}");
        let two = reseal(&batch.all[roles.second].pair[roles.b()], &hash::sid(&rq), &batch.parts.1, change);
        assert_eq!(open_second(&batch, &two, &body), want, "E2, case {i}");
    }
}

/// What a signer prepared: the roundings and the masked commitments.
type Values = (Vec<Vec<u8>>, Vec<Vec<u8>>);

/// The batch of each set of seeds with the values of its honest run, made once.
fn kept(seeds: Seeds) -> Arc<(Batch, Values)> {
    static KEPT: Mutex<Vec<Arc<(Batch, Values)>>> = Mutex::new(Vec::new());
    let tr: [u8; 64] = seeds.get("tr", 0, 0);
    let mut kept = KEPT.lock().unwrap();
    if let Some(found) = kept.iter().find(|k| k.0.all[0].tr == tr) {
        return found.clone();
    }
    let batch = Batch::new(seeds);
    let [one, _] = batch.run(None, |_, _| {}).sides;
    let prepared = one.signer.unwrap().prepared().unwrap();
    kept.push(Arc::new((batch, (prepared.rounding.clone(), prepared.masked.clone()))));
    kept[kept.len() - 1].clone()
}

fn silence<T>(mut replies: Vec<Result<T, Silence<Abort>>>) -> Result<T, Abort> {
    replies.remove(0).map_err(|e| if let Silence::Aborted(a) = e { a } else { Abort::Order })
}

/// The plain bodies through the meter. The sender of a changed body counts as corrupt from then on.
fn carry(meter: &mut Meter, sides: &mut [Side; 2], first: Vec<u8>) -> Result<(), Abort> {
    let mut body = first;
    loop {
        if !sides[0].signer.as_ref().unwrap().awaits_reply() {
            return silence(meter.deliver(&[1], sides, To::All(&body), |_, s, m| s.take(m).map(|_| ())));
        }
        let answer = |_: usize, s: &mut Side, m: &[u8]| s.take(m)?.ok_or(Abort::Order);
        let reply = silence(meter.round(&[1], sides, To::All(&body), answer))?;
        if sides[1].last_taken != body {
            sides[0].trust();
        }
        if sides[1].last_sent != reply {
            sides[1].trust();
        }
        match sides[0].take(&reply)? {
            Some(next) => body = next,
            None => return Ok(()),
        }
    }
}

/// One exchange under the campaign. A signer that finishes must hold the values of the honest run.
fn exchange(meter: &mut Meter, seeds: Seeds) -> Result<(), Abort> {
    let kept = kept(seeds);
    let (mut sides, first) = start(&kept.0.all, &kept.0.parts);
    meter.begin(Phase::Offline);
    let carried = carry(meter, &mut sides, first);
    let both = sides[0].finished() && sides[1].finished();
    for side in sides {
        if side.finished() {
            let prepared = side.signer.unwrap().prepared().unwrap();
            assert!(
                (&prepared.rounding, &prepared.masked) == (&kept.1.0, &kept.1.1),
                "a signer kept false values"
            );
        }
    }
    carried?;
    assert!(both, "the exchange ended with no abort before both signers finished");
    Ok(())
}

#[test]
fn each_change_to_a_plain_body_is_refused_or_borne() {
    campaign(|| Meter::new(2), exchange).assert_clean();
}
