//! Key generation beside silent, lying and cheating parties.
mod common;
use common::{Committee, Made, REFUSALS, committee, evil, keygen, sign, terms};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use mldsa::Q;
use range_keys::coordinator::{Fault, relay};
use range_keys::deal::{Lots, parcel_len};
use range_keys::decode::at_zero;
use range_keys::keygen::{COMPLAINT, GOOD, MISSING, card_of_join_len, hello, shown_len};
use range_keys::lot::open_key;
use range_keys::shape::{CT_LEN, EK_LEN, KEY_BODY_LEN, LOT, SEAL_LEN, SEED};
use range_keys::wire::{get_values, seed_bytes};
use range_keys::{Abort, Group, SIG_LEN, Shape, Terms, card, label};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

const SHAPE: Shape = Shape { nonces: 8, spare_nonces: 4, spare_keys: 3 };

fn live(made: &Made) -> usize {
    made.signers.iter().flatten().count()
}

fn signs(c: &Committee, made: &mut Made, count: u8) -> Vec<u8> {
    let key = card::check(&c.group, &made.card).unwrap();
    let mut named = Vec::new();
    for block in 0..count {
        let (signature, more) = sign(&mut Meter::new(c.group.n()), c, made, &[block]).unwrap();
        assert!(key.verify(1500, b"", &[block], &signature));
        named.extend(more);
    }
    named
}

/// From a given round on, the replies of the first parties are dropped, or have a byte changed.
fn with_faults(n: usize, faulty: usize, from: usize, drop: bool) -> (Committee, Result<Made, Fault>) {
    let c = committee(n, Seeds::Fixed("faults"));
    let mut meter = Meter::new(n);
    meter.tamper(move |hop, mut message| {
        if hop.from_party && hop.party < faulty && hop.step >= from {
            if drop {
                return None;
            }
            for at in (0..message.len()).step_by(32) {
                message[at] ^= 1;
            }
        }
        Some(message)
    });
    let made = keygen(&mut meter, &c, SHAPE, 0);
    (c, made)
}

#[test]
fn f_silent_or_lying_parties_stop_no_round() {
    for n in [4, 7] {
        for from in 0..9 {
            for drop in [true, false] {
                let (c, made) = with_faults(n, (n - 1) / 3, from, drop);
                signs(&c, &mut made.unwrap(), 2);
            }
        }
    }
}

#[test]
fn one_more_silent_party_stops_the_rounds_that_need_a_quorum() {
    for from in [0, 1, 4, 5, 6] {
        assert_eq!(with_faults(7, 3, from, true).1.err(), Some(Fault::TooFew), "from round {from}");
    }
}

/// Dealer 1 sends the dealing that evil::deal makes.
fn with_dealer(c: &Rc<Committee>, spoil: impl Fn(&mut Lots) + 'static, victim: usize) -> Result<Made, Fault> {
    let mut meter = Meter::new(c.group.n());
    let (inner, mut request) = (c.clone(), Vec::new());
    meter.tamper(move |hop, message| {
        if hop.step == 2 && hop.party == 0 {
            if hop.from_party {
                return Some(evil::deal(&inner, SHAPE, 1, &request, 7, &spoil, victim));
            }
            request = message.clone();
        }
        Some(message)
    });
    keygen(&mut meter, c, SHAPE, 0)
}

#[test]
fn a_false_item_convicts_its_dealer() {
    let c = Rc::new(committee(7, Seeds::Fixed("item")));
    for victim in [2, 5] {
        let mut made = with_dealer(&c, |_| (), victim).unwrap();
        assert_eq!(made.named, [1]);
        assert!(made.signers[victim - 1].is_some());
        signs(&c, &mut made, 2);
    }
    // The party whose dealing was replaced falls out of step, and its shares of spares never come.
    let made = with_dealer(&c, |_| (), 0).unwrap();
    assert!(made.named.is_empty() && live(&made) == 6);
}

#[test]
fn spoiled_lots_are_caught_or_cost_one_attempt() {
    let c = Rc::new(committee(7, Seeds::Fixed("lots")));
    let (mut caught, mut slipped, mut traced) = (0, 0, 0);
    for a in SHAPE.key_lots()..SHAPE.lots(&c.group) {
        for part in [SEED, 2 * SEED] {
            let mut made = with_dealer(&c, move |lots| lots.values[LOT * a + part] ^= 1 << 21, 0).unwrap();
            if made.named == [1] {
                caught += 1;
                signs(&c, &mut made, 4);
            } else {
                slipped += 1;
                traced += (signs(&c, &mut made, 6) == [1]) as u32;
            }
        }
    }
    assert!(caught > 0 && slipped > 0 && traced > 0, "{caught} {slipped} {traced}");
}

#[test]
fn a_dealer_with_all_key_lots_spoiled_fails_the_test_on_spares() {
    let c = Rc::new(committee(7, Seeds::Fixed("keys")));
    let spoil = |lots: &mut Lots| (0..SHAPE.key_lots()).for_each(|a| lots.bodies[KEY_BODY_LEN * a] ^= 1);
    let mut made = with_dealer(&c, spoil, 0).unwrap();
    assert_eq!(made.named, [1]);
    signs(&c, &mut made, 2);
}

#[test]
fn a_party_shown_another_header_holds_nothing() {
    let c = Rc::new(committee(7, Seeds::Fixed("headers")));
    for salt in [7, 8] {
        let mut meter = Meter::new(7);
        let (inner, mut request) = (c.clone(), Vec::new());
        meter.tamper(move |hop, mut message| {
            let g = &inner.group;
            if hop.step == 2 && hop.party == 0 {
                if hop.from_party {
                    return Some(evil::deal(&inner, SHAPE, 1, &request, 7, |_| (), 0));
                }
                request = message.clone();
            }
            if hop.step == 3 && hop.party == 1 && !hop.from_party {
                let other = evil::deal(&inner, SHAPE, 1, &request, salt, |_| (), 0);
                let parcel = parcel_len(g, &SHAPE, 1, 2);
                let front = shown_len(g, &SHAPE, 1, 2) - parcel;
                let at = front + SHAPE.body_at(g, SHAPE.lots(g));
                message[7..7 + front].copy_from_slice(&other[..front]);
                message[7 + front..7 + front + parcel].copy_from_slice(&other[at..at + parcel]);
            }
            Some(message)
        });
        let mut made = keygen(&mut meter, &c, SHAPE, 0).unwrap();
        assert_eq!(made.signers[1].is_some(), salt == 7);
        signs(&c, &mut made, 2);
    }
}

#[test]
fn a_false_complaint_names_its_sender() {
    let c = Rc::new(committee(4, Seeds::Fixed("complaint")));
    for true_seed in [true, false] {
        let mut meter = Meter::new(4);
        let inner = c.clone();
        meter.tamper(move |hop, mut message| {
            if hop.step == 3 && hop.party == 0 && hop.from_party {
                let (seed, lasting) = (inner.seeds.get("join", 0, 0), inner.seeds.get("lasting", 0, 0));
                let dealer = if true_seed { 3 } else { 2 };
                message[2] = COMPLAINT;
                message.extend(label::kem_seed(
                    &seed,
                    &lasting,
                    &evil::sid(&inner, SHAPE, &evil::lives(&inner)),
                    1,
                    dealer,
                ));
            }
            Some(message)
        });
        let mut made = keygen(&mut meter, &c, SHAPE, 0).unwrap();
        assert_eq!((made.named.clone(), made.key.nonces()), (vec![1], 8));
        signs(&c, &mut made, 2);
    }
}

/// Dealer 1 commits to its first nonce lot under bytes of its choice, and the coordinator delivers these bytes.
#[test]
fn an_opening_must_hold_values_below_q() {
    let shape = Shape { nonces: 2, spare_nonces: 0, spare_keys: 0 };
    let c = Rc::new(committee(4, Seeds::Fixed("alias")));
    let g = &c.group;
    for (first, refusal) in [(5, None), (5 + Q, Some(Abort::Opening))] {
        let chosen = seed_bytes(&[first; SEED], 0);
        let mut meter = Meter::new(4);
        let (inner, mut request) = (c.clone(), Vec::new());
        meter.tamper(move |hop, message| {
            if hop.step == 2 && hop.party == 0 {
                if hop.from_party {
                    let g = &inner.group;
                    let sid = evil::sid(&inner, shape, &evil::lives(&inner));
                    let digest = label::commit_nonce(&sid, 1, 1, &chosen, g.row().w_bits).0;
                    let spoil = |lots: &mut Lots| lots.digests[64..128].copy_from_slice(&digest);
                    return Some(evil::deal(&inner, shape, 1, &request, 7, spoil, 0));
                }
                request = message.clone();
            }
            Some(message)
        });
        let mut made = keygen(&mut meter, &c, shape, 0).unwrap();
        let mut signers: Vec<_> = made.signers.iter_mut().flatten().collect();
        let mut taken = 0;
        // The lot lies at one of two places of one of two nonces.
        for v in 0..2 {
            let (_, request) = made.key.request(g, v, b"", b"m").unwrap();
            let mut echoes = vec![Vec::new()];
            echoes.extend(signers.iter_mut().map(|p| p.echo(g, &request, v, b"", b"m").unwrap()));
            let tags = relay(g, &echoes);
            let share = |j: usize| signers[j].open(g, &[&request[..4], &tags[j + 1]].concat()).unwrap();
            let rows: Vec<_> = (0..2).map(share).map(|x| get_values(&x, 2 * SEED).unwrap()).collect();
            let values = at_zero(&[2, 3], &rows, 2);
            for pair in [[chosen, seed_bytes(&values, SEED)], [seed_bytes(&values, 0), chosen]] {
                taken += signers[0].answer(g, &[&request[..4], &[1], &pair.concat()].concat()).is_ok() as u32;
            }
        }
        assert_eq!(taken > 0, refusal.is_none());

        let (digest, _) = label::commit_key(&[0; 64], 1, 0, &chosen);
        assert_eq!(open_key(&[0; 64], &[1], &[0], &digest, &chosen, &[[0; 256]; 6]).err(), refusal);
    }
}

/// A key lot that a dealer keeps may hold values of q or more in its body. The plan still passes the parties' tests.
#[test]
fn a_kept_body_out_of_range_does_not_stop_the_plan() {
    let shape = Shape { nonces: 2, spare_nonces: 0, spare_keys: 0 };
    for salt in 0..9 {
        let c = Rc::new(committee(4, Seeds::Run(salt)));
        let mut meter = Meter::new(4);
        let (inner, mut request) = (c.clone(), Vec::new());
        meter.tamper(move |hop, message| {
            if hop.step == 2 && hop.party == 3 {
                if hop.from_party {
                    let spoil = |lots: &mut Lots| lots.bodies[..KEY_BODY_LEN].fill(0xff);
                    return Some(evil::deal(&inner, shape, 4, &request, 7, spoil, 0));
                }
                request = message.clone();
            }
            Some(message)
        });
        assert_eq!(live(&keygen(&mut meter, &c, shape, 0).unwrap()), 3);
    }
}

/// The coordinator changes one request for party 1. It gives the first refusal of that party, and its reply.
fn with_request(step: usize, change: impl Fn(&Group, &mut Vec<u8>) + 'static) -> (Option<Abort>, Vec<u8>) {
    let c = Rc::new(committee(7, Seeds::Fixed("requests")));
    let mut meter = Meter::new(7);
    let (inner, reply) = (c.clone(), Rc::new(RefCell::new(Vec::new())));
    let seen = reply.clone();
    meter.tamper(move |hop, mut message| {
        if hop.step == step && hop.party == 0 && hop.from_party {
            seen.replace(message.clone());
        } else if hop.step == step && hop.party == 0 {
            change(&inner.group, &mut message);
        }
        Some(message)
    });
    REFUSALS.take();
    keygen(&mut meter, &c, SHAPE, 0).unwrap();
    let refusal = if reply.borrow().is_empty() { REFUSALS.take().first().map(|r| r.1) } else { None };
    (refusal, reply.take())
}

#[test]
fn a_party_refuses_bad_requests_for_the_right_reason() {
    const P: usize = KEY_BODY_LEN + 4;
    type Change = fn(&Group, &mut Vec<u8>);
    let cases: [(usize, Change, Abort); 21] = [
        (1, |_, m| m[0] ^= 1, Abort::Life),
        (1, |_, m| m.truncate(64 * 6), Abort::Malformed),
        (2, |_, m| m[1] = 2, Abort::Malformed),
        (2, |_, m| m[1..4].fill(0), Abort::Life),
        (2, |_, m| m[7 + 64] ^= 1, Abort::Join),
        (
            2,
            |g, m| {
                m.copy_within(7 + 448 + card_of_join_len(g)..7 + 448 + card_of_join_len(g) + EK_LEN, 7 + 448)
            },
            Abort::Join,
        ),
        (3, |_, m| m[1] = 2, Abort::Malformed),
        (4, |_, m| m.truncate(34), Abort::Dealers),
        (4, |_, m| m.swap(32, 33), Abort::Dealers),
        (5, |_, m| m[128..].fill(0), Abort::Quorum),
        (6, |_, m| m[..3].fill(255), Abort::Malformed),
        (6, |_, m| m[KEY_BODY_LEN + 1] = m[KEY_BODY_LEN], Abort::Dealers),
        (6, |_, m| m[P + 6] = m[P + 5], Abort::Dealers),
        (6, |_, m| m[P + 5] = m[P + 4], Abort::Dealers),
        (6, |_, m| m[P] = m[P + 6], Abort::Dealers),
        (6, |_, m| m[P + 6] = 8, Abort::Dealers),
        (6, |_, m| drop(m.splice(P - 1..P + 1, [6])), Abort::Dealers),
        (6, |_, m| m.truncate(m.len() - 32), Abort::Malformed),
        (7, |_, m| m[128..].fill(0), Abort::Quorum),
        (8, |_, m| m[0] ^= 1, Abort::Opening),
        (8, |_, m| m.push(0), Abort::Malformed),
    ];
    for (number, (step, change, refusal)) in cases.into_iter().enumerate() {
        assert_eq!(with_request(step, change).0, Some(refusal), "case {number}");
    }
    for step in 1..9 {
        assert_eq!(with_request(step, |_, _| ()).0, None);
    }
    assert_eq!(with_request(5, |_, m| m[160..].fill(0)).0, None, "four tags and the own echo make a quorum");
    let two_bytes = |_: &Group, m: &mut Vec<u8>| {
        m[160..].fill(0);
        m[32] ^= 1;
        m[63] ^= 1;
    };
    assert_eq!(with_request(5, two_bytes).0, Some(Abort::Quorum), "one of them differs in two bytes");
}

#[test]
fn a_dealing_that_differs_from_its_seal_is_missing() {
    let head = |g: &Group| 7 + g.header_len();
    let end = |g: &Group| 7 + shown_len(g, &SHAPE, 2, 1);
    assert_eq!(with_request(3, |_, _| ()).1, [GOOD; 7]);
    let missing = [GOOD, MISSING, GOOD, GOOD, GOOD, GOOD, GOOD];
    assert_eq!(with_request(3, move |g, m| m[head(g) - 9] ^= 1).1, missing, "header");
    assert_eq!(with_request(3, move |g, m| m[head(g)] ^= 1).1, missing, "one-time key");
    assert_eq!(with_request(3, move |g, m| m[head(g) + SEAL_LEN - 99] ^= 1).1, missing, "signature");
    assert_eq!(with_request(3, move |g, m| m[head(g) + SEAL_LEN] ^= 1).1, missing, "digests");
    assert_eq!(with_request(3, move |g, m| m[end(g) - 9] ^= 1).1, missing, "item");
}

#[test]
fn a_card_passes_in_its_own_domain_alone_and_a_signer_shows_its_name() {
    let c = committee(4, Seeds::Fixed("domain"));
    let made = keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap();
    let other = Group::new(&[8; 32], &c.list).unwrap();
    assert!(card::check(&c.group, &made.card).is_ok());
    assert_eq!(card::check(&other, &made.card).err(), Some(Abort::List));
    assert_eq!(live(&made), 4);
    assert!(made.signers.iter().flatten().all(|p| p.name() == (&c.group.name(), made.key.plan())));
}

/// Dealer 3 is shown the key that party 2 made for dealer 1. A complaint on dealer 1 would show its seed.
#[test]
fn a_dealer_takes_only_the_key_at_its_own_place() {
    let c = committee(4, Seeds::Fixed("place"));
    for (swap, refusal) in [(false, None), (true, Some(Abort::Join))] {
        let mut meter = Meter::new(4);
        let (at, mut key) = (4 + card_of_join_len(&c.group) + 64 * 4, Vec::new());
        meter.tamper(move |hop, mut message| {
            match (hop.step, hop.party, hop.from_party) {
                (1, 1, true) => key = message[..EK_LEN].to_vec(),
                (2, 2, false) if swap => message[at..at + EK_LEN].copy_from_slice(&key),
                _ => (),
            }
            Some(message)
        });
        REFUSALS.take();
        let _ = keygen(&mut meter, &c, SHAPE, 0);
        assert_eq!(REFUSALS.take().first().filter(|r| r.0 == 2).map(|r| r.1), refusal);
    }
}

/// Party 1 is not shown the dealing of party 4.
#[test]
fn a_dealer_that_was_not_marked_good_counts_for_nothing() {
    let c = Rc::new(committee(4, Seeds::Fixed("unheard")));
    for (counted, forged, refusal) in
        [(4, false, Some(Abort::Dealers)), (3, false, None), (3, true, Some(Abort::Quorum))]
    {
        let mut meter = Meter::new(4);
        let (inner, mut headers, mut deal) = (c.clone(), Vec::new(), [0; 64]);
        let sid = evil::sid(&c, SHAPE, &evil::lives(&c));
        let lasting = |i: usize| c.seeds.get::<32>("lasting", i, 0);
        let seed = label::kem_seed(&c.seeds.get("join", 3, 0), &lasting(3), &sid, 4, 1);
        let request = &evil::invites(&c, SHAPE, None)[0];
        let (coins, _) = label::dealer(&c.seeds.get("deal", 0, 0), &lasting(0), &sid, 1, request, 4, 1);
        let key = kem::public_key(kem::Set::MlKem1024, &seed);
        let (_, secret) =
            kem::encapsulate(kem::Set::MlKem1024, &key, coins[96..128].try_into().unwrap()).unwrap();
        let known = label::tag_key(&sid, 1, 4, &secret);
        meter.tamper(move |hop, mut message| {
            let g = &inner.group;
            match (hop.step, hop.party, hop.from_party) {
                (2, i, true) => headers.extend(label::header(&sid, i as u8 + 1, &message[..g.header_len()])),
                (3, 0, false) => {
                    message[3] = 0;
                    message.truncate(message.len() - shown_len(g, &SHAPE, 4, 1));
                }
                (4, _, false) => {
                    message.truncate(32 + counted);
                    deal = label::deal(
                        &sid,
                        message[..32].try_into().unwrap(),
                        &message[32..],
                        &headers[..64 * counted],
                    );
                }
                // Party 4 knows the key from 1 to 4, which holds its place while it has no mark.
                (5, 0, false) if forged => {
                    message[64..96].fill(0);
                    message[96..].copy_from_slice(&label::tag(&known, 4, 1, &deal));
                }
                _ => (),
            }
            Some(message)
        });
        REFUSALS.take();
        let _ = keygen(&mut meter, &c, SHAPE, 0);
        assert_eq!(REFUSALS.take().first().filter(|r| r.0 == 0).map(|r| r.1), refusal);
    }
}

#[test]
fn a_plan_holds_counted_dealers_alone() {
    // The dealing of party 7 is lost, so six are counted, and the plan for party 1 names the seventh.
    let c = committee(7, Seeds::Fixed("uncounted"));
    let mut meter = Meter::new(7);
    meter.tamper(|hop, mut message| match (hop.step, hop.party, hop.from_party) {
        (2, 6, true) => None,
        (6, 0, false) => {
            message[KEY_BODY_LEN + 9] = 7;
            Some(message)
        }
        _ => Some(message),
    });
    REFUSALS.take();
    keygen(&mut meter, &c, SHAPE, 0).unwrap();
    assert_eq!(REFUSALS.take(), [(0, Abort::Dealers)]);
}

#[test]
fn a_party_with_another_salt_or_sum_falls_out() {
    let c = committee(7, Seeds::Fixed("split"));
    for step in [4, 6] {
        let mut meter = Meter::new(7);
        meter.tamper(move |hop, mut message| {
            if hop.step == step && !hop.from_party && hop.party == 2 {
                message[0] ^= 1;
            }
            Some(message)
        });
        let made = keygen(&mut meter, &c, SHAPE, 0).unwrap();
        assert!(made.signers[2].is_none() && live(&made) == 6);
    }
}

#[test]
fn no_cut_or_garbled_message_makes_a_call_panic() {
    let c = committee(4, Seeds::Fixed("garble"));
    for step in 0..9 {
        for (from_party, mode) in [(false, 0), (false, 1), (false, 2), (true, 0), (true, 1), (true, 2)] {
            let mut meter = Meter::new(4);
            meter.tamper(move |hop, mut message| {
                if hop.phase == Phase::Offline
                    && hop.step == step
                    && hop.from_party == from_party
                    && hop.party == 3
                {
                    match mode {
                        0 => message.truncate(message.len() / 2),
                        1 => message.push(0),
                        _ => message.fill(255),
                    }
                }
                Some(message)
            });
            signs(&c, &mut keygen(&mut meter, &c, SHAPE, 0).unwrap(), 1);
        }
    }
}

#[test]
fn a_dealing_under_a_life_that_no_join_backs_is_not_taken() {
    let c = Rc::new(committee(4, Seeds::Fixed("planted")));
    for planted in [false, true] {
        let mut meter = Meter::new(4);
        let (inner, verdict) = (c.clone(), Rc::new(Cell::new(9)));
        let (seen, mut request) = (verdict.clone(), vec![1; 4]);
        // The coordinator lists a life of its own for party 1, which then refuses to join, and deals in its name.
        let once = evil::once(&c, if planted { 4 } else { 1 });
        let mut lives = evil::lives(&c);
        lives[..64].copy_from_slice(&label::key(once.public_key()));
        meter.tamper(move |hop, mut message| {
            let g = &inner.group;
            match (hop.step, hop.party, hop.from_party) {
                (0, 0, true) => message = lives[..64].to_vec(),
                (1, 1.., true) => request.extend([&[0; 256][..], &message[..EK_LEN], &[0; SIG_LEN]].concat()),
                (2, 0, true) => return None,
                (3, 1, false) => {
                    let dealing = evil::deal_as(
                        &inner,
                        SHAPE,
                        evil::sid(&inner, SHAPE, &lives),
                        &once,
                        1,
                        &request,
                        7,
                        |_| (),
                        0,
                    );
                    let front = shown_len(g, &SHAPE, 1, 2) - CT_LEN;
                    let at = front + SHAPE.body_at(g, SHAPE.lots(g));
                    message =
                        [&[1], &message[1..4], &dealing[..front], &dealing[at..at + CT_LEN], &message[4..]]
                            .concat();
                }
                (3, 1, true) => seen.set(message[0]),
                _ => (),
            }
            Some(message)
        });
        keygen(&mut meter, &c, SHAPE, 0).unwrap();
        assert_eq!(verdict.get(), if planted { MISSING } else { GOOD });
    }
}

/// A dealer whose seeds all return deals the same row only under the same request. Else each further header would
/// show more sums of one row.
#[test]
fn a_repeated_draw_deals_another_row_under_another_request() {
    let c = committee(5, Seeds::Fixed("again"));
    let digests = |away| {
        let request = &evil::invites(&c, SHAPE, away)[0];
        let joined = evil::join(&c, SHAPE, 0).0;
        joined.deal(&c.group, request, &[1; 64], &[2; 32], &[3; 32]).unwrap().1[..128].to_vec()
    };
    assert_eq!(digests(None), digests(None));
    assert!(digests(None)[..64] != digests(Some(4))[..64] && digests(Some(3)) != digests(Some(4)));
}

/// Whoever holds a header and a parcel can tell from the leaf whether a shown seed is that of the key used.
#[test]
fn a_leaf_names_the_key_of_its_receiver() {
    let c = Rc::new(committee(4, Seeds::Fixed("leaf")));
    let mut meter = Meter::new(4);
    let inner = c.clone();
    meter.tamper(move |hop, message| {
        if (hop.step, hop.party, hop.from_party) == (3, 0, false) {
            let (g, sid) = (&inner.group, evil::sid(&inner, SHAPE, &evil::lives(&inner)));
            let end = 4 + shown_len(g, &SHAPE, 2, 1);
            let parcel = &message[end - parcel_len(g, &SHAPE, 2, 1)..end];
            let (seed, lasting) = (inner.seeds.get("join", 0, 0), inner.seeds.get("lasting", 0, 0));
            for dealer in [2, 3] {
                let key =
                    kem::public_key(kem::Set::MlKem1024, &label::kem_seed(&seed, &lasting, &sid, 1, dealer));
                assert_eq!(message[132..196] == label::leaf(&label::key(&key), parcel), dealer == 2);
            }
        }
        Some(message)
    });
    keygen(&mut meter, &c, SHAPE, 0).unwrap();
}

#[test]
fn a_party_joins_only_under_its_own_key_and_on_fitting_terms() {
    let c = committee(4, Seeds::Fixed("join"));
    let join = |who: usize, shape: Shape, terms: Terms| {
        let (seed, lasting) = (c.seeds.get("hello", 0, 0), c.seeds.get("lasting", 0, 0));
        let (state, _) = hello(&c.group, 1, &seed, &lasting).unwrap();
        let lives = evil::lives(&c);
        state.join(&c.group, &c.identities[who], shape, &terms, &lives, &seed, &lasting, &[0; 32]).err()
    };
    let cap = c.group.row().cap as usize;
    assert_eq!(join(0, Shape::new(cap), terms()), None);
    assert_eq!(join(1, SHAPE, terms()), Some(Abort::Identity));
    assert_eq!(join(0, Shape::new(cap + 1), terms()), Some(Abort::Malformed));
    assert_eq!(join(0, Shape::new(0), terms()), Some(Abort::Malformed));
    assert_eq!(join(0, SHAPE, Terms { not_after: 999, ..terms() }), Some(Abort::Terms));
    assert_eq!(join(0, SHAPE, Terms { not_after: 1 << 41, ..terms() }), Some(Abort::Terms));
}

#[test]
fn a_party_joins_only_on_one_life_for_each_party() {
    let c = committee(4, Seeds::Fixed("lives"));
    for len in [0, 64 * 3, 64 * 4 - 1, 64 * 4, 64 * 4 + 1, 64 * 5] {
        let (seed, lasting) = (c.seeds.get("hello", 0, 0), c.seeds.get("lasting", 0, 0));
        let (state, _) = hello(&c.group, 1, &seed, &lasting).unwrap();
        let mut lives = evil::lives(&c);
        lives.resize(len, 0);
        let joined =
            state.join(&c.group, &c.identities[0], SHAPE, &terms(), &lives, &seed, &lasting, &[0; 32]);
        assert_eq!(joined.err(), (len != 64 * 4).then_some(Abort::Malformed), "{len} bytes");
    }
}

#[test]
fn a_party_vouches_only_under_its_own_key() {
    for outside in [false, true] {
        let mut c = committee(4, Seeds::Fixed("voucher"));
        c.voucher = |i| i.max(1);
        c.outside = outside;
        REFUSALS.take();
        keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap();
        assert_eq!(REFUSALS.take(), [(0, Abort::Identity)]);
    }
}

#[test]
fn identity_keys_that_sign_outside_give_the_same_run() {
    let mut c = committee(4, Seeds::Fixed("outside"));
    let inside = keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap();
    c.outside = true;
    let mut made = keygen(&mut Meter::new(4), &c, SHAPE, 0).unwrap();
    assert_eq!((live(&made), &made.card), (4, &inside.card));
    sign(&mut Meter::new(4), &c, &mut made, b"block").unwrap();
    for (who, due) in [(0, None), (1, Some(Abort::Identity))] {
        let (seed, lasting) = (c.seeds.get("hello", 0, 0), c.seeds.get("lasting", 0, 0));
        let (state, _) = hello(&c.group, 1, &seed, &lasting).unwrap();
        let (public, lives) = (c.identities[who].public_key(), evil::lives(&c));
        let joined = state.join_unsigned(&c.group, public, SHAPE, &terms(), &lives, &seed, &lasting);
        assert_eq!(joined.err(), due);
    }
}

#[test]
fn an_identity_key_signs_no_join_and_no_vouch_on_request() {
    let c = committee(4, Seeds::Fixed("contexts"));
    let sign = |ctx: &[u8]| c.identities[0].sign(ctx, b"m", &[0; 32]);
    for ctx in [&b"range-keys/join"[..], b"range-keys/vouch", b"nilas/vouch", b"nilas-87/vouch", &[0; 256]] {
        assert_eq!(sign(ctx), Err(Abort::Identity));
    }
    for ctx in [&b""[..], b"range-keys/joi", b"range-keys/joins", b"range-keys/vouck", b"range-keys/deal"] {
        let (set, key) = (mldsa::Set::MlDsa65, c.identities[0].public_key());
        assert!(nilas::ext::verify(set, key, ctx, b"m", &sign(ctx).unwrap()));
    }
}
