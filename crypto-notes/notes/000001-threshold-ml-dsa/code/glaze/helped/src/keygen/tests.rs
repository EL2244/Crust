//! Plays inside runs of key generation, each beside a twin.
use super::*;
use crate::rows::Kind;
use crate::rows::find;
use pingo::key::FRACTION;
use pingo::params;

/// Bytes of a contribution and of a message of round 3 on Gaussian pieces.
const PART: usize = FRACTION + IMAGE;
const ENTRY: usize = 64 + PART;

/// The ramp for 3 of 5, or one pair and a triangle on stock pieces.
fn plan(stock: bool) -> Plan {
    let kind = if stock { Kind::Triangle } else { Kind::Ramp };
    let lists: &[u64] = if stock { &[0b10001, 0b01110] } else { &[] };
    Plan::new(&find(kind, stock, 5, 3).unwrap(), 3, lists).unwrap()
}

/// The description of a run.
fn described(k: &KeyGen) -> Vec<u8> {
    [&k.s.plan.bytes()[..], &k.s.keys].concat()
}

/// Runs five parties on the ramp, as run_on does.
fn run(fresh: u8, change: Change) -> Option<(usize, usize, Abort)> {
    run_on(false, fresh, change)
}

type Change<'a> = &'a dyn Fn(usize, &mut [KeyGen], &mut Vec<Vec<u8>>, bool);

/// Runs five parties. change sees the round, the runs, their messages and then the replies, and may alter both.
/// It gives the first refusal, with its round and party. At the end Load refuses false certificates and strings.
fn run_on(stock: bool, fresh: u8, change: Change) -> Option<(usize, usize, Abort)> {
    let (plan, record) = (plan(stock), if stock { 4704 } else { 8224 });
    let own: Vec<[u8; 64]> = (0..5).map(|i| [i; 64]).collect();
    let description = describe(&plan, &own.iter().map(enrol).collect::<Vec<_>>()).unwrap();
    let start =
        |i: usize| KeyGen::start(&own[i], &digest(&description), i, &description, &[fresh; 64]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).unzip();
    let (mut relay, mut disks) = (Relay::new(&description).unwrap(), Vec::new());
    for round in 1..5 {
        change(round, &mut runs, &mut sent, false);
        let mut replies = relay.round(&sent).unwrap();
        sent.append(&mut replies);
        change(round, &mut runs, &mut sent, true);
        let replies = sent.split_off(5);
        sent.clear();
        for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
            match k.reply(&replies[i]) {
                Ok(Next::Send(k, out)) => (runs.push(*k), sent.push(out)).0,
                Ok(Next::Certify(_, stored, out)) => (disks.push(stored), sent.push(out)).0,
                Err(e) => return Some((round, i, e)),
            }
        }
    }
    let certificate = relay.round(&sent).unwrap().swap_remove(0);
    let mut other = certificate.clone();
    other.rotate_left(SIGNATURE);
    // A load of a string that is filed under its own head.
    let load = |description: &[u8], stored: &[u8], certificate: &[u8]| {
        let (i, kid, _) = named(description, stored).unwrap();
        load(description, (&kid, i), stored, certificate)
    };
    for stored in &mut disks {
        assert_eq!(load(&description, stored, &other).err(), Some(Abort::Test));
        assert!(load(&description, stored, &certificate).is_ok());
        // Another party, the first and the last byte of the seeds, and three bytes of the tag.
        let end = stored.len();
        for at in [0, 2 + record, end - 33, end - 32, end - 16, end - 1] {
            let bit = if at == end - 16 { 0x80 } else { 1 };
            stored[at] ^= bit;
            assert_eq!(load(&description, stored, &certificate).err(), Some(Abort::Test));
            stored[at] ^= bit;
        }
        assert!(load(&description, &stored[..record + 33], &certificate).is_err());
    }
    // Each signature, and the length of the certificate.
    for j in 0..5 {
        let mut other = certificate.clone();
        other[SIGNATURE * j + 70] ^= 1;
        assert_eq!(load(&description, &disks[0], &other).err(), Some(Abort::Test));
    }
    for len in [5 * SIGNATURE - 1, 5 * SIGNATURE + 1] {
        let mut other = certificate.clone();
        other.resize(len, 0);
        assert_eq!(load(&description, &disks[0], &other).err(), Some(Abort::Malformed));
    }
    assert_eq!(relay.round(&sent).err(), Some(Abort::Refused));
    None
}

/// Party 0 seals another seed to party 1, under a true tag. Party 0 is the first to compare roots with party 1.
#[test]
fn a_dealer_of_two_seeds_is_stopped_before_the_toss() {
    let split = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
        if round == 1 && !replies {
            let (k, end) = (&runs[0], 64 + runs[0].s.parcel(0, 1));
            sent[0][64 + KEM] ^= 1;
            let tag = KeyGen::keyed(b"pingo/key-tag", &k.s.did, 0, 1, &k.own, &k.sent[0].0, &k.sent[0].1);
            let tag = tag.with(&sent[0][64 + KEM..end - 32]).digest32();
            sent[0][end - 32..end].copy_from_slice(&tag);
        }
    };
    for stock in [false, true] {
        assert_eq!(run_on(stock, 1, &|_, _, _, _| {}), None);
        assert_eq!(run_on(stock, 1, &split), Some((2, 0, Abort::Test)));
    }
}

/// The coordinator returns to party 0 its own values in place of its peers'.
#[test]
fn a_reflected_comparison_is_refused() {
    let reflect = |round: usize, _: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
        if round == 2 && replies {
            let own = all[0][64..].to_vec();
            all[5][320..].copy_from_slice(&own);
        }
    };
    for stock in [false, true] {
        assert_eq!(run_on(stock, 1, &reflect), Some((2, 0, Abort::Test)));
    }
}

/// The message of round 3 for a contribution under sd.
fn entry(sid: &Digest, j: usize, sd: &[u8], part: &[u8]) -> Vec<u8> {
    let (mut s, mut out) = (sealing(sid, j, sd), [&[0; 64], part].concat());
    s.squeeze(&mut out[..64]);
    cover(&mut s, &mut out[64..]);
    out
}

/// What a message of round 3 holds, if sd is the string behind it.
fn read(sid: &Digest, j: usize, sd: &[u8], message: &[u8]) -> Vec<u8> {
    entry(sid, j, sd, &message[64..]).split_off(64)
}

/// Makes a run hold another message of round 3.
fn rebind(k: &mut KeyGen, sd: &Digest, part: &[u8]) -> Vec<u8> {
    let out = entry(&k.sid, k.i, sd, part);
    **k.sd = *sd;
    k.own.copy_from_slice(&out[..64]);
    k.part.copy_from_slice(&out[64..]);
    out
}

/// The coordinator lists commitments to contributions of its own, and then opens them. The own commitment and
/// padded value are missing, so the run ends. With both tests made to pass, all sign the coordinator's key.
#[test]
fn a_planted_key_is_refused() {
    let plant = |tested: bool| {
        move |round: usize, runs: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 3 && replies {
                let zero = vec![0; runs[0].s.part()];
                let list: Vec<_> = (0..5).map(|j| entry(&runs[0].sid, j, &[0; 64], &zero)).collect();
                all[5..].fill(list.concat());
                runs.iter_mut().filter(|_| !tested).for_each(|k| drop(rebind(k, &[0; 64], &zero)));
            } else if round == 4 && replies {
                all[5..].fill(vec![0; 5 * 64]);
            }
        }
    };
    for stock in [false, true] {
        assert_eq!(run_on(stock, 1, &plant(true)), Some((3, 0, Abort::Refused)));
        assert_eq!(run_on(stock, 1, &plant(false)), None);
    }
}

/// The coordinator names strings of its own behind the padded values of the parties 0 to 3, and party 4 cancels
/// what they open to. The false commitments stand in the list of round 3, or the true ones stay. Either play is
/// refused, and with its test made to pass all certify fraction and t of zero.
#[test]
fn false_strings_behind_true_values_are_refused() {
    for (listed, tested) in [(true, true), (true, false), (false, true), (false, false)] {
        let (kept, seen) = (core::cell::RefCell::new(Vec::new()), core::cell::Cell::new(false));
        let end = run(1, &|round, runs, all, replies| {
            if round == 3 && replies {
                let (sid, mut list, mut parts) = (runs[4].sid, all[5].clone(), Vec::new());
                for j in 0..4 {
                    let opens = |x: &u8| read(&sid, j, &[*x; 64], &all[j]);
                    let x = (0..255).find(|x| base::image(&opens(x)[FRACTION..]).is_ok()).unwrap();
                    let com: Digest = entry(&sid, j, &[x; 64], &[])[..].try_into().unwrap();
                    if listed {
                        list[ENTRY * j..ENTRY * j + 64].copy_from_slice(&com);
                        runs[j].own = if tested { runs[j].own } else { com };
                    }
                    parts.push(opens(&x));
                    kept.borrow_mut().push(([x; 64], com));
                }
                list[ENTRY * 4..].copy_from_slice(&rebind(&mut runs[4], &[9; 64], &cancel(&parts)));
                all[5..].fill(list);
            } else if round == 4 && replies {
                for (j, (sd, com)) in kept.borrow().iter().enumerate() {
                    all[5..].iter_mut().for_each(|r| r[64 * j..64 * j + 64].copy_from_slice(sd));
                    let pass = |k: &mut KeyGen| k.listed[ENTRY * j..ENTRY * j + 64].copy_from_slice(com);
                    runs.iter_mut().filter(|_| !tested).for_each(pass);
                }
                seen.set(runs[0].summed(&all[5]).is_ok_and(|r| r[288..] == [0; PART]));
            }
        });
        let stop = if listed { (3, 0, Abort::Refused) } else { (4, 0, Abort::Test) };
        assert_eq!((end, seen.get()), (tested.then_some(stop), !tested));
    }
}

/// The contribution that takes the sums of these to zero.
fn cancel(parts: &[Vec<u8>]) -> Vec<u8> {
    let (mut steps, mut t, mut out) = (vec![0u32; ramp::SIZE], vec![0u32; 256 * K], Vec::new());
    for part in parts {
        let (low, high) = part.split_at(FRACTION);
        let (low, high) = (wire::unpack(low, GRID, ramp::SIZE), wire::unpack(high, 23, 256 * K));
        steps.iter_mut().zip(low.unwrap()).for_each(|(x, y)| *x = x.wrapping_sub(y) & 1023);
        t.iter_mut().zip(high.unwrap()).for_each(|(x, y)| *x = ring::sub(*x, y % ring::Q));
    }
    wire::pack(&steps, GRID, &mut out);
    wire::pack(&t, 23, &mut out);
    out
}

/// A commitment names run and place, so a copy at another place opens to nothing.
#[test]
fn a_copied_message_does_not_open() {
    let copy = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
        if round == 3 && !replies {
            sent[4] = sent[3].clone();
            (runs[4].own, **runs[4].sd) = (runs[3].own, **runs[3].sd);
            runs[4].part.copy_from_slice(&sent[3][64..]);
        }
    };
    assert_eq!(run(1, &copy), Some((4, 0, Abort::Test)));
    assert!(entry(&[0; 64], 0, &[0; 64], &[]) != entry(&[1; 64], 0, &[0; 64], &[]));
}

/// The top bit of the first coefficient of a padded fraction, which adds 512 modulo 1,024 under any pad.
const TOP: usize = 64 + 1;

/// The coordinator shifts the padded value of party 2 in all lists. Its commitment stays, so only the test of the
/// own padded value stops the run. With that test left out, all parties sign the shifted key.
#[test]
fn the_own_padded_value_must_stand() {
    let shift = |tested: bool| {
        move |round: usize, runs: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 3 && replies {
                all[5..].iter_mut().for_each(|list| list[2 * ENTRY + TOP] ^= 2);
                runs[2].part[TOP - 64] ^= if tested { 0 } else { 2 };
            }
        }
    };
    assert_eq!(run(1, &shift(true)), Some((3, 2, Abort::Refused)));
    assert_eq!(run(1, &shift(false)), None);
}

/// The records of five runs, after change has seen the lists of round 3.
fn records(change: &dyn Fn(usize, &mut Vec<u8>)) -> Vec<Vec<u8>> {
    let seen = core::cell::RefCell::new(Vec::new());
    let _ = run(1, &|round, runs, all, replies| {
        if round == 3 && replies {
            (0..5).for_each(|i| change(i, &mut all[5 + i]));
        } else if round == 4 && replies {
            *seen.borrow_mut() = (0..5).map(|i| runs[i].summed(&all[5 + i]).unwrap()).collect();
            all[5].clear();
        }
    });
    seen.into_inner()
}

/// The coordinator shifts, for each party, the padded value of its neighbour. All pass their tests and sum to one
/// shifted key, and their records differ in lst alone, so no certificate stands.
#[test]
fn the_list_names_the_padded_values() {
    let (plain, moved) = (records(&|_, _| {}), records(&|i, list| list[(i + 1) % 5 * ENTRY + TOP] ^= 2));
    for i in 0..5 {
        assert_eq!(plain[i], plain[0]);
        assert_eq!((&moved[i][..128], &moved[i][192..]), (&moved[0][..128], &moved[0][192..]));
        assert!(moved[i][192..] != plain[0][192..]);
        assert!((0..i).all(|j| moved[i][128..192] != moved[j][128..192]));
    }
}

/// Party 4 reads the messages of round 3 under guessed strings, and then commits to a contribution that would
/// cancel what it read. It gives the fraction and t of the record, and all sd.
fn rush(fresh: u8, old: bool, guess: &dyn Fn(&KeyGen) -> Digest) -> (Vec<u8>, Vec<Digest>) {
    rush_with(4, fresh, old, guess)
}

/// The same, where party new takes these bytes and all others the bytes 1.
fn rush_with(new: usize, fresh: u8, old: bool, guess: &dyn Fn(&KeyGen) -> Digest) -> (Vec<u8>, Vec<Digest>) {
    let seen = core::cell::RefCell::new((Vec::new(), Vec::new()));
    let end = run(1, &|round, runs, all, replies| {
        if round == 1 && !replies {
            let description = described(&runs[0]);
            (runs[new], all[new]) =
                KeyGen::start(&[new as u8; 64], &digest(&description), new, &description, &[fresh; 64])
                    .unwrap();
        } else if round == 3 && !replies {
            let mut parts = Vec::new();
            for j in 0..4 {
                if old {
                    let (part, sd) = (read(&runs[j].sid, j, &runs[j].sd[..], &all[j]), runs[j].draw(3, 0));
                    all[j] = rebind(&mut runs[j], &sd, &part);
                }
                parts.push(read(&runs[j].sid, j, &guess(&runs[j]), &all[j]));
            }
            all[4] = rebind(&mut runs[4], &[9; 64], &cancel(&parts));
        } else if round == 4 && replies {
            let record = runs[0].summed(&all[5]).unwrap();
            *seen.borrow_mut() = (record[288..].to_vec(), all[5].as_chunks().0.to_vec());
        }
    });
    assert_eq!(end, None);
    seen.into_inner()
}

/// A cheater that knew the pads would set fraction and t to zero, and all would certify this key.
#[test]
fn the_pad_hides_the_contribution() {
    assert!(rush(2, false, &|_| [0; 64]).0 != [0; PART]);
    assert_eq!(rush(2, false, &|k| **k.sd).0, [0; PART]);
}

/// All honest parties repeat their bytes, and the cheater does not, so the second run has another name. Strings
/// that read the run alone repeat, and the first run shows them. Strings that name the own root do not.
#[test]
fn sd_names_the_own_root() {
    for old in [false, true] {
        let first = rush(2, old, &|_| [0; 64]).1;
        assert_eq!(rush(3, old, &|k| first[k.i]).0 == [0; PART], old);
    }
}

/// Outside the model: all parties repeat their bytes, so the first run shows the strings of the second, and the
/// cheater plants fraction and t. One honest party on new bytes stops this.
#[test]
fn repeated_bytes_at_all_honest_parties_plant_a_key() {
    let first = rush(1, false, &|_| [0; 64]).1;
    assert_eq!(rush(1, false, &|k| first[k.i]).0, [0; PART]);
    assert!(rush_with(2, 3, false, &|k| first[k.i]).0 != [0; PART]);
}

/// A dealer that seals another seed under the same name moves the root of the receiver, and so its sd.
#[test]
fn another_seed_gives_another_pad() {
    run(1, &|round, runs, _, replies| {
        if round == 3 && !replies {
            let (k, zero) = (&mut runs[1], [0; ramp::SIZE]);
            let mut again = |flip: u8| {
                k.seeds[0] ^= flip;
                k.part.clear();
                (k.bind(&zero)[..64].to_vec(), **k.sd)
            };
            let (a, b, c) = (again(0), again(1), again(1));
            assert!(a == c && a.0 != b.0 && a.1 != b.1);
        }
    });
}

/// One run signs two names under two hedges, and one name under one.
#[test]
fn the_hedge_names_kid() {
    run(1, &|round, runs, _, replies| {
        if round == 1 && !replies {
            let (k, identity) = (&runs[0], secret::<32>(hash(b"pingo/enrol-identity", &[&[0; 64]])));
            let sign = |kid, rnd: &[u8; 32]| ext::sign(&identity, CONTEXT, &certifies(kid, 0), rnd);
            let (a, b) = (k.draw_on::<32>(4, &[1; 64]), k.draw_on::<32>(4, &[2; 64]));
            assert!(*a != *b);
            assert_eq!(k.signed(&[1; 64]).ok(), sign(&[1; 64], &a));
            assert_eq!(k.signed(&[2; 64]).ok(), sign(&[2; 64], &b));
            assert!(k.signed(&[2; 64]).ok() != sign(&[2; 64], &a));
        }
    });
}

#[test]
fn each_reply_has_its_length() {
    for (at, stock) in (1..5).flat_map(|at| [(at, false), (at, true)]) {
        for long in [true, false] {
            let change = |round: usize, _: &mut [KeyGen], all: &mut Vec<Vec<u8>>, replies: bool| {
                if round == at && replies {
                    let len = all[7].len();
                    all[7].resize(if long { len + 1 } else { len - 1 }, 0);
                }
            };
            assert_eq!(run_on(stock, 1, &change), Some((at, 2, Abort::Malformed)));
        }
    }
}

#[test]
fn the_relay_tests_count_and_lengths() {
    run(1, &|round, runs, sent, replies| {
        if !replies {
            let mut relay = Relay::new(&described(&runs[0])).unwrap();
            relay.round = round - 1;
            assert_eq!(relay.round(&sent[..4]).err(), Some(Abort::Refused));
            assert_eq!(relay.round(&[&sent[..], &sent[..1]].concat()).err(), Some(Abort::Refused));
            sent[4].push(0);
            assert_eq!(relay.round(sent).err(), Some(Abort::Malformed));
            sent[4].pop();
            assert!(relay.round(sent).is_ok());
        }
    });
}

/// Party 4 commits to a contribution whose image begins with q, or with q - 1.
#[test]
fn an_opened_image_lies_below_q() {
    let values = [(ring::Q - 1, None), (ring::Q, Some((4, 0, Abort::Malformed)))];
    for ((value, end), stock) in values.into_iter().flat_map(|x| [(x, false), (x, true)]) {
        let change = |round: usize, runs: &mut [KeyGen], sent: &mut Vec<Vec<u8>>, replies: bool| {
            if round == 3 && !replies {
                let (k, sd) = (&runs[4], **runs[4].sd);
                let mut part = read(&k.sid, 4, &sd, &sent[4]);
                let at = part.len() - IMAGE;
                part[at..at + 2].copy_from_slice(&value.to_le_bytes()[..2]);
                part[at + 2] = part[at + 2] & 0x80 | value.to_le_bytes()[2];
                sent[4] = rebind(&mut runs[4], &sd, &part);
            }
        };
        assert_eq!(run_on(stock, 1, &change), end);
    }
}

/// (G5) and derive: a failed piece or noise ends the run, and a store refuses the signer set.
#[test]
fn a_failed_draw_ends_the_run_and_refuses_a_signer_set() {
    for spoil in 0..3 {
        let end = run(1, &|_, runs, _, _| runs[3].s.plan.spoil = spoil);
        assert_eq!(end, (spoil > 0).then_some((2, 3, Abort::Own)));
        let mut p = plan(false);
        p.spoil = spoil;
        let record = base::record([&[1; 64]; 4], &[2; 32], &[0; ramp::SIZE], &[[0; 256]; K]);
        let store =
            Store::new(Arc::new(Group::read(&p, &[1; 64], &record).unwrap()), 0, vec![7; 32 * 6]).unwrap();
        assert_eq!(store.key(&[0, 1, 2, 3, 4], &[]).err(), (spoil > 0).then_some(Abort::Own));
    }
}

/// What the start of a run and a store say of a plan at party 0.
fn rooted(p: &Plan) -> [Option<Abort>; 2] {
    let n = p.row().base.n;
    let keys = (0..n as u8).flat_map(|i| enrol(&[i; 64])).collect();
    let s = Setup { plan: p.clone(), n, did: [1; 64], keys, seeds: Vec::new(), counts: vec![0; n * n] };
    let record = base::record([&[1; 64]; 4], &[2; 32], &[0; ramp::SIZE], &[[0; 256]; K]);
    let held = p.seeded().unwrap().iter().filter(|&&g| g & 1 == 1).count();
    let store = Store::new(Arc::new(Group::read(p, &[1; 64], &record).unwrap()), 0, vec![7; 32 * held]);
    [KeyGen::begin(s.deal().unwrap(), &[0; 64], 0, &[9; 64]).err(), store.err()]
}

/// A party forms no root above the level. Under a level that is one too low, each kind of group in turn is the only
/// one that is too large: T - f signers, a + 1 holders, a team, a group of estimates and a pair.
#[test]
fn no_root_is_formed_above_the_level() {
    let all = Plan::new(&find(Kind::Ramp, false, 9, 9).unwrap(), 5, &[]).unwrap();
    let dealt = Plan::dealt(&rows::find_dealt(5, 11).unwrap(), 3, 2).unwrap();
    let mut teams = (0..9).map(|m| 1 << m).collect::<Vec<u64>>();
    (teams[0], teams[1]) = (1 | 0b111_1111 << 9, 2 | 0b111 << 16);
    let teams = Plan::new(&find(Kind::Teams, false, 19, 9).unwrap(), 7, &teams).unwrap();
    for (mut p, level) in [(all.clone(), 5), (dealt, 3), (teams, 8)] {
        assert_eq!((p.level(), rooted(&p)), (level, [None; 2]));
        p.spoil = 3;
        assert_eq!((p.level(), rooted(&p)), (level - 1, [Some(Abort::Refused); 2]));
    }
    for (size, want) in [(5, true), (6, false)] {
        let mut p = all.clone();
        p.row_mut().estimates[2].size = size;
        assert_eq!(p.covered(&[0b11111]).unwrap(), want);
    }
    // Above N - f, each seeded group holds a cheater.
    assert_eq!(
        [all.covered(&[0b11111]).unwrap(), all.covered(&[0b111111]).unwrap(), all.covered(&[]).unwrap()],
        [true, false, false]
    );
    let mut p = all.clone();
    p.row_mut().base.t = 5;
    assert_eq!([p.covered(&[0b11]).unwrap(), p.covered(&[1]).unwrap()], [true, false]);
}

/// (G5): a rest that fails the check, here under a smaller B, ends the run at each party before any image is bound.
#[test]
fn a_failed_check_sends_nothing() {
    for (stock, i) in (0..5).flat_map(|i| [(false, i), (true, i)]) {
        let end = run_on(stock, 1, &|_, runs, _, _| runs[i].s.plan.row_mut().base.b = 550);
        assert_eq!(end, Some((2, i, Abort::Own)));
    }
}

/// (G3) compares whole digests: a kept cm that differs in one byte does not take the true coin.
#[test]
fn a_coin_must_give_each_byte_of_its_digest() {
    for at in [0, 8, 31, 63, 4 * 64 + 63] {
        let end = run(1, &|round, runs, _, replies| {
            if round == 2 && replies {
                runs[2].listed[at] ^= 1;
            }
        });
        assert_eq!(end, Some((2, 2, Abort::Test)));
    }
}

/// (G5) reads each rest: the check passes at the least B that bears all rests of a party and fails one step below,
/// and at some party the rest that needs this B is not the first.
#[test]
fn the_check_reads_each_rest() {
    for stock in [false, true] {
        let later = core::cell::Cell::new(0);
        run_on(stock, 1, &|round, runs, _, replies| {
            for k in runs.iter_mut().filter(|_| round == 3 && !replies) {
                let held = Held { sid: &k.sid, salt: &k.salt, groups: &k.held, seeds: &k.seeds };
                let (row, sets) = (*k.s.plan.row(), k.s.plan.rests(k.i).unwrap());
                let drawn = Laws::new(&row).draw(&k.s.plan, held, k.i, &sets).unwrap();
                let least = |rest: &[[i64; 256]]| {
                    let passes = |b| {
                        let d = params::derive(&params::Row { b, ..row.base });
                        shape::check(&d, rest, row.scale()).is_ok()
                    };
                    let (mut low, mut high) = (300, row.base.b);
                    while low + 1 < high {
                        let b = (low + high) / 2;
                        (low, high) = if passes(b) { (low, b) } else { (b, high) };
                    }
                    high
                };
                let each: Vec<i64> = drawn.shares.iter().map(|s| least(&s.1)).collect();
                let most = *each.iter().max().unwrap();
                later.set(later.get() + usize::from(each[0] < most));
                for (b, passes) in [(most, true), (most - 1, false)] {
                    k.s.plan.row_mut().base.b = b;
                    assert_eq!(k.check().is_ok(), passes);
                }
                k.s.plan.row_mut().base.b = row.base.b;
            }
        });
        assert!(later.get() > 0, "a later rest is the longest at some party");
    }
}

/// The masks of each party: its opening of round 3 less the fraction and the image of its carried pieces.
fn masks(stock: bool) -> Vec<(Vec<u32>, Vec<u32>)> {
    let seen = core::cell::RefCell::new(Vec::new());
    run_on(stock, 1, &|round, runs, sent, replies| {
        for k in runs.iter().filter(|_| round == 3 && !replies) {
            let (op, carried) = (read(&k.sid, k.i, &k.sd[..], &sent[k.i]), k.check().unwrap());
            let (cut, step) = (op.len() - IMAGE, if stock { 1 } else { base::inverse(1 << GRID) });
            let lift = |p: &[i64]| core::array::from_fn(|i| ring::mul(ring::reduce_signed(p[i]), step));
            let bare = image_of(&k.rho, &carried.chunks(256).map(lift).collect::<Vec<_>>());
            let sent = base::image(&op[cut..]).unwrap();
            let image = sent.as_flattened().iter().zip(bare.as_flattened()).map(|(&x, &y)| ring::sub(x, y));
            let low = wire::unpack(&op[..cut], GRID, cut * 8 / 10).unwrap();
            let low = low.iter().zip(carried.iter()).map(|(&x, &y)| x.wrapping_sub(y as u32) & 1023);
            seen.borrow_mut().push((low.collect(), image.collect()));
        }
    });
    seen.into_inner()
}

/// An opening lies under masks at nearly each place, so it does not show the image of the carried pieces, and the
/// masks of all parties cancel.
#[test]
fn contributions_lie_under_masks_that_cancel() {
    for stock in [false, true] {
        let all = masks(stock);
        assert_eq!((all.len(), all[0].0.len()), (5, if stock { 0 } else { ramp::SIZE }));
        for (low, image) in &all {
            assert!(low.iter().filter(|&&x| x == 0).count() < 20 && image.iter().all(|&x| x != 0));
        }
        assert!((0..all[0].0.len()).all(|c| all.iter().map(|m| m.0[c]).sum::<u32>() & 1023 == 0));
        assert!((0..256 * K).all(|c| all.iter().fold(0, |s, m| ring::add(s, m.1[c])) == 0));
    }
}

/// Each piece enters the key once, by its carrier: the member of rank m mod g' on a ramp, and else the least member.
#[test]
fn each_piece_has_one_carrier() {
    for (stock, carriers) in [(false, &[0, 1, 4, 0, 2, 4, 1, 2, 4, 2][..]), (true, &[0, 1, 1, 2][..])] {
        assert_eq!(plan(stock).pieces().unwrap().iter().map(|p| p.1).collect::<Vec<_>>(), carriers);
        run_on(stock, 1, &|round, runs, _, replies| {
            for k in runs.iter().filter(|_| round == 3 && !replies) {
                let held = Held { sid: &k.sid, salt: &k.salt, groups: &k.held, seeds: &k.seeds };
                let (laws, mut sum, mut x) =
                    (Laws::new(k.s.plan.row()), vec![0; ramp::SIZE], [[0; 256]; L + K]);
                for (holders, _) in k.s.plan.pieces().unwrap().into_iter().filter(|p| p.1 == k.i) {
                    assert!(laws.piece(&k.s.plan, held, holders, &mut x));
                    sum.iter_mut().zip(x.as_flattened()).for_each(|(s, &y)| *s += y as i64);
                }
                assert!(k.check().unwrap()[..] == sum[..]);
            }
        });
    }
}

/// The values same read the root of the pair, and so each seed that both ends hold: a seed that changes at one holder
/// after round 2 is seen at round 3 by this holder.
#[test]
fn same_reads_each_seed_of_the_pair() {
    for m in 0..6 {
        let end = run_on(true, 1, &|round, runs, _, replies| {
            if round == 2 && replies {
                runs[3].seeds[32 * m + 31] ^= 1;
            }
        });
        assert_eq!(end, Some((2, 3, Abort::Test)));
    }
}

/// A run starts on the large rows, and each holds the seeds that Table 2 of the proof prints.
#[test]
fn a_run_starts_on_the_large_rows() {
    let pairs = |count: u64, n: u64| {
        (0..count).map(move |m| if m + 1 < count { 3 << (2 * m) } else { (1 << n) - (1 << (2 * m)) })
    };
    let rows =
        [(Kind::Ramp, 17, 17, Vec::new(), 12_870), (Kind::Teams, 19, 9, pairs(9, 19).collect(), 18_564)];
    for (kind, n, active, lists, held) in rows {
        let row = find(kind, false, n, active).unwrap();
        let keys: Vec<_> = (0..n).map(|i| enrol(&[i as u8; 64])).collect();
        let description = describe(&Plan::new(&row, row.base.f + 1, &lists).unwrap(), &keys).unwrap();
        let k = KeyGen::start(&[1; 64], &digest(&description), 1, &description, &[0; 64]).unwrap().0;
        let dealt = (0..held).filter(|&m| k.dealers[m] == 1).map(|m| &k.seeds[32 * m..32 * m + 32]);
        let distinct: std::collections::HashSet<_> = dealt.clone().collect();
        assert_eq!((k.held.len(), distinct.len()), (held, dealt.count()));
    }
}

/// Hk of the specification.
fn hk(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let (mut s, mut out) =
        (Xof::labelled(format!("pingo/key-{label}").as_bytes()).with(&parts.concat()).finish(), vec![0; len]);
    s.squeeze(&mut out);
    out
}

fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(x, y)| x ^ y).collect()
}

/// All messages, the record and the string of a run, formed again from the lines of the specification. Only the
/// encapsulations, the draws of pieces and the signer are taken from the crates.
#[test]
fn a_run_follows_the_printed_lines() {
    for stock in [false, true] {
        let log = core::cell::RefCell::new(Vec::new());
        let kept = core::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new()));
        let end = run_on(stock, 1, &|round, runs, all, replies| {
            if !replies {
                log.borrow_mut().push(all.clone());
            }
            if round == 4 && replies {
                let carried = runs.iter().map(|k| k.check().unwrap().to_vec()).collect();
                let last = runs.iter().zip(&all[5..]).map(|(k, sds)| k.certify(sds).unwrap()).collect();
                *kept.borrow_mut() = (described(&runs[0]), carried, last);
            }
        });
        let (log, (description, carried, last)): (_, (_, Vec<Vec<i64>>, Vec<_>)) =
            (log.into_inner(), kept.into_inner());
        assert_eq!(end, None);
        let (did, groups, two) =
            (hk("description", &[&description], 64), ramp::subsets(5, 3), |i: usize| [i as u8, 0]);
        let keys = &description[description.len() - 5 * KEYS..];
        let dealer = |m: usize| (0..5).filter(|p| (groups[m] >> p) & 1 == 1).nth(m % 3).unwrap();
        let run = |i: usize| hk("run", &[&[i as u8; 64], &did, &two(i), &[1; 64]], 64);
        let draw = |i, kind: u8, x: &[u8], len| hk("draw", &[&run(i), &[kind], x], len);
        let index = |m: usize| groups[..m].iter().filter(|&&g| (g >> dealer(m)) & 1 == 1).count() as u32;
        let seeds: Vec<_> = (0..10).map(|m| draw(dealer(m), 1, &index(m).to_le_bytes(), 32)).collect();
        let coins: Vec<_> = (0..5).map(|i| draw(i, 0, &[0; 4], 64)).collect();
        let cm: Vec<_> = (0..5).map(|i| hk("coin", &[&did, &two(i), &coins[i]], 64)).collect();
        let link = |i: usize, j: usize| {
            let coins = draw(i, 2, &(j as u32).to_le_bytes(), 32).try_into().unwrap();
            let (ct, ss) = ext::encaps(&keys[KEYS * j + IDENTITY..KEYS * (j + 1)], &coins).unwrap();
            (ct.clone(), [&ct[..], &ss[..]].concat())
        };
        let sid = hk("view", &[&did, &cm.concat()], 64);
        let around = |g: u64| -> Vec<u8> {
            (0..10).filter(|&m| groups[m] & g == g).flat_map(|m| seeds[m].clone()).collect()
        };
        let root = |g: u64| hk("root", &[&sid, &g.to_le_bytes(), &around(g)], 64);
        let toss = hk("toss", &[&sid, &coins.concat()], 96);
        let (rho, salt, cut) =
            (toss[..32].try_into().unwrap(), &toss[32..], if stock { 0 } else { FRACTION });
        let (mut steps, mut t, mut entries) = (vec![0u32; cut * 8 / 10], vec![[0u32; 256]; K], Vec::new());
        for i in 0..5 {
            let (mut first, mut second) = (cm[i].clone(), coins[i].clone());
            let step = if stock { 1 } else { base::inverse(1024) };
            let lift = |p: &[i64]| core::array::from_fn(|c| ring::mul(ring::reduce_signed(p[c]), step));
            let mut image = image_of(&rho, &carried[i].chunks(256).map(lift).collect::<Vec<_>>());
            let mut low: Vec<u32> = carried[i][..steps.len()].iter().map(|&x| x as u32).collect();
            add_rows(&mut t, &image);
            steps.iter_mut().zip(&low).for_each(|(s, x)| *s = s.wrapping_add(*x) & 1023);
            for j in (0..5).filter(|&j| j != i) {
                let (pair, (ct, both)) = (1u64 << i | 1 << j, link(i, j));
                let dealt = (0..10).filter(|&m| dealer(m) == i && (groups[m] >> j) & 1 == 1);
                let dealt = dealt.map(|m| seeds[m].clone()).collect::<Vec<_>>().concat();
                let x = [&did[..], &two(i), &two(j), &cm[i], &both].concat();
                let sealed = xor(&dealt, &hk("pad", &[&x], dealt.len()));
                first.extend([ct, sealed.clone(), hk("tag", &[&x, &sealed], 32)].concat());
                second.extend(hk("same", &[&sid, &two(i), &two(j), &link(j, i).1, &root(pair)], 32));
                let mask = |label, len| hk(label, &[salt, &pair.to_le_bytes(), &root(pair)], len);
                let tries = mask("mask", 6000);
                let tries =
                    tries.chunks(3).map(|b| b[0] as u32 | (b[1] as u32) << 8 | (b[2] as u32 & 127) << 16);
                for (y, x) in image.as_flattened_mut().iter_mut().zip(tries.filter(|&x| x < ring::Q)) {
                    *y = if j > i { ring::add(*y, x) } else { ring::sub(*y, x) };
                }
                for (y, b) in low.iter_mut().zip(mask("fraction", 5632).chunks(2)) {
                    let x = b[0] as u32 | (b[1] as u32) << 8;
                    *y = if j > i { y.wrapping_add(x) } else { y.wrapping_sub(x) };
                }
            }
            let (mut op, sd) = (Vec::new(), draw(i, 3, &root(1 << i), 64));
            wire::pack(&low.iter().map(|x| x & 1023).collect::<Vec<_>>(), 10, &mut op);
            wire::pack(image.as_flattened(), 23, &mut op);
            let sealing = hk("commit", &[&sid, &two(i), &sd], 64 + op.len());
            entries.push([&sealing[..64], &xor(&op, &sealing[64..])].concat());
            assert!(
                log[0][i] == first && log[1][i] == second && log[2][i] == entries[i] && log[3][i] == sd,
                "{i}"
            );
        }
        let mut phi = vec![[0; 256]; L + K];
        phi.as_flattened_mut()
            .iter_mut()
            .zip(&steps)
            .for_each(|(p, &s)| *p = ring::mul(s, base::inverse(1024)));
        t.iter_mut().zip(image_of(&rho, &phi)).for_each(|(x, less)| ring::sub_assign(x, &less));
        let mut record = [&did[..], &sid, &hk("list", &[&sid, &entries.concat()], 64), salt, &rho].concat();
        wire::pack(&steps, 10, &mut record);
        wire::pack(t.as_flattened(), 23, &mut record);
        let kid = hk("id", &[&record], 64);
        for (i, (named, got, sig)) in last.iter().enumerate() {
            let (identity, signed) = (&keys[KEYS * i..KEYS * i + IDENTITY], [&kid[..], &two(i)].concat());
            assert!(
                named[..] == kid && *got == record && ext::verify(identity, b"pingo/certify", &signed, sig)
            );
            let own = around(1 << i);
            assert_eq!(tag(named, i, &own)[..], hk("store", &[&kid, &two(i), &own], 32));
        }
    }
}
