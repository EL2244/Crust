//! The five rounds for keys on small groups. Each refusal stands beside the same run with no change.
mod common;

use common::world::World;
use common::{Keys, files, runs};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use mldsa::{Poly, Xof};
use rime_earned::groups::run::{self, KeyGen, Next, Relay, probe};
use rime_earned::groups::{self, Use};
use rime_earned::{Abort, Row};

#[global_allocator]
static WATCH: Watch = Watch;

const SEEDS: Seeds = Seeds::Fixed("runs");
/// 7 of 10 on groups of three. Party 0 sends a point to parties 7, 8 and 9, and the others derive theirs.
const ROW: u8 = 206;
const N: usize = 10;
const POINT: usize = 640 * 7;
const OPENING: usize = 736 * 8 + 32;
const PRIME: u32 = (1 << 20) - 3;

fn row() -> Row {
    Row::find(ROW).unwrap()
}
fn made() -> runs::Keys {
    runs::Keys::make(&mut Meter::new(N), &row(), SEEDS, 1).unwrap()
}
fn flipped(x: &[u8], at: usize) -> Vec<u8> {
    let mut y = x.to_vec();
    y[at] ^= 1;
    y
}

/// What a change sees after the parties have sent in a round: the runs and their messages, and then the replies.
enum Seen<'a> {
    Sent(&'a mut [Box<KeyGen>], &'a mut [Vec<u8>]),
    Replies(&'a mut [Box<KeyGen>], &'a mut [Vec<u8>]),
}
use Seen::{Replies, Sent};
/// The round, the party and the refusal at the first stop. Round 6 is the Load.
type Stop = (usize, usize, Abort);

fn play(mut change: impl FnMut(usize, Seen)) -> Result<runs::Keys, Stop> {
    let (own, description) = runs::enrolled(&row(), SEEDS);
    let start = |i: usize| KeyGen::start(&own[i], &description, 1, &SEEDS.get("run", i, 0)).unwrap();
    let (mut all, mut sent): (Vec<_>, Vec<_>) = (0..N).map(start).unzip();
    let (mut relay, mut disks, host_keys) = (Relay::new(&description).unwrap(), Vec::new(), vec![[9; 32]; N]);
    for round in 1..5 {
        change(round, Sent(&mut all, &mut sent));
        let mut replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        change(round, Replies(&mut all, &mut replies));
        for (i, k) in std::mem::take(&mut all).into_iter().enumerate() {
            match k.reply(&replies[i]).map_err(|e| (round + 1, i, e))? {
                Next::Round(k, out) => (all.push(k), sent.push(out)).0,
                Next::Certified(done) => {
                    assert_eq!(usize::from(done.party()), i);
                    assert_eq!(done.string(&[0; 32]).err(), Some(Abort::Refused));
                    disks.push((*done.kid(), done.string(&host_keys[i]).unwrap().bytes().to_vec()));
                    sent.push(done.release());
                }
            }
        }
    }
    let certificate = relay.round(&sent).unwrap().swap_remove(0);
    for (i, (kid, string)) in disks.iter().enumerate() {
        run::load(&description, kid, i as u16, string, &host_keys[i], &certificate).map_err(|e| (6, i, e))?;
    }
    let ((record, kid), strings) = (relay.record().unwrap(), disks.into_iter().map(|d| d.1).collect());
    Ok(runs::Keys { description, kid, record, certificate, strings, host_keys })
}
fn stop(change: impl FnMut(usize, Seen)) -> Option<Stop> {
    play(change).err()
}
/// The place of the point for party j, from 7 on, in the third message of party 0.
fn point(j: usize) -> usize {
    64 + 32 * 6 + (POINT + 32) * (j - 7)
}
/// Party 0 sends party 9 other bytes, under a tag that fits them.
fn send_other(all: &[Box<KeyGen>], sent: &mut [Vec<u8>], change: impl Fn(&mut [u8])) {
    let at = point(9);
    change(&mut sent[0][at..at + POINT]);
    let tag = probe::agree(&all[0], 9, &sent[0][at..at + POINT]);
    sent[0][at + POINT..at + POINT + 32].copy_from_slice(&tag);
}
/// Whether a set signs within a number of sessions.
fn signs(keys: &runs::Keys, set: u64, sessions: usize) -> bool {
    let (mut w, meter) =
        (World::new(&Keys::Runs(keys.clone()), &files::stored(), SEEDS, 1), &mut Meter::new(N));
    let gid = w.gid();
    w.meet(set);
    common::world::ids(set).into_iter().for_each(|i| w.host(i).approve_message(&gid, b"", b"m"));
    (0..sessions).any(|_| {
        w.fill(meter, set).unwrap();
        w.finish(meter, set, b"", b"m").unwrap().is_some()
    })
}

#[test]
fn sets_sign_under_keys_of_runs() {
    for row in [205, 206] {
        let keys = runs::Keys::make(&mut Meter::new(N), &Row::find(row).unwrap(), SEEDS, 1).unwrap();
        let mut w = World::new(&Keys::Runs(keys), &files::stored(), SEEDS, 1);
        for set in [0b0001111111, 0b1111111000, 0b1011011011] {
            w.sign(&mut Meter::new(N), set, b"", b"m").unwrap();
        }
        // New processes load the same strings.
        w.crash(w.everyone());
        w.sign(&mut Meter::new(N), 0b1111100011, b"", b"again").unwrap();
    }
}

#[test]
fn any_t_shares_give_one_short_value() {
    let mut shares = Vec::new();
    let watch = |round, seen: Seen| match seen {
        Sent(all, _) if round == 4 => shares = all.iter().map(|k| probe::share(k)).collect(),
        _ => {}
    };
    assert_eq!(stop(watch), None);
    let at = |from: usize, count: usize| {
        let places: Vec<u32> = (from as u32 + 1..).take(count).collect();
        probe::through(&places, &shares[from..from + count], 0)
    };
    assert!(at(0, 7) == at(3, 7) && at(0, 7) == at(0, 10) && at(0, 6) != at(0, 7));
    assert!(at(0, 7).iter().flatten().all(|&x| x < 128 || x > PRIME - 128));
}

#[test]
fn two_differences_between_draws_do_not_cancel() {
    let (a, mut b) = ([[0; 256]; 2], [[0; 256]; 2]);
    (b[0][0], b[1][7]) = (1, 1);
    assert!(probe::apart(&a, &b) && !probe::apart(&b, &b));
}

#[test]
fn each_list_and_each_place_is_tested() {
    // A changed own entry, ciphertext, box, tag, coin, value same, value agree or opening, in the reply to party 2.
    let places = [
        (1, 64 * 2, Abort::Nobody),
        (1, 64 * 3, Abort::Nobody),
        (1, 64 * N + 5, Abort::Nobody),
        (1, 64 * N + 1568 + 5, Abort::Nobody),
        (2, 0, Abort::Nobody),
        (2, 64 * 2, Abort::Nobody),
        (2, 64 * N - 1, Abort::Nobody),
        (2, 64 * N, Abort::Nobody),
        (2, 64 * N + 32 * 9 - 1, Abort::Nobody),
        (3, 64 * 2, Abort::Nobody),
        (3, 64 * N, Abort::Nobody),
        (4, 0, Abort::Nobody),
        (4, OPENING * 3 - 1, Abort::Nobody),
        (4, OPENING * N - 1, Abort::Nobody),
    ];
    for (when, at, why) in places {
        let change = |round, seen: Seen| match seen {
            Replies(_, replies) if round == when => replies[2][at] ^= 1,
            _ => {}
        };
        assert_eq!(stop(change), Some((when + 1, 2, why)), "{when} {at}");
    }
    for when in [1, 3] {
        let last = |round, seen: Seen| match seen {
            Replies(_, replies) if round == when => *replies[2].last_mut().unwrap() ^= 1,
            _ => {}
        };
        assert_eq!(stop(last), Some((when + 1, 2, Abort::Nobody)));
    }
    for when in 1..5 {
        for more in [false, true] {
            let change = |round, seen: Seen| match seen {
                Replies(_, r) if round == when => r[0].resize(r[0].len() + 2 * usize::from(more) - 1, 0),
                _ => {}
            };
            assert_eq!(stop(change), Some((when + 1, 0, Abort::Malformed)));
        }
    }
}

#[test]
fn unequal_seeds_sums_and_reflected_tags_are_seen() {
    for (when, party, fault, seen_in) in [(1, 0, 5, 3), (3, 4, 6, 4)] {
        let change = |round, seen: Seen| match seen {
            Sent(all, _) if round == when => {
                probe::fault(&mut all[party], fault);
                probe::reseal(&mut all[party]);
            }
            _ => {}
        };
        assert_eq!(stop(change), Some((seen_in, party, Abort::Nobody)));
    }
    // Parties 0 and 5 derive each other's points, so only the direction parts their tags.
    for when in [2, 3] {
        let mut own = Vec::new();
        let reflect = |round, seen: Seen| match seen {
            Sent(_, sent) if round == when => own = sent[0][64 + 32 * 4..64 + 32 * 5].to_vec(),
            Replies(_, replies) if round == when => {
                let at = 64 * N + 32 * 4 + if when == 3 { 3 * POINT } else { 0 };
                replies[0][at..at + 32].copy_from_slice(&own);
            }
            _ => {}
        };
        assert_eq!(stop(reflect), Some((when + 1, 0, Abort::Nobody)));
    }
}

#[test]
fn a_point_is_bound_to_its_tag_and_lies_below_the_prime() {
    let moved = |round, seen: Seen| match seen {
        Sent(_, sent) if round == 3 => sent[0][point(9) + POINT - 1] ^= 1,
        _ => {}
    };
    assert_eq!(stop(moved), Some((4, 9, Abort::Nobody)));
    for (low, due) in [(0xfc, None), (0xfd, Some((4, 9, Abort::Nobody)))] {
        let edge = |round, seen: Seen| match seen {
            Sent(all, sent) if round == 3 => send_other(all, sent, |e| {
                e[..2].copy_from_slice(&[low, 0xff]);
                e[2] |= 15;
            }),
            _ => {}
        };
        assert_eq!(stop(edge), due);
    }
}

#[test]
fn each_value_of_a_point_lies_below_the_prime() {
    for at in [2, 256 * 3 + 100, 256 * 7 - 2] {
        let edge = |round, seen: Seen| match seen {
            Sent(all, sent) if round == 3 => send_other(all, sent, |e| {
                e[5 * at / 2..5 * at / 2 + 2].copy_from_slice(&[0xfd, 0xff]);
                e[5 * at / 2 + 2] |= 15;
            }),
            _ => {}
        };
        assert_eq!(stop(edge), Some((4, 9, Abort::Nobody)), "{at}");
    }
}

/// An opening with a value of q, under a commitment that fits it.
#[test]
fn an_image_lies_below_q() {
    for (low, due) in [(0u8, false), (1, true)] {
        let mut op = Vec::new();
        let edge = |round, seen: Seen| match seen {
            Replies(all, replies) if round == 3 => {
                op = probe::opening(&all[9]);
                (op[0], op[1], op[2]) = (low, 0xe0, op[2] | 0x7f);
                let com = probe::commitment(&all[9], &op);
                replies[..9].iter_mut().for_each(|r| r[64 * 9..64 * N].copy_from_slice(&com));
            }
            Replies(_, replies) if round == 4 => {
                replies[..9].iter_mut().for_each(|r| r[OPENING * 9..].copy_from_slice(&op));
            }
            _ => {}
        };
        // The twin passes round 5, and party 9 has then certified another record.
        assert_eq!(stop(edge), Some(if due { (5, 0, Abort::Nobody) } else { (6, 0, Abort::Nobody) }));
    }
}

/// No test sees a point off the polynomial. The key is certified, and only sets without its receiver sign.
#[test]
fn limit_a_false_point_bars_its_receiver() {
    let off = |round, seen: Seen| match seen {
        Sent(all, sent) if round == 3 => send_other(all, sent, |e| e.fill(0)),
        _ => {}
    };
    let keys = play(off).unwrap();
    assert!(signs(&keys, 0b0001111111, 60));
    assert!(!signs(&keys, 0b1000111111, 30));
}

#[test]
fn two_lists_of_commitments_give_two_records() {
    let other = |round, seen: Seen| match seen {
        Replies(all, replies) if round == 3 => {
            let op = flipped(&probe::opening(&all[0]), OPENING - 1);
            replies[5][..64].copy_from_slice(&probe::commitment(&all[0], &op));
        }
        Replies(_, replies) if round == 4 => replies[5][OPENING - 1] ^= 1,
        _ => {}
    };
    assert_eq!(stop(other), Some((6, 0, Abort::Nobody)));
}

#[test]
fn a_fault_before_the_store_or_in_a_draw_is_seen() {
    // The guard stands from round 1 on. The list comes with round 2 and the opening with round 3.
    let early = (1..3).flat_map(|w| [1, 2, 3, 4].map(|f| (w, f)));
    let more = (1..5).flat_map(|w| (9..18 + w.min(3) - 1).map(move |f| (w, f as u8)));
    for (when, fault) in early.chain(more) {
        let change = |round, seen: Seen| match seen {
            Sent(all, _) if round == when => probe::fault(&mut all[1], fault),
            _ => {}
        };
        assert_eq!(stop(change), Some((when + 1, 1, Abort::Fault)), "{when} {fault}");
    }
    for (when, fault) in (3..5).flat_map(|w| [0, 1, 2, 3, 4, 7, 8].map(|f| (w, f))) {
        let change = |round, seen: Seen| match seen {
            Sent(all, _) if round == when => probe::fault(&mut all[1], fault),
            _ => {}
        };
        assert_eq!(stop(change), Some((when + 1, 1, Abort::Fault)), "{when} {fault}");
    }
    // The guard comes before the reply is read, so a short reply hides no fault.
    for (when, bent) in (1..5).flat_map(|w| [(w, false), (w, true)]) {
        let change = |round, seen: Seen| match seen {
            Sent(all, _) if round == when && bent => probe::fault(&mut all[1], 1),
            Replies(_, replies) if round == when => drop(replies[1].pop()),
            _ => {}
        };
        let due = if bent { Abort::Fault } else { Abort::Malformed };
        assert_eq!(stop(change), Some((when + 1, 1, due)), "{when}");
    }
    for bend in 1..5 {
        let change = |round, seen: Seen| match seen {
            Sent(all, _) if round == 2 => probe::bend(&mut all[6], bend),
            _ => {}
        };
        assert_eq!(stop(change), Some((3, 6, Abort::Fault)));
    }
}

/// Party 0 draws first in round 3: the noise and the copy of its part, Drawn, the sums, and part and Drawn again.
#[test]
fn a_failed_draw_in_round_3_is_seen_at_each_place() {
    use rime_earned::hooks::fail_draw;
    let mut all = 0;
    let count = |round, seen: Seen| match seen {
        Replies(..) if round == 2 => drop(fail_draw(u64::MAX)),
        Sent(..) if round == 3 => all = fail_draw(u64::MAX),
        _ => {}
    };
    assert_eq!(stop(count), None);
    let own = all / N as u64 - 9;
    for n in (0..own).step_by(17).chain([1, own / 2 - 3, own / 2, own / 2 + 3, own / 2 + 9]) {
        let fail = |round, seen: Seen| {
            if matches!(seen, Replies(..)) && round == 2 {
                fail_draw(n);
            }
        };
        assert_eq!(stop(fail), Some((3, 0, Abort::Fault)), "{n} of {own}");
    }
    fail_draw(u64::MAX);
}

#[test]
fn a_run_drops_each_secret_after_its_last_use() {
    let watch = |round, seen: Seen| {
        if let Sent(all, _) = seen {
            assert_eq!(probe::dropped(&all[3]), [round > 1, round > 2, round > 2, round > 3]);
        }
    };
    assert_eq!(stop(watch), None);
}

/// Each polynomial of the image and of a point goes under its mask.
#[test]
fn images_and_points_are_covered() {
    let values = |b: &[u8], bits: u32, count: usize| -> Vec<Poly> {
        (0..count).map(|l| mldsa::encode::unpack(b, 32 * bits as usize * l, bits)).collect()
    };
    let apart =
        |a: &[Poly], b: &[Poly]| a.iter().zip(b).all(|(x, y)| (0..256).filter(|&c| x[c] == y[c]).count() < 2);
    let mut centre = [0; 64];
    let watch =
        |round, seen: Seen| match seen {
            Sent(all, _) if round == 2 => centre = probe::centre(&all[0]),
            Sent(all, sent) if round == 3 => {
                let k = &all[0];
                assert!(apart(&probe::bare(k, &centre, 7).0, &values(&probe::opening(k), 23, 8)));
                // Both ends of a pair read one stream for each direction, and the two differ.
                assert!(probe::derived(k, 0, 5) == probe::derived(&all[5], 0, 5));
                assert!(apart(&probe::derived(k, 0, 5), &probe::derived(k, 5, 0)));
                assert!(probe::bare(k, &centre, 6).1 == probe::derived(k, 0, 6));
                for j in 7..N {
                    let (due, cover) = (probe::bare(k, &centre, j).1, probe::derived(k, 0, j));
                    let got = values(&sent[0][point(j)..], 20, 7);
                    assert!(apart(&due, &got));
                    assert!((0..256 * 7).all(|c| (due[c / 256][c % 256] + cover[c / 256][c % 256]) % PRIME
                        == got[c / 256][c % 256]));
                }
            }
            _ => {}
        };
    assert_eq!(stop(watch), None);
}

/// A try of p' or more is drawn again, and the largest value below it is kept.
#[test]
fn values_below_the_prime_come_by_rejection() {
    let xof = |x: u32| Xof::labelled(b"test").with(&x.to_le_bytes());
    let tries = |x: u32| {
        let mut stream = xof(x).finish();
        (0..300).map(move |_| u32::from_le_bytes([stream.byte(), stream.byte(), stream.byte() & 15, 0]))
    };
    for edge in [PRIME - 1, PRIME] {
        let x = (0..).find(|&x| tries(x).take(256).any(|v| v == edge)).unwrap();
        let due: Vec<u32> = tries(x).filter(|&v| v < PRIME).take(256).collect();
        assert!(probe::below(xof(x))[..] == due);
    }
}

#[test]
fn a_run_starts_on_a_description_for_runs_alone() {
    let (own, good) = runs::enrolled(&row(), SEEDS);
    let begin = |seed: &[u8; 64], d: &[u8], count, fresh| KeyGen::start(seed, d, count, &fresh).err();
    assert_eq!((begin(&own[2], &good, 1, [1; 64]), begin(&own[2], &good, 1 << 20, [1; 64])), (None, None));
    for (count, fresh) in [(0, [1; 64]), ((1 << 20) + 1, [1; 64]), (1, [0; 64]), (1, own[2])] {
        assert_eq!(begin(&own[2], &good, count, fresh), Some(Abort::Refused));
    }
    // A seed that is not listed, an erased seed, and one of the two own keys at another place.
    assert_eq!(begin(&[5; 64], &good, 1, [1; 64]), Some(Abort::Fault));
    assert_eq!(begin(&[0; 64], &good, 1, [1; 64]), Some(Abort::Fault));
    let (mut crossed, at) = (good.clone(), good.len() - 4160 * N);
    for b in 0..2592 {
        crossed.swap(at + 4160 * 2 + b, at + 4160 * 3 + b);
    }
    assert_eq!(
        (begin(&own[2], &crossed, 1, [1; 64]), Relay::new(&crossed).err()),
        (Some(Abort::Fault), None)
    );
    // The count, the bytes and the description enter the draws of the run.
    let first = |i: usize, d: &[u8], count, fresh| {
        probe::centre(&KeyGen::start(&own[i], d, count, &fresh).unwrap().0)
    };
    let keys: Vec<_> = own.iter().map(|s| groups::enrol(s).unwrap()).collect();
    let second = groups::describe(&row(), &Use::Runs, 1, &keys);
    let base = first(2, &good, 1, [1; 64]);
    assert_eq!(base, first(2, &good, 1, [1; 64]));
    for other in [first(2, &good, 2, [1; 64]), first(2, &good, 1, [2; 64]), first(2, &second, 1, [1; 64])] {
        assert_ne!(base, other);
    }
    // A description for a deal, and the versions of Glaze.
    let dealt = groups::describe(&row(), &Use::Deal(groups::dealer_key(&[3; 64]).unwrap()), 0, &keys);
    assert_eq!(
        (begin(&own[2], &dealt, 1, [1; 64]), Relay::new(&dealt).err()),
        (Some(Abort::Refused), Some(Abort::Refused))
    );
    for version in 1..5 {
        let mut d = good.clone();
        d[0] = version;
        assert_eq!(
            (begin(&own[2], &d, 1, [1; 64]), Relay::new(&d).err()),
            (Some(Abort::Malformed), Some(Abort::Malformed))
        );
    }
}

#[test]
fn records_and_certificates_are_tested() {
    let k = made();
    let verify = |r: &[u8], c: &[u8]| run::group(&k.description, &probe::kid(r), r, c).err();
    assert_eq!(verify(&k.record, &k.certificate), None);
    assert_eq!(*k.group().gid(), k.kid);
    assert_eq!(run::group(&k.description, &[0; 64], &k.record, &k.certificate).err(), Some(Abort::Refused));
    for j in 0..N {
        assert_eq!(verify(&k.record, &flipped(&k.certificate, 4627 * j + 70)), Some(Abort::Nobody));
    }
    // Each signature is a stock one, on kid and the number of its party.
    let keys = &k.description[k.description.len() - 4160 * N..];
    for (j, sig) in k.certificate.chunks(4627).enumerate() {
        let text = [&k.kid[..], &(j as u16).to_le_bytes()].concat();
        harness::stock::assert_verifies(&keys[4160 * j..4160 * j + 2592], b"glaze/certify", &text, sig);
    }
    let mut turned = k.certificate.clone();
    turned.rotate_left(4627);
    assert_eq!(verify(&k.record, &turned), Some(Abort::Nobody));
    assert_eq!(verify(&flipped(&k.record, 0), &k.certificate), Some(Abort::Refused));
    for at in [64, 128, 192, 256, 288] {
        assert_eq!(verify(&flipped(&k.record, at), &k.certificate), Some(Abort::Nobody));
        let under_true_kid = run::group(&k.description, &k.kid, &flipped(&k.record, at), &k.certificate);
        assert_eq!(under_true_kid.err(), Some(Abort::Refused));
    }
    // An image of zeros, a value of q beside q - 1, and other lengths.
    let zero = [&k.record[..288], &vec![0; k.record.len() - 288][..]].concat();
    assert_eq!(verify(&zero, &k.certificate), Some(Abort::Malformed));
    for (low, why) in [(0, Abort::Nobody), (1, Abort::Malformed)] {
        let mut edge = k.record.clone();
        (edge[288], edge[289], edge[290]) = (low, 0xe0, edge[290] | 0x7f);
        assert_eq!(verify(&edge, &k.certificate), Some(why));
    }
    assert_eq!(verify(&k.record[1..], &k.certificate), Some(Abort::Malformed));
    assert_eq!(verify(&[&k.record[..], &[0]].concat(), &k.certificate), Some(Abort::Malformed));
    assert_eq!(verify(&k.record, &k.certificate[4627..]), Some(Abort::Malformed));
    assert_eq!(verify(&k.record, &[&k.certificate[..], &[0]].concat()), Some(Abort::Malformed));
}

#[test]
fn strings_are_tested() {
    let k = made();
    let (string, host_key) = (&k.strings[1], &k.host_keys[1]);
    let load = |i, s: &[u8], g: &[u8; 32]| run::load(&k.description, &k.kid, i, s, g, &k.certificate).err();
    assert_eq!((load(1, string, host_key), load(2, string, host_key)), (None, Some(Abort::Refused)));
    assert_eq!(
        (load(1, string, &k.host_keys[2]), load(1, string, &[0; 32])),
        (Some(Abort::Fault), Some(Abort::Fault))
    );
    for at in [0, 2, 2 + k.record.len(), string.len() - 40, string.len() - 1] {
        assert_eq!(load(1, &flipped(string, at), host_key), Some(Abort::Fault));
    }
    assert_eq!(load(1, &string[..string.len() - 1], host_key), Some(Abort::Malformed));
    assert_eq!(load(1, &[&string[..], &[0]].concat(), host_key), Some(Abort::Malformed));
    let half = &k.certificate[..4627 * 9];
    assert_eq!(run::load(&k.description, &k.kid, 1, string, host_key, half).err(), Some(Abort::Malformed));
    let false_one = flipped(&k.certificate, 4627 * 9 + 70);
    assert_eq!(run::load(&k.description, &k.kid, 1, string, host_key, &false_one).err(), Some(Abort::Nobody));
    // Beside a false or short certificate a changed string is still a fault.
    for certificate in [&false_one[..], half] {
        let changed = flipped(string, string.len() - 200);
        let got = run::load(&k.description, &k.kid, 1, &changed, host_key, certificate);
        assert_eq!(got.err(), Some(Abort::Fault));
    }
    assert_eq!(
        run::load(&k.description, &[0; 64], 1, string, host_key, &k.certificate).err(),
        Some(Abort::Refused)
    );
    // Under a true keyed tag: the same string, a changed body, tag, record or party, and the kind of a deal.
    let (bare, at) = (&string[..string.len() - 32], 2 + k.record.len());
    let sealed = |i, s: &[u8]| load(i, &probe::seal(host_key, 1, s), host_key);
    assert_eq!(sealed(1, bare), None);
    assert_eq!(
        (sealed(1, &flipped(bare, at)), sealed(1, &flipped(bare, bare.len() - 1))),
        (Some(Abort::Fault), Some(Abort::Fault))
    );
    assert_eq!(sealed(1, &flipped(bare, 2 + 128)), Some(Abort::Refused));
    assert_eq!(load(1, &probe::seal(host_key, 2, bare), host_key), Some(Abort::Fault));
    let body = &bare[at..bare.len() - 32];
    assert_eq!(sealed(1, &probe::string(&k.kid, 1, &k.record, body)), None);
    assert_eq!(sealed(2, &probe::string(&k.kid, 2, &k.record, body)), Some(Abort::Refused));
    assert_eq!(sealed(10, &probe::string(&k.kid, 10, &k.record, body)), Some(Abort::Malformed));
    assert_eq!(sealed(1, &probe::string(&k.kid, 1, &k.record, &flipped(body, 0))), Some(Abort::Fault));
    let mut other = bare.to_vec();
    other[0] = 2;
    assert_eq!(sealed(2, &other), Some(Abort::Fault));
}

/// The calls for a deal read no store of a run, under either name of its record, and Load of a run needs its own use.
#[test]
fn a_string_of_a_run_is_no_deal() {
    let k = made();
    let (string, host_key, at) = (&k.strings[1], &k.host_keys[1], 2 + k.record.len());
    let (inner, name) = probe::inner(&k.description, &k.record);
    let as_deal = probe::seal(host_key, 2, &[&inner[..], &string[at..string.len() - 64]].concat());
    for kid in [k.kid, name] {
        assert_eq!(groups::load(&k.description, &kid, 1, &as_deal, host_key).err(), Some(Abort::Refused));
        assert_eq!(groups::group(&k.description, &kid, &inner).err(), Some(Abort::Refused));
    }
    let keys: Vec<_> =
        k.description[k.description.len() - 4160 * N..].chunks(4160).map(<[u8]>::to_vec).collect();
    let dealt = groups::describe(&row(), &Use::Deal(groups::dealer_key(&[3; 64]).unwrap()), 0, &keys);
    assert_eq!(groups::load(&dealt, &name, 1, &as_deal, host_key).err(), Some(Abort::Refused));
    assert_eq!(run::load(&dealt, &k.kid, 1, string, host_key, &k.certificate).err(), Some(Abort::Refused));
    assert_eq!(run::group(&dealt, &k.kid, &k.record, &k.certificate).err(), Some(Abort::Refused));
    // The inner name is no name of the key.
    assert_eq!(
        run::load(&k.description, &name, 1, string, host_key, &k.certificate).err(),
        Some(Abort::Refused)
    );
}

/// The Load of a run reads no string of a deal, also inside the frame of a run.
#[test]
fn a_string_of_a_deal_is_no_run() {
    let (k, dealt) = (made(), common::groups::Keys::make(&mut Meter::new(N), &row(), SEEDS, 1).unwrap());
    let (string, host_key) = (&dealt.strings[1], &dealt.host_keys[1]);
    assert!(groups::load(&dealt.description, &dealt.kid, 1, string, host_key).is_ok());
    for d in [&dealt.description, &k.description] {
        assert!(run::load(d, &dealt.kid, 1, string, host_key, &k.certificate).is_err());
    }
    let body = &string[dealt.record.len()..string.len() - 32];
    let framed = probe::seal(host_key, 1, &probe::string(&k.kid, 1, &k.record, body));
    assert_eq!(
        run::load(&k.description, &k.kid, 1, &framed, host_key, &k.certificate).err(),
        Some(Abort::Refused)
    );
}

/// Enrolments are those of Glaze's key generation, whose calls refuse this version.
#[test]
fn glaze_refuses_a_description_of_this_form() {
    use glaze_keygen::run as theirs;
    let (own, ours) = runs::enrolled(&row(), SEEDS);
    let keys: Vec<_> = own.iter().map(glaze_keygen::store::enrol).collect();
    assert!(ours.ends_with(&keys.concat()));
    let list = glaze_joined::keys::List::new(&[148], &[]).unwrap();
    let third = theirs::groups::describe(&list, &keys).unwrap();
    assert!(theirs::groups::Relay::new(&third).is_ok() && theirs::groups::Relay::new(&ours).is_err());
    assert!(theirs::Relay::new(&ours).is_err() && theirs::formed::Relay::new(&ours).is_err());
    assert!(theirs::groups::KeyGen::start(&own[2], 2, &ours, 1, &[1; 64]).is_err());
    assert_eq!(Relay::new(&third).err(), Some(Abort::Malformed));
    assert_eq!(KeyGen::start(&own[2], &third, 1, &[1; 64]).err(), Some(Abort::Malformed));
}

#[test]
fn the_relay_tests_counts_lengths_and_turns() {
    let (own, description) = runs::enrolled(&row(), SEEDS);
    let first = |i: usize| KeyGen::start(&own[i], &description, 1, &[1; 64]).unwrap().1;
    let (mut relay, mut sent) = (Relay::new(&description).unwrap(), (0..N).map(first).collect::<Vec<_>>());
    assert_eq!(relay.round(&sent[1..]).err(), Some(Abort::Refused));
    sent[4].push(0);
    assert_eq!(relay.round(&sent).err(), Some(Abort::Malformed));
    sent[4].pop();
    assert!(relay.round(&sent).is_ok());
    for (round, length) in [(2, 64 + 9 * 32), (3, 64 + 9 * 32 + 3 * POINT), (4, OPENING), (5, 4627)] {
        assert_eq!(relay.record().err(), Some(if round < 5 { Abort::Refused } else { Abort::Nobody }));
        assert_eq!(relay.round(&vec![vec![0; length - 1]; N]).err(), Some(Abort::Malformed));
        assert!(relay.round(&vec![vec![0; length]; N]).is_ok());
    }
    assert_eq!(relay.round(&vec![vec![0; 4627]; N]).err(), Some(Abort::Refused));
}

#[test]
fn each_change_is_refused_or_borne() {
    let file = files::stored();
    let go = |meter: &mut Meter, seeds| {
        let keys = Keys::with_no_dealer(meter, 205, seeds, 1)?;
        let mut w = World::new(&keys, &file, seeds, 0);
        w.sign(&mut Meter::new(N), w.last_set(), b"", b"a message").map_err(|e| format!("{e:?}"))
    };
    campaign(|| Meter::new(N), go).assert_clean();
}

/// Bytes and times of a run at the sizes of the rows.
#[test]
#[ignore = "prints measurements"]
fn measure() {
    for number in [205, 206, 109, 113, 110] {
        let row = Row::find(number).unwrap();
        let mut meter = Meter::new(row.parties());
        let keys = runs::Keys::make(&mut meter, &row, SEEDS, 1).unwrap();
        meter.store(keys.stored());
        let start = std::time::Instant::now();
        drop(keys.signer(0));
        let setting = harness::Setting::new(row.threshold(), row.parties(), row.threshold() - 1);
        harness::bench::report("rime-earned", &setting.with("row", number.into()), &[meter]);
        println!("row {number}: string {} B, load {:?}", keys.strings[0].len(), start.elapsed());
    }
}
