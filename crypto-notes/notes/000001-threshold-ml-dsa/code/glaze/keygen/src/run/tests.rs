//! Cheats that need the state of a run. Each is refused beside a twin that passes: the same run with no cheat, or the
//! same cheat where the test that stops it is made to pass.
#[allow(dead_code)]
#[path = "../../tests/common/mod.rs"]
mod common;

use super::*;
use crate::Alone;
use crate::store::Store;
use harness::seed::Seeds as Named;

const N: usize = 7;
const ALL: [usize; N] = [0, 1, 2, 3, 4, 5, 6];
const SET: [usize; 5] = [0, 1, 2, 3, 4];

/// A group of 5 of 7 on rows 1 and 101. With centred set, it takes the paths of large keys (module lab).
struct Rig {
    own: Vec<[u8; 64]>,
    description: Vec<u8>,
    centred: bool,
}

/// What a change sees in a round: the runs and their messages, and then the replies.
enum Seen<'a> {
    Sent(&'a mut [KeyGen], &'a mut [Vec<u8>]),
    Replies(&'a mut [KeyGen], &'a [Vec<u8>], &'a mut [Vec<u8>]),
}
use Seen::{Replies, Sent};

/// The records, the stored strings and the certificate.
struct End(Vec<Vec<u8>>, Vec<Zeroizing<Vec<u8>>>, Vec<u8>);

/// The first refusal, with its round and party.
type Stop = (usize, usize, Abort);

impl Rig {
    fn new(sets: &[u32], centred: bool) -> Rig {
        let (own, description) = common::enrolled(&common::list(&[1, 101], sets), Named::Fixed("rig"));
        Rig { own, description, centred }
    }

    fn setup(&self) -> Setup {
        if self.centred { crate::lab::setup(&self.description) } else { Setup::read(&self.description) }
            .unwrap()
    }

    /// Runs all parties, each on bytes of its own value.
    fn run(&self, fresh: [u8; N], mut change: impl FnMut(usize, Seen)) -> Result<End, Stop> {
        let start = |i: usize| KeyGen::begin(self.setup(), &self.own[i], i, 1, &[fresh[i]; 64]).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..N).map(start).unzip();
        let (mut relay, mut end) = (Relay::on(self.setup()), End(Vec::new(), Vec::new(), Vec::new()));
        for round in 1..5 {
            change(round, Sent(&mut runs, &mut sent));
            let mut replies = relay.round(&sent).unwrap();
            change(round, Replies(&mut runs, &sent, &mut replies));
            sent.clear();
            for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
                match k.reply(&replies[i], &Alone).map_err(|e| (round, i, e))? {
                    Next::Send(k, out) => (runs.push(*k), sent.push(out)).0,
                    Next::Certify { record, stored, message } => {
                        (end.0.push(record), end.1.push(stored), sent.push(message)).0
                    }
                }
            }
        }
        end.2 = relay.round(&sent).unwrap().swap_remove(0);
        assert_eq!(relay.round(&sent).err(), Some(Abort::Refused));
        Ok(end)
    }

    fn stop(&self, change: impl FnMut(usize, Seen)) -> Option<Stop> {
        self.run([1; N], change).err()
    }

    fn load(&self, end: &End, i: usize) -> Result<Store, Abort> {
        store::loaded(self.setup(), (&store::kid(&end.0[i]), i), &end.1[i], &end.2)
    }

    /// The polynomials of a record: u_0 if the key is recentred, then t.
    fn opened(record: &[u8]) -> Vec<Poly> {
        store::unpack(&record[288..]).unwrap()
    }

    /// Whether SET signs on row 101, once mend has changed the keys.
    fn signs(&self, end: &End, mend: impl Fn(&mut [store::Keys])) -> bool {
        let key = |&i: &usize| self.load(end, i).unwrap().keys(&[(101, &SET)], &Alone).unwrap();
        let mut keys: Vec<_> = SET.iter().map(key).collect();
        mend(&mut keys);
        let (row, proof) = (glaze::list::row(101).unwrap(), glaze_proof::Params::level192());
        let public = self.load(end, 0).unwrap().record().public();
        let group = glaze::dealer::group_listed(row.number, proof, public, None, None).unwrap();
        let mut group = std::sync::Arc::into_inner(group).unwrap();
        let centre = Rig::opened(&end.0[0]).iter().take(11).map(|p| p.map(i64::from)).collect();
        let parts = group.parts();
        (*parts.centre, *parts.per_block) = (self.centred.then_some(centre), 2);
        common::sign_quickly(&group.into(), keys, 3, Named::Fixed("sign")).is_some()
    }
}

/// A short vector that a cheater knows.
fn short() -> Vec<Poly> {
    (0..11)
        .map(|j| core::array::from_fn(|c| ring::from_signed((7 * j + c * c % 11) as i32 % 9 - 4)))
        .collect()
}

/// Whether one who knows the short vector signs alone under the key of this record, by FIPS 204.
fn forges(store: &Store) -> bool {
    let (public, s, set) = (store.record().public(), short(), mldsa::Set::MlDsa65);
    let mut parts = mldsa::encode::sk_decode(set, &vec![0; set.sk_len()]);
    (parts.rho, parts.tr) = (public.rho, public.tr);
    (0..5).for_each(|j| parts.s1[j] = s[j]);
    (0..6).for_each(|j| (parts.s2[j], parts.t0[j]) = (s[5 + j], glaze::fips::reduce(&public.t0[j])));
    let (mut sk, mut sig) = (vec![0; set.sk_len()], vec![0; set.sig_len()]);
    mldsa::encode::sk_encode(set, &parts, &mut sk);
    mldsa::sign(set, &sk, &[], b"never approved", &[0; 32], &mut sig)
        && harness::stock::verifies(&public.pk, &[], b"never approved", &sig)
}

/// Adds a vector to the polynomials of an opening from place at on.
fn shift(opening: &mut [u8], at: usize, by: &[Poly]) {
    let end = opening.len() - 32;
    let (mut parts, mut out) = (store::unpack(&opening[..end]).unwrap(), Vec::new());
    by.iter().enumerate().for_each(|(j, p)| ring::add_assign(&mut parts[at + j], p));
    store::pack(&parts, &mut out);
    opening[..end].copy_from_slice(&out);
}

fn less(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter().zip(b).map(|(a, b)| core::array::from_fn(|c| ring::sub(a[c], b[c]))).collect()
}

fn com(k: &KeyGen, j: usize, opening: &[u8]) -> Digest {
    hash("glaze/key-commit", &[&k.sid, &number(j), opening]).digest64()
}

/// The shift of the image at place j by which the parties from first on move t by a vector: the value at x_j of the
/// polynomial that is this vector at zero and vanishes at the parties before first.
fn shift_at(j: usize, first: usize, by: &[Poly]) -> Vec<Poly> {
    let w = points::weight(&points::factors(N, j), !((1 << first) - 1));
    by.iter().map(|p| p.map(|x| ring::mul(w, x))).collect()
}

/// Makes run k commit to its opening as it stands.
fn commit_again(k: &mut KeyGen, sent: &mut [u8]) {
    k.own = com(k, k.i, &k.opening);
    sent[..64].copy_from_slice(&k.own);
}

#[test]
fn honest_runs_give_keys_that_sign_in_each_form() {
    for (sets, centred) in [(&[][..], false), (&[0b11111, 0b1111100], false), (&[], true)] {
        let rig = Rig::new(sets, centred);
        let end = rig.run([1; N], |_, _| {}).unwrap();
        assert!(end.0.iter().all(|r| *r == end.0[0]) && rig.signs(&end, |_| {}));
        assert!(!forges(&rig.load(&end, 0).unwrap()));
        // Control: one share that is off by one gives no signature.
        assert!(!rig.signs(&end, |keys| keys[2].0[0].share[0][0] += 1));
    }
}

/// Party 0 seals another seed to one holder, under a true tag. With true values of same and agree put in place, and two
/// more parties that fit their images, a key is certified on which the two parties hold unlike pair keys.
#[test]
fn a_dealer_of_two_seeds_is_stopped_before_the_toss() {
    let parcel = Relay::on(Rig::new(&[], false).setup()).parcels[0][1];
    let split = |tested: bool| {
        move |round, seen: Seen| match (round, seen) {
            (1, Sent(runs, sent)) => {
                let (k, end) = (&runs[0], 64 + parcel);
                sent[0][64 + KEM] ^= 1;
                let tag = keyed("glaze/key-tag", &k.s.did, [0, 1], &k.own, &k.sent[0].0, &k.sent[0].1);
                let tag = tag.with(&sent[0][64 + KEM..end - 32]).digest32();
                sent[0][end - 32..end].copy_from_slice(&tag);
            }
            (2, Replies(runs, _, replies)) if !tested => {
                for (k, a) in runs.iter().flat_map(|k| (0..N - 1).map(move |a| (k, a))) {
                    let x =
                        keyed("glaze/key-same", &k.sid, [k.other(a), k.i], &[], &k.sent[a].0, &k.sent[a].1);
                    replies[k.i][64 * N + 32 * a..][..32].copy_from_slice(&x.with(&k.roots[a]).digest32());
                }
            }
            (3, Sent(runs, sent)) => {
                let images: Vec<_> =
                    runs.iter().map(|k| store::unpack(&k.opening[..6 * PACKED]).unwrap()).collect();
                for j in [5, 6] {
                    shift(
                        &mut runs[j].opening,
                        0,
                        &less(&points::through(&images, 5, j as u32 + 1), &images[j]),
                    );
                    commit_again(&mut runs[j], &mut sent[j]);
                }
            }
            (3, Replies(runs, _, replies)) => {
                runs.iter().for_each(|k| replies[k.i][64 * N..].copy_from_slice(&k.expected));
            }
            _ => {}
        }
    };
    let rig = Rig::new(&[], false);
    assert_eq!(rig.stop(split(true)), Some((2, 0, Abort::Test)));
    let end = rig.run([1; N], split(false)).unwrap();
    let pairs = |i| rig.load(&end, i).unwrap().keys(&[(101, &SET)], &Alone).unwrap()[0].pairs.clone();
    assert!(pairs(0)[1] != pairs(1)[0] && pairs(3)[4] == pairs(4)[3]);
}

/// The same dealer fits its own values of same, so that its own test passes. An honest holder then stops it.
#[test]
fn an_adapting_dealer_is_stopped_by_an_honest_holder() {
    let rig = Rig::new(&[], false);
    let end = 64 + Relay::on(rig.setup()).parcels[0][1];
    let fit = |k: &KeyGen, a: usize| {
        let x = keyed("glaze/key-same", &k.sid, [k.other(a), k.i], &[], &k.sent[a].0, &k.sent[a].1);
        x.with(&k.roots[a]).digest32()
    };
    let split = |round, seen: Seen| match (round, seen) {
        (1, Sent(runs, sent)) => {
            let k = &runs[0];
            sent[0][64 + KEM] ^= 1;
            let tag = keyed("glaze/key-tag", &k.s.did, [0, 1], &k.own, &k.sent[0].0, &k.sent[0].1);
            let tag = tag.with(&sent[0][64 + KEM..end - 32]).digest32();
            sent[0][end - 32..end].copy_from_slice(&tag);
        }
        (2, Replies(runs, _, replies)) => {
            (0..N - 1).for_each(|a| replies[0][64 * N + 32 * a..][..32].copy_from_slice(&fit(&runs[0], a)));
            replies[1][64 * N..][..32].copy_from_slice(&fit(&runs[1], 0));
        }
        _ => {}
    };
    assert_eq!(rig.stop(split), Some((2, 1, Abort::Test)));
}

/// The coordinator returns to party 0 its own values, or those of another pair, in place of its peers'.
#[test]
fn a_reflected_or_moved_comparison_is_refused() {
    for (at, from) in [(2, 0), (2, 1), (3, 0), (3, 1)] {
        let reflect = |round, seen: Seen| {
            if let (true, Replies(_, sent, replies)) = (round == at, seen) {
                replies[0][64 * N..].copy_from_slice(&sent[from][64..]);
            }
        };
        assert_eq!(Rig::new(&[], false).stop(reflect), Some((at, 0, Abort::Test)));
    }
}

/// Each coin, each tag of a pair, each value of u_0 and each packed value is tested, at the last place too.
#[test]
fn each_test_reaches_its_last_place() {
    let rig = Rig::new(&[0b11111], false);
    let places = (0..N).map(|j| 64 * j).chain((0..N - 1).map(|a| 64 * N + 32 * a));
    for at in places {
        let change = |round, seen: Seen| {
            if let (2, Replies(_, _, replies)) = (round, seen) {
                replies.iter_mut().for_each(|r| r[at] ^= 1);
            }
        };
        assert_eq!(rig.stop(change), Some((2, 0, Abort::Test)), "byte {at}");
    }
    for at in (0..N - 1).map(|a| 64 * N + 32 * a) {
        let change = |round, seen: Seen| {
            if let (3, Replies(_, _, replies)) = (round, seen) {
                replies.iter_mut().for_each(|r| r[at] ^= 1);
            }
        };
        assert_eq!(rig.stop(change), Some((3, 0, Abort::Test)), "byte {at}");
    }
    for (j, c) in [(0, 0), (5, 100), (10, 255)] {
        let mut x = vec![[0; 256]; 11];
        x[j][c] = CENTRE as u32 - 1;
        assert!(!long(&x));
        x[j][c] += 1;
        assert!(long(&x));
        for (value, fits) in [(ring::Q - 1, true), (ring::Q, false)] {
            let mut packed = Vec::new();
            x[j][c] = value;
            store::pack(&x, &mut packed);
            assert_eq!(store::unpack(&packed).is_ok(), fits);
        }
    }
}

/// A fault changes one value of a draw once: its other holders see it before they open, the party sees it in
/// the noise that it draws alone, and a later process that draws again sees it before it signs.
#[test]
fn a_draw_that_differs_is_seen() {
    for (sets, centred) in [(&[][..], false), (&[0b11111], false), (&[], true)] {
        for (level, first) in [(0, 0), (1, 1), (2, 3)] {
            let bend = |round, seen: Seen| {
                if let (2, Sent(runs, _)) = (round, seen) {
                    runs[4].s.class.bend = std::sync::Arc::new(Some((level, first)).into());
                }
            };
            let stop = if level > 0 { (3, 0, Abort::Test) } else { (2, 4, Abort::Own) };
            assert_eq!(Rig::new(sets, centred).stop(bend), Some(stop));
        }
    }
    let rig = Rig::new(&[], false);
    let end = rig.run([1; N], |_, _| {}).unwrap();
    for bend in [None, Some((0, 0)), Some((1, 1)), Some((2, 3))] {
        let mut s = rig.setup();
        s.class.bend = std::sync::Arc::new(bend.into());
        let store = store::loaded(s, (&store::kid(&end.0[0]), 4), &end.1[4], &end.2).unwrap();
        assert_eq!(store.keys(&[(1, &SET)], &Alone).err(), bend.map(|_| Abort::Test));
    }
}

/// A fault changes one value once: in a batch that the common sums have read (0), in the sums of a level (1), in a
/// share (2 and 5), in the lowest bit of the last Y (3), after the rounding (4, 7 and 8) or in a sum that is being gathered (6).
/// The first changes nothing that is kept, and each other ends the run or Keys. Keys also meets the fault 9 of the next test.
#[test]
fn a_sum_that_differs_is_seen() {
    let slip = |at: u8| std::sync::Arc::new(std::sync::Mutex::new(Some(at)));
    for centred in [false, true] {
        let rig = Rig::new(&[0b11111, 0b1110011], centred);
        let honest = rig.run([1; N], |_, _| {}).unwrap();
        for at in 0..9 {
            let fault = slip(at);
            let end = rig.run([1; N], |round, seen| {
                if let (2, Sent(runs, _)) = (round, seen) {
                    runs[4].s.class.slip = fault.clone();
                }
            });
            assert!(fault.lock().unwrap().is_none());
            match end {
                Ok(end) => assert!(at == 0 && end.1 == honest.1, "place {at}"),
                Err(stop) => assert!(at > 0 && stop == (2, 4, Abort::Own), "place {at}"),
            }
        }
    }
    let rig = Rig::new(&[], false);
    let end = rig.run([1; N], |_, _| {}).unwrap();
    let keys = |at: u8| {
        let (mut s, fault) = (rig.setup(), slip(at));
        s.class.slip = fault.clone();
        let store = store::loaded(s, (&store::kid(&end.0[0]), 4), &end.1[4], &end.2).unwrap();
        let keys = store.keys(&[(1, &SET), (1, &[0, 1, 4, 5, 6])], &Alone);
        assert_eq!(fault.lock().unwrap().is_none(), at < 10);
        keys.map(|all| all.iter().map(|k| [k.share.clone(), k.tested.rest.x.clone()]).collect::<Vec<_>>())
    };
    assert!(keys(10).is_ok() && keys(0) == keys(10));
    (1..10).for_each(|at| assert_eq!(keys(at).err(), Some(Abort::Test), "place {at}"));
}

/// A fault in a dealt piece between p and f and the common sums (9) leaves the commitment as it was, and the tags on
/// the common sums end the run.
#[test]
fn the_common_sums_read_a_piece_last() {
    for centred in [false, true] {
        let rig = Rig::new(&[0b11111, 0b1110011], centred);
        let play = |at: u8| {
            let mut commitment = Vec::new();
            let end = rig.run([1; N], |round, seen| match (round, seen) {
                (2, Sent(runs, _)) => runs[4].s.class.slip = std::sync::Arc::new(Some(at).into()),
                (3, Sent(_, sent)) => commitment = sent[4][..64].to_vec(),
                _ => {}
            });
            (end.err().map(|stop| (stop.0, stop.2)), commitment)
        };
        let (struck, control) = (play(9), play(10));
        assert_eq!((struck.0, control.0), (Some((3, Abort::Test)), None));
        assert_eq!(struck.1, control.1);
    }
}

/// The coordinator lists commitments to openings of its own, and then these openings. The own commitment is missing,
/// so the run ends. With that test made to pass, all parties certify a key under which the coordinator signs alone.
#[test]
fn a_key_planted_by_the_coordinator_is_refused() {
    let plant = |tested: bool| {
        move |round, seen: Seen| {
            let Replies(runs, _, replies) = seen else { return };
            let mut ops = vec![vec![0; runs[0].opening.len().max(32)]; N];
            if round > 2 {
                ops.iter_mut().for_each(|op| shift(op, 0, &image(&runs[0].s, &runs[0].rho, &short())));
            }
            let list: Vec<Digest> = ALL.iter().map(|&j| com(&runs[0], j, &ops[j])).collect();
            if round == 3 {
                replies.iter_mut().for_each(|r| r[..64 * N].copy_from_slice(&list.concat()));
                runs.iter_mut().filter(|_| !tested).for_each(|k| k.own = list[k.i]);
            } else if round == 4 {
                replies.fill(ops.concat());
            }
        }
    };
    let rig = Rig::new(&[], false);
    assert_eq!(rig.stop(plant(true)), Some((3, 0, Abort::Refused)));
    assert!(forges(&rig.load(&rig.run([1; N], plant(false)).unwrap(), 0).unwrap()));
}

/// Parties 3 to 6 open last and move their images, so that t is the image of their own short vector, or party 6 moves
/// its part of u_0. The commitment covers both parts. With the listed commitments changed to fit, the four sign alone,
/// and party 6 moves t after it has seen it.
#[test]
fn the_last_openings_cannot_set_the_key() {
    for (centred, through_centre) in [(false, false), (true, false), (true, true)] {
        let rig = Rig::new(&[], centred);
        let t =
            Rig::opened(&rig.run([1; N], |_, _| {}).unwrap().0[0]).split_off(if centred { 11 } else { 0 });
        let rush = |bound: bool| {
            let t = &t;
            move |round, seen: Seen| {
                if let (4, Sent(runs, sent)) = (round, seen) {
                    let wanted = image(&runs[6].s, &runs[6].rho, &short());
                    for j in if through_centre { 6 } else { 3 }..N {
                        if through_centre {
                            shift(&mut sent[j], 5, &short()[5..]);
                        } else {
                            shift(&mut sent[j], 11 * centred as usize, &shift_at(j, 3, &less(&wanted, t)));
                        }
                        let new = com(&runs[j], j, &sent[j]);
                        for k in runs.iter_mut().filter(|_| !bound) {
                            k.listed[64 * j..64 * j + 64].copy_from_slice(&new);
                        }
                    }
                }
            }
        };
        assert_eq!(rig.stop(rush(true)), Some((4, 0, Abort::Test)));
        let end = rig.run([1; N], rush(false)).unwrap();
        if through_centre {
            assert!(Rig::opened(&end.0[0])[11..] == less(&t, &short()[5..]));
        } else {
            assert!(forges(&rig.load(&end, 0).unwrap()));
        }
    }
}

/// Party 6 shows two commitments to equal parts, one to each half. The records differ in lst alone, and none loads.
#[test]
fn two_lists_of_commitments_give_two_records() {
    let split = |round, seen: Seen| {
        let Replies(runs, _, replies) = seen else { return };
        let mut other = runs[6].opening.to_vec();
        other.last_mut().into_iter().for_each(|b| *b ^= 1);
        for reply in &mut replies[..3] {
            if round == 3 {
                reply[64 * 6..64 * N].copy_from_slice(&com(&runs[6], 6, &other));
            } else if round == 4 {
                reply[6 * other.len()..].copy_from_slice(&other);
            }
        }
    };
    let rig = Rig::new(&[], false);
    let end = rig.run([1; N], split).unwrap();
    let (a, b) = (&end.0[0], &end.0[3]);
    assert!(a[..128] == b[..128] && a[128..192] != b[128..192] && a[192..] == b[192..]);
    assert!(ALL.iter().all(|&i| rig.load(&end, i).err() == Some(Abort::Refused)));
}

/// The coordinator changes each party's own entry in the list of coins or of openings.
#[test]
fn the_own_place_is_tested() {
    for (at, last) in [(2, true), (4, true), (4, false)] {
        let change = |round, seen: Seen| {
            if let (true, Replies(_, sent, replies)) = (round == at, seen) {
                let width = if at == 2 { 64 } else { sent[0].len() };
                for i in 0..N {
                    let own = &mut replies[i][width * i..width * (i + 1)];
                    if last {
                        own[width - 1] ^= 1;
                    } else {
                        shift(own, 0, &short());
                    }
                }
            }
        };
        assert_eq!(Rig::new(&[], true).stop(change), Some((at, 0, Abort::Test)));
    }
}

/// The first part of an opening lies under masks, and only their sum over all parties is zero.
#[test]
fn only_the_sum_of_the_masks_is_zero() {
    let long =
        |p: &[Poly]| p.iter().all(|p| p.iter().filter(|&&x| ring::centre(x).abs() > 4096).count() > 250);
    let look = |round, seen: Seen| {
        if let (4, Sent(_, sent)) = (round, seen) {
            let mut sum = vec![[0; 256]; 11];
            for i in 0..N {
                let part = store::unpack(&sent[i][..11 * PACKED]).unwrap();
                assert!(long(&part) && long(&less(&part[..5], &part[5..10])));
                (0..11).for_each(|j| ring::add_assign(&mut sum[j], &part[j]));
                assert_eq!(long(&sum), i < N - 1);
            }
            assert!(!sum.iter().any(|p| long(&[*p])));
        }
    };
    assert_eq!(Rig::new(&[], true).stop(look), None);
}

/// The recentred key is minus the sum of the parties' noises, each of which reads its run and the salt.
#[test]
fn a_recentred_key_is_the_sum_of_all_noises() {
    let (rig, mut sum, mut first) = (Rig::new(&[], true), vec![[0; 256]; 11], Vec::new());
    let mut keys = Vec::new();
    let add = |round, seen: Seen| {
        if let (2, Sent(runs, _)) = (round, &seen) {
            keys = runs.iter().map(|k| k.draw::<64>(5, 0)).collect();
        }
        if let (3, Sent(runs, _)) = (round, seen) {
            for k in runs.iter() {
                let (c, key) = (&k.s.class, keys[k.i].clone());
                let noise = draws::centre(c, c.centre.unwrap(), &k.salt, k.i, &key).unwrap();
                assert!(noise != draws::centre(c, c.centre.unwrap(), &[0; 64], k.i, &key).unwrap());
                assert!(noise != draws::centre(c, c.centre.unwrap(), &k.salt, k.i, &[0; 64]).unwrap());
                (0..11).for_each(|j| ring::sub_assign(&mut sum[j], &ring::lifted(&noise[j])));
                first.push(noise[0][..8].to_vec());
            }
        }
    };
    let record = rig.run([1; N], add).unwrap().0.remove(0);
    let rho = record[256..288].try_into().unwrap();
    assert!(image(&rig.setup(), &rho, &sum)[..] == Rig::opened(&record)[11..]);
    first.sort();
    first.dedup();
    assert_eq!(first.len(), N);
}

/// On ML-DSA-87 the noise reaches all 15 polynomials.
#[test]
fn the_noise_covers_each_polynomial_on_ml_dsa_87() {
    let (own, description) = common::enrolled(&common::list(&[25], &[]), Named::Fixed("noise"));
    let mut k = KeyGen::start(&own[0], 0, &description, 1, &[1; 64]).unwrap().0;
    (0..18).for_each(|a| k.roots.push([a; 64]));
    let (v, mut part, mut masks) = (k.s.class.centre.unwrap(), vec![[0; 256]; 15], vec![[0; 256]; 15]);
    k.recentre(v, &mut part).unwrap();
    (0..18).for_each(|a| k.mask(a, &mut masks));
    let noise = draws::centre(&k.s.class, v, &k.salt, 0, &k.draw(5, 0)).unwrap();
    for j in 0..15 {
        ring::sub_assign(&mut part[j], &masks[j]);
        assert!(part[j] == ring::lifted(&noise[j]) && part[j] != [0; 256]);
    }
}

#[test]
fn each_reply_has_its_length() {
    for (at, long) in (1..5).flat_map(|at| [(at, true), (at, false)]) {
        let change = |round, seen: Seen| {
            if let (true, Replies(_, _, replies)) = (round == at, seen) {
                let len = replies[2].len();
                replies[2].resize(if long { len + 1 } else { len - 1 }, 0);
            }
        };
        assert_eq!(Rig::new(&[], false).stop(change), Some((at, 2, Abort::Malformed)));
    }
}

#[test]
fn the_relay_tests_count_and_lengths_and_forms_the_record() {
    let (rig, mut rounds) = (Rig::new(&[], true), Vec::new());
    let keep = |_, seen: Seen| {
        if let Sent(_, sent) = seen {
            rounds.push(sent.to_vec());
        }
    };
    let end = rig.run([1; N], keep).unwrap();
    rounds.push(end.2.chunks(SIGNATURE).map(|s| s.to_vec()).collect());
    let mut relay = Relay::on(rig.setup());
    for (round, sent) in rounds.iter().enumerate() {
        assert_eq!(relay.record().ok(), (round == 4).then(|| end.0[0].clone()));
        assert_eq!(relay.round(&sent[..6]).err(), Some(Abort::Refused));
        for more in [false, true] {
            let mut bad = sent.clone();
            let len = bad[6].len();
            bad[6].resize(if more { len + 1 } else { len - 1 }, 0);
            assert_eq!(relay.round(&bad).err(), Some(Abort::Malformed));
        }
        assert!(relay.round(sent).is_ok());
    }
}

/// A certified record at 13 of 19 on ML-DSA-87, from openings that the test picks, with its bytes and these openings.
fn picked(describe: impl Fn(&[Vec<u8>]) -> Vec<u8>) -> (store::Record, Vec<u8>, Vec<Poly>) {
    let own: Vec<[u8; 64]> = (1..20).map(|i| [i; 64]).collect();
    let description = describe(&own.iter().map(store::enrol).collect::<Vec<_>>());
    let (s, sid) = (Setup::read(&description).unwrap(), [3; 64]);
    let value = |j: usize, c: usize| ring::from_signed(((j * 256 + c) * 7919 % 4001) as i32 - 2000);
    let parts: Vec<Poly> = (0..23).map(|j| core::array::from_fn(|c| value(j, c))).collect();
    let mut ops = vec![vec![0; 23 * PACKED + 32]; 19];
    shift(&mut ops[11], 0, &parts[..15]);
    ops.iter_mut().for_each(|op| shift(op, 15, &parts[15..]));
    let com = |j: usize| hash("glaze/key-commit", &[&sid, &number(j), &ops[j]]).digest64();
    let listed = (0..19).map(com).collect::<Vec<_>>().concat();
    let bytes = record(&s, &sid, ([5; 32], [6; 64]), &listed, &ops.concat()).unwrap();
    let text = |j: usize| [&store::kid(&bytes)[..], &number(j)].concat();
    let sign =
        |j: usize| ext::sign(&store::identity_seed(&own[j]), store::CONTEXT, &text(j), &[0; 32]).unwrap();
    let certificate = (0..19).map(sign).collect::<Vec<_>>().concat();
    (store::verify(&description, &store::kid(&bytes), &bytes, &certificate).unwrap(), bytes, parts)
}

/// Such a record of version 2 gives its group, with u_0.
#[test]
#[cfg(feature = "joined")]
fn a_record_of_version_two_gives_its_group() {
    let list = glaze_joined::keys::List::new(&[202, 204], &[]).unwrap();
    let (made, _, parts) = picked(|keys| store::describe_joined(&list, keys).unwrap());
    let (public, file) = (made.public(), vec![0; glaze::centred::FILE_BYTES]);
    let kept =
        glaze::centred::Passed { row: 204, bd: glaze::centred::digest(&public.rho, &file), pd: [0; 64] };
    let tables = glaze_joined::install::install(&public, &list, 204, &file, Some(kept)).unwrap();
    let centre: Vec<_> = parts[..15].iter().map(|p| ring::centred(p).map(i64::from)).collect();
    let group = made.joined_group(tables).unwrap();
    assert!(group.row.core.number == 204 && group.centre.as_deref() == Some(&centre));
    // A key that lists one row refuses tables of the other row of its class.
    let one = glaze_joined::keys::List::new(&[202], &[]).unwrap();
    let (made, _, _) = picked(|keys| store::describe_joined(&one, keys).unwrap());
    let tables = glaze_joined::install::install(&made.public(), &list, 204, &file, Some(kept)).unwrap();
    assert_eq!(made.joined_group(tables).err(), Some(Abort::Refused));
}

/// Such a record at level 228 gives its group.
#[test]
fn vector_a_record_on_ml_dsa_87_gives_its_group() {
    let (made, bytes, parts) =
        picked(|keys| store::describe(&common::list(&[25, 118], &[]), 228, keys).unwrap());
    let (group, centre) = (made.group(118, None).unwrap(), &parts[..15]);
    let centre: Vec<_> = centre.iter().map(|p| ring::centred(p).map(i64::from)).collect();
    assert!(*group.proof() == glaze_proof::Params::level228() && group.centre().as_ref() == Some(&centre));
    assert!(Rig::opened(&bytes)[15..] == less(&parts[15..], &group.public().image(&centre)));
    assert!(made.group(119, None).is_err() && made.group(25, None).is_err());
}

/// The coordinator moves the openings of parties 5 and 6 in all replies: their parts of u_0, or, where
/// party 4 has committed to a false image, their images to fit it.
#[test]
fn each_place_is_tested() {
    for centred in [true, false] {
        let change = |round, seen: Seen| match (round, seen) {
            (3, Sent(runs, sent)) if !centred => {
                let by = shift_at(4, 4, &image(&runs[4].s, &runs[4].rho, &short()));
                shift(&mut runs[4].opening, 0, &by);
                commit_again(&mut runs[4], &mut sent[4]);
            }
            (4, Replies(runs, sent, replies)) => {
                let (width, by) = (sent[0].len(), image(&runs[4].s, &runs[4].rho, &short()));
                for (reply, j) in replies.iter_mut().flat_map(|r| r.chunks_mut(width).zip(0..).skip(5)) {
                    shift(reply, 0, &if centred { short() } else { shift_at(j, 4, &by) });
                }
            }
            _ => {}
        };
        assert_eq!(Rig::new(&[], centred).stop(change), Some((4, 0, Abort::Test)));
    }
}

/// A bit that changes in memory after round 3, in a root, a seed or an entry, ends the run before it signs.
#[test]
fn a_fault_before_the_store_is_seen() {
    for (sets, place) in [(&[][..], 0), (&[], 1), (&[], 2), (&[0b11111], 2)] {
        let fault = |round, seen: Seen| {
            if let (4, Sent(runs, _)) = (round, seen) {
                let k = &mut runs[3];
                *[&mut k.roots[5][63], k.seeds.last_mut().unwrap_or(&mut 0), &mut k.entries[9]][place] ^= 1;
            }
        };
        assert_eq!(Rig::new(sets, false).stop(fault), Some((4, 3, Abort::Own)));
    }
}

/// One value of the last polynomial of an image is moved, at each place in turn, or parties 4 and 6 move theirs along
/// a polynomial that misses the point of party 5 alone.
#[test]
fn each_point_is_tested() {
    let mut one = vec![[0; 256]; 6];
    one[5][255] = 1;
    for places in ALL.iter().map(|&j| vec![j]).chain([vec![4, 6]]) {
        let change = |round, seen: Seen| {
            if let (3, Sent(runs, sent)) = (round, seen) {
                for &j in &places {
                    shift(
                        &mut runs[j].opening,
                        0,
                        &if places.len() > 1 { shift_at(j, 4, &one) } else { one.clone() },
                    );
                    commit_again(&mut runs[j], &mut sent[j]);
                }
            }
        };
        assert_eq!(Rig::new(&[], false).stop(change), Some((4, 0, Abort::Test)));
    }
}

/// A run keeps no secret past its last use, so from round 2 on a stalled run opens no recorded run.
#[test]
fn a_run_drops_each_secret_after_its_last_use() {
    for sets in [&[][..], &[0b11111]] {
        let look = |round, seen: Seen| {
            if let Sent(runs, _) = seen {
                let k = &runs[2];
                assert_eq!((**k.kem == [0; 64], **k.run == [0; 64]), (round > 1, round > 2));
                assert_eq!(
                    (k.sent.is_empty(), k.seeds.is_empty()),
                    (round > 2, round > 2 && !sets.is_empty())
                );
            }
        };
        assert_eq!(Rig::new(sets, false).stop(look), None);
    }
}

/// Party 4 commits to an opening with q, or with q - 1, at the start of either part. The second passes the test
/// of range, and a later test ends the run.
#[test]
fn opened_values_lie_below_q() {
    for (at, value) in [0, 11 * PACKED].into_iter().flat_map(|at| [(at, ring::Q - 1), (at, ring::Q)]) {
        let change = |round, seen: Seen| {
            if let (3, Sent(runs, sent)) = (round, seen) {
                runs[4].opening[at..at + 3].copy_from_slice(&value.to_le_bytes()[..3]);
                commit_again(&mut runs[4], &mut sent[4]);
            }
        };
        let stop = if value == ring::Q { Abort::Malformed } else { Abort::Test };
        assert_eq!(Rig::new(&[], true).stop(change), Some((4, 0, stop)));
    }
}

/// A failed draw of a noise, a piece or the party's own noise, or a rest that fails at either row under a smaller B,
/// ends the run before it commits, at each party and in each form.
#[test]
fn a_failed_draw_or_check_sends_nothing() {
    for (sets, i, fault) in [&[][..], &[0b11111, 0b1111100]]
        .iter()
        .flat_map(|s| [0, 3, 6].into_iter().flat_map(move |i| (0..6).map(move |fault| (s, i, fault))))
    {
        let spoil = |_, seen: Seen| {
            let (Sent(runs, _) | Replies(runs, ..)) = seen;
            match fault {
                0..4 => runs[i].s.class.spoil = Some(fault),
                _ => runs[i].s.class.rows[fault - 4].b = 600,
            }
        };
        assert_eq!(Rig::new(sets, true).stop(spoil), Some((2, i, Abort::Own)));
        assert_eq!(Rig::new(sets, false).stop(spoil), (fault != 3).then_some((2, i, Abort::Own)));
    }
    // A party that sits in no listed set has no rest to check, and a failed draw still ends its run.
    let rig = Rig::new(&[0b11111], false);
    let weak = |_, seen: Seen| {
        let (Sent(runs, _) | Replies(runs, ..)) = seen;
        runs[6].s.class.rows[0].b = 100;
    };
    assert_eq!(rig.stop(weak), None);
    for level in 0..3 {
        let spoil = |_, seen: Seen| {
            let (Sent(runs, _) | Replies(runs, ..)) = seen;
            runs[6].s.class.spoil = Some(level);
        };
        assert_eq!(rig.stop(spoil), Some((2, 6, Abort::Own)), "level {level}");
    }
    let end = Rig::new(&[], false).run([1; N], |_, _| {}).unwrap();
    for spoil in [None, Some(0), Some(2)] {
        let mut s = Rig::new(&[], false).setup();
        s.class.spoil = spoil;
        let store = store::loaded(s, (&store::kid(&end.0[0]), 0), &end.1[0], &end.2).unwrap();
        assert_eq!(store.keys(&[(1, &SET)], &Alone).err(), spoil.map(|_| Abort::Test));
    }
}

/// A stored string loads only whole, for its own party and record, and a fault in memory stops the next keys.
#[test]
fn a_store_ends_in_its_tag() {
    for sets in [&[][..], &[0b11111, 0b1111100]] {
        let rig = Rig::new(sets, false);
        let (end, other) = (rig.run([1; N], |_, _| {}).unwrap(), rig.run([2; N], |_, _| {}).unwrap());
        let (kid, good, body) = (store::kid(&end.0[0]), &end.1[2], 2 + end.0[0].len());
        let load = |i, stored: &[u8]| store::load(&rig.description, (&kid, i), stored, &end.2).err();
        assert_eq!((load(2, good), load(2, &other.1[2])), (None, Some(Abort::Refused)));
        for at in [0, 2, 70, body, body + 32 * (N - 1), good.len() - 33, good.len() - 32, good.len() - 1] {
            let mut bad = good.to_vec();
            bad[at] ^= 1;
            assert_eq!(
                load(2, &bad),
                Some(if at < body { Abort::Refused } else { Abort::Test }),
                "byte {at}"
            );
        }
        let numbered = |i: u8| [&[i, 0], &good[2..]].concat();
        assert_eq!((load(3, good), load(3, &numbered(3))), (Some(Abort::Refused), Some(Abort::Test)));
        assert_eq!(load(7, &numbered(7)), Some(Abort::Refused));
        assert_eq!(load(2, &[&good[..body], &other.1[2][body..]].concat()), Some(Abort::Test));
        for bad in [good[..good.len() - 1].to_vec(), [good, &[0][..]].concat()] {
            assert_eq!(load(2, &bad), Some(Abort::Malformed));
        }
        // A long rest under a true tag fails the key check.
        if !sets.is_empty() {
            let (mut bad, end_of_body) = (good.to_vec(), good.len() - 32);
            bad[body + 32 * (N - 1) + 11 * PACKED + 1] ^= 0x40;
            let tag = store::tag(&kid, 2, &bad[body..end_of_body]);
            bad[end_of_body..].copy_from_slice(&tag[..]);
            let store = store::load(&rig.description, (&kid, 2), &bad, &end.2).unwrap();
            assert_eq!(store.keys(&[(1, &SET)], &Alone).err(), Some(Abort::Own));
        }
        let mut store = rig.load(&end, 2).unwrap();
        store.kept.copy_from_slice(&other.1[2][2..]);
        assert_eq!(store.keys(&[(1, &SET)], &Alone).err(), Some(Abort::Test));
        for at in [64, 192, body - 2, body - 2 + 32 * (N - 1), good.len() - 3] {
            let mut store = rig.load(&end, 2).unwrap();
            assert!(store.keys(&[(1, &SET)], &Alone).is_ok());
            store.kept[at] ^= 1;
            assert_eq!(store.keys(&[(1, &SET)], &Alone).err(), Some(Abort::Test));
        }
    }
}

/// A parcel of another run on the same description passes its tag beside its own commitment, and the run stops at
/// the comparison, since that run never answers on this name. Beside another commitment it fails at once.
#[test]
fn parcels_of_another_run_stop_at_the_comparison() {
    let (rig, mut old) = (Rig::new(&[], false), Vec::new());
    let keep = |_, seen: Seen| {
        if let Sent(_, sent) = seen {
            old.push(sent[3].clone());
        }
    };
    rig.run([2; N], keep).unwrap();
    for from in [0, 64] {
        let replay = |round: usize, seen: Seen| {
            if let Sent(runs, sent) = seen {
                sent[3][from..].copy_from_slice(&old[round - 1][from..]);
                runs[3].own.copy_from_slice(&sent[3][..64]);
            }
        };
        assert_eq!(rig.stop(replay), Some((if from == 0 { 2 } else { 1 }, 0, Abort::Test)));
    }
}

/// The same machines sit in a second group, at another level or in another order. Its parcels, records and
/// certificates serve nothing in the first, and its key is another one on equal bytes.
#[test]
fn a_second_description_shares_nothing_with_the_first() {
    let (first, mut moved) = (Rig::new(&[], false), Rig::new(&[], false));
    moved.own.swap(5, 6);
    let keys: Vec<_> = moved.own.iter().map(store::enrol).collect();
    moved.description = store::describe(&common::list(&[1, 101], &[]), 192, &keys).unwrap();
    let wider = store::describe(
        &common::list(&[1, 101], &[]),
        228,
        &first.own.iter().map(store::enrol).collect::<Vec<_>>(),
    );
    let wider = Rig { description: wider.unwrap(), ..Rig::new(&[], false) };
    let end = first.run([1; N], |_, _| {}).unwrap();
    for second in [moved, wider] {
        let mut old = Vec::new();
        let keep = |round, seen: Seen| {
            if let (1, Sent(_, sent)) = (round, seen) {
                old = sent[0].clone();
            }
        };
        let other = second.run([1; N], keep).unwrap();
        assert!(other.0[0][256..288] != end.0[0][256..288] && second.load(&other, 0).is_ok());
        let replay = |round, seen: Seen| {
            if let (1, Sent(runs, sent)) = (round, seen) {
                sent[0] = old.clone();
                runs[0].own.copy_from_slice(&old[..64]);
                runs[0].round = 3;
            }
        };
        let mut replies = 0;
        let stop = first.stop(|round, seen| match seen {
            Replies(_, _, all) => (all[0].truncate(64 * N), replies += 1).1,
            sent => replay(round, sent),
        });
        assert_eq!((stop, replies), (Some((1, 1, Abort::Test)), 1));
        let verify = |r: &[u8]| store::verify(&first.description, &store::kid(r), r, &other.2).err();
        assert_eq!((verify(&other.0[0]), verify(&end.0[0])), (Some(Abort::Refused), Some(Abort::Refused)));
        let filed = (&store::kid(&other.0[0]), 0);
        assert_eq!(store::load(&first.description, filed, &other.1[0], &other.2).err(), Some(Abort::Refused));
    }
}

/// The last parties move t by the image of a short vector before they commit. Up to N - T = 2 of them are refused. A
/// limit: three or more, beside whom no five honest parties remain, get a certified key that signs only if a signer
/// is given the vector.
#[test]
fn limit_a_false_image_passes_only_from_more_than_n_less_t_parties() {
    let spoil = |first: usize, vanish: usize| {
        move |round, seen: Seen| {
            if let (3, Sent(runs, sent)) = (round, seen) {
                for j in first..N {
                    let by = shift_at(j, vanish, &image(&runs[j].s, &runs[j].rho, &short()));
                    shift(&mut runs[j].opening, 0, &by);
                    commit_again(&mut runs[j], &mut sent[j]);
                }
            }
        }
    };
    let rig = Rig::new(&[], false);
    for (first, vanish) in [(6, 0), (6, 6), (5, 0), (5, 4), (5, 5)] {
        assert_eq!(rig.stop(spoil(first, vanish)), Some((4, 0, Abort::Test)));
    }
    let end = rig.run([1; N], spoil(4, 4)).unwrap();
    let mend = |keys: &mut [store::Keys]| {
        let (s, scale) = (short(), keys[0][0].scale);
        (0..5 * 256).for_each(|c| {
            keys[0].0[0].share[c / 256][c % 256] += scale * ring::centre(s[c / 256][c % 256]) as i64
        });
    };
    assert!(!rig.signs(&end, |_| {}) && rig.signs(&end, mend));
}

/// Party 6 adds a vector to its part of u_0. One with a short first part and no image would leave t and give a veto,
/// and its second part is long, so it is refused. A short vector moves t with it, and honest sets sign.
#[test]
fn a_long_part_of_u_0_is_refused() {
    let rig = Rig::new(&[], true);
    let add = |kind: usize| {
        move |round, seen: Seen| {
            if let (3, Sent(runs, sent)) = (round, seen) {
                let (mut v, zero) = (short(), vec![[0; 256]; 11]);
                if kind == 0 {
                    let first = [&v[..5], &zero[5..]].concat();
                    v.splice(5.., less(&zero, &image(&runs[6].s, &runs[6].rho, &first)));
                } else if kind > 1 {
                    let sum =
                        |c: u32, k: &KeyGen| ring::add(c, store::unpack(&k.opening[..PACKED]).unwrap()[0][0]);
                    v[0][0] = ring::sub(
                        ring::from_signed([1, -1][kind % 2] * ((1 << 18) - kind as i32 / 4)),
                        runs.iter().fold(0, sum),
                    );
                }
                shift(&mut runs[6].opening, 0, &v);
                commit_again(&mut runs[6], &mut sent[6]);
            }
        }
    };
    assert!(rig.signs(&rig.run([1; N], add(1)).unwrap(), |_| {}));
    // Kinds 2 and 3 put the first value of u_0 at the bound, and kinds 4 and 5 just under it.
    for kind in [0, 2, 3, 4, 5] {
        assert_eq!(rig.stop(add(kind)), (kind < 4).then_some((4, 0, Abort::Test)));
    }
}

/// A limit. All honest runs are played again on their old bytes and count, so parties 3 to 6 know t before they
/// commit, and they plant a key. One run that is not played again has signed the first record alone, so the planted
/// key gathers no certificate, and one run on new bytes gives another matrix.
#[test]
fn limit_copies_of_all_honest_runs_let_a_coalition_plant_a_key() {
    let rig = Rig::new(&[], false);
    let first = rig.run([1; N], |_, _| {}).unwrap();
    assert!(rig.run([1; N], |_, _| {}).unwrap().0 == first.0);
    let t = Rig::opened(&first.0[0]);
    let plant = |round, seen: Seen| {
        if let (3, Sent(runs, sent)) = (round, seen) {
            for j in 3..N {
                let by = less(&image(&runs[j].s, &runs[j].rho, &short()), &t);
                shift(&mut runs[j].opening, 0, &shift_at(j, 3, &by));
                commit_again(&mut runs[j], &mut sent[j]);
            }
        }
    };
    let mut planted = rig.run([1; N], plant).unwrap();
    assert!(forges(&rig.load(&planted, 0).unwrap()));
    planted.2[..SIGNATURE].copy_from_slice(&first.2[..SIGNATURE]);
    assert_eq!(rig.load(&planted, 1).err(), Some(Abort::Refused));
    assert!(!forges(&rig.load(&rig.run([2, 1, 1, 1, 1, 1, 1], plant).unwrap(), 0).unwrap()));
}

/// A limit. A party's lasting seed and a recording of the replies give all its seeds but those that it dealt, at any
/// later time. Another seed fails the tags, and under tags of its own it uncovers no seed.
#[test]
fn limit_a_lasting_seed_opens_a_recorded_run() {
    let (rig, mut reply, mut seeds) = (Rig::new(&[], false), Vec::new(), Vec::new());
    let record = |round, seen: Seen| match (round, seen) {
        (1, Replies(_, _, replies)) => reply = replies[2].clone(),
        (2, Sent(runs, _)) => seeds = runs[2].seeds.to_vec(),
        _ => {}
    };
    rig.run([1; N], record).unwrap();
    assert!(seeds.chunks(32).all(|s| !reply.windows(32).any(|w| w == s)));
    for (thief, tagged) in [(2, false), (3, false), (3, true)] {
        let mut k = KeyGen::begin(rig.setup(), &rig.own[2], 2, 1, &[9; 64]).unwrap().0;
        (*k.kem, k.own) = (store::kem_seed(&rig.own[thief]), reply[128..192].try_into().unwrap());
        let (mut reply, mut at) = (reply.clone(), 64 * N);
        for j in (0..N - 1).map(|a| k.other(a)).filter(|_| tagged) {
            let end = at + KEM + 32 * dealt_by(&k.held, j).len();
            let (cm, ct) = (&reply[64 * j..64 * j + 64], &reply[at..at + KEM]);
            let ss = ext::decaps(&k.kem, ct).unwrap();
            let tag =
                keyed("glaze/key-tag", &k.s.did, [j, 2], cm, ct, &ss).with(&reply[at + KEM..end]).digest32();
            reply[end..end + 32].copy_from_slice(&tag);
            at = end + 32;
        }
        let opened = k.compare(&reply).is_ok();
        let equal = (0..15).filter(|&x| k.seeds[32 * x..][..32] == seeds[32 * x..][..32]).count();
        let dealt = k.held.iter().filter(|h| h.1 == 2).count();
        assert_eq!((opened, equal), if thief == 2 { (true, 15 - dealt) } else { (tagged, 0) });
    }
}
