use super::super::ENTRY;
use super::super::KEM;
use super::super::PART;
use super::super::SIGNATURE;
use super::super::enrol;
use super::*;
use crate::ext;
use crate::key::FRACTION;
use crate::params;
use crate::params::Row;
use crate::wire;

/// Rules that a run leaves out.
#[derive(Clone, Copy, Default)]
pub(super) struct Off {
    pub(super) late_check: bool,
    pub(super) veiled_sd: bool,
    pub(super) gates: bool,
}

const BUILD: Build = [7; 32];

fn described(form: Form, row: &Row) -> Vec<u8> {
    describe(form, row, &(0..row.n).map(|i| enrol(&[i as u8; 64])).collect::<Vec<_>>()).unwrap()
}

fn start(description: &[u8], i: usize, fresh: u8) -> (KeyGen, Vec<u8>) {
    KeyGen::start(&[i as u8; 64], &digest(description), i, description, &BUILD, &[fresh; 64]).unwrap()
}

fn step(k: KeyGen, reply: &[u8]) -> (KeyGen, Vec<u8>) {
    match k.reply(reply) {
        Ok(Next::Send(k, out)) => (*k, out),
        _ => panic!("a message"),
    }
}

/// A whole run: messages and replies by round, the strings on disk, or the first refusal with its round and party.
struct Tape {
    sent: Vec<Vec<Vec<u8>>>,
    replies: Vec<Vec<Vec<u8>>>,
    disks: Vec<Zeroizing<Vec<u8>>>,
    end: Option<(usize, usize, Abort)>,
}

type Change<'a> = &'a dyn Fn(usize, &mut [KeyGen], &mut [Vec<u8>], bool);

/// change sees the round, the runs, and their messages or then the replies.
fn run(description: &[u8], n: usize, fresh: &dyn Fn(usize) -> u8, change: Change) -> Tape {
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..n).map(|i| start(description, i, fresh(i))).unzip();
    let mut relay = Relay::new(description).unwrap();
    let mut t = Tape { sent: Vec::new(), replies: Vec::new(), disks: Vec::new(), end: None };
    for round in 1..6 {
        change(round, &mut runs, &mut sent, false);
        let mut replies = relay.round(&sent).unwrap();
        change(round, &mut runs, &mut replies, true);
        t.sent.push(core::mem::take(&mut sent));
        for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
            match k.reply(&replies[i]) {
                Ok(Next::Send(k, out)) => (runs.push(*k), sent.push(out)).0,
                Ok(Next::Certify(_, stored, out)) => (t.disks.push(stored), sent.push(out)).0,
                Err(e) => t.end = t.end.or(Some((round, i, e))),
            }
        }
        t.replies.push(replies);
        if t.end.is_some() {
            break;
        }
    }
    t
}

fn honest(description: &[u8], n: usize) -> Tape {
    let t = run(description, n, &|_| 1, &|_, _, _, _| {});
    assert_eq!(t.end, None);
    t
}

fn small() -> Vec<u8> {
    described(Form::Bound, &params::row(5, 5, 3).unwrap())
}

#[test]
fn a_key_serves_its_form_alone() {
    let row = params::row(5, 5, 3).unwrap();
    let mut kids = Vec::new();
    for form in [Form::Bound, Form::Late] {
        let d = described(form, &row);
        let t = honest(&d, 5);
        let (certificate, (_, kid, record)) = (&t.replies[4][0], super::super::named(&t.disks[0]).unwrap());
        let g = verify(&d, &kid, &record, certificate).unwrap();
        for i in 0..5 {
            let store = load(&d, (&kid, i), &t.disks[i], certificate, &[i as u8; 32]).unwrap();
            let key = store.key(&[0, 1, 2, 3, 4]).unwrap();
            assert!(store.party() == i && store.group().kid() == g.kid() && store.group().form() == form);
            assert!(key.form() == form && key.group().form() == form && key.build == [i as u8; 32]);
        }
        // The plain steps refuse the description, and the record names no other first byte.
        assert_eq!(super::super::verify(&d, &kid, &record, certificate).err(), Some(Abort::Malformed));
        assert_eq!(super::super::load(&d, (&kid, 0), &t.disks[0], certificate).err(), Some(Abort::Malformed));
        assert_eq!(
            super::super::KeyGen::start(&[0; 64], &digest(&d), 0, &d, &[1; 64]).err(),
            Some(Abort::Malformed)
        );
        for first in 0..5 {
            let mut other = d.clone();
            other[0] = first;
            let why = if first == 2 || first == 3 { Abort::Refused } else { Abort::Malformed };
            let want = (first != form.byte()).then_some(why);
            assert_eq!(verify(&other, &kid, &record, certificate).err(), want);
            assert_eq!(load(&other, (&kid, 0), &t.disks[0], certificate, &BUILD).err(), want);
            if first == 1 {
                assert_eq!(
                    super::super::load(&other, (&kid, 0), &t.disks[0], certificate).err(),
                    Some(Abort::Refused)
                );
            }
        }
        assert_eq!(verify(&[], &kid, &record, certificate).err(), Some(Abort::Malformed));
        let short = &record[1..];
        assert_eq!(verify(&d, &key::kid(short), short, certificate).err(), Some(Abort::Malformed));
        for at in [0, 63] {
            let mut other = kid;
            other[at] ^= 1;
            assert_eq!(verify(&d, &other, &record, certificate).err(), Some(Abort::Refused));
        }
        // A false certificate, another party, a changed seed and a changed tag.
        let mut other = certificate.clone();
        other.rotate_left(SIGNATURE);
        assert_eq!(load(&d, (&kid, 0), &t.disks[0], &other, &BUILD).err(), Some(Abort::Test));
        for at in [0, 2 + RECORD, t.disks[0].len() - 33, t.disks[0].len() - 1] {
            let mut stored = t.disks[0].to_vec();
            stored[at] ^= 1;
            assert_eq!(
                load(&d, (&kid, stored[0] as usize), &stored, certificate, &BUILD).err(),
                Some(Abort::Test)
            );
        }
        kids.push(*g.kid());
    }
    assert_ne!(kids[0], kids[1]);
}

#[cfg(feature = "parts")]
#[test]
fn plain_parts_run_under_no_bound_name() {
    let row = params::row(5, 5, 3).unwrap();
    let mut plain = described(Form::Bound, &row);
    plain[0] = 1;
    let under = |did| super::super::Parted::start_under(&[0; 64], 0, &plain, &did, &[1; 64]).err();
    assert_eq!(under([9; 64]), None);
    for form in [Form::Bound, Form::Late] {
        assert_eq!(under(digest(&described(form, &row))), Some(Abort::Refused));
    }
}

#[test]
fn two_builds_hold_two_runs() {
    let d = small();
    let cm = |seed: u8, build: u8, fresh: u8| {
        KeyGen::start(&[seed; 64], &digest(&d), seed as usize, &d, &[build; 32], &[fresh; 64]).unwrap().1
            [..64]
            .to_vec()
    };
    assert_eq!(cm(0, 1, 1), cm(0, 1, 1));
    assert!(cm(0, 1, 1) != cm(0, 2, 1) && cm(0, 1, 1) != cm(0, 1, 2));
}

/// The key check, a failed piece and a failed noise end the run in round 5, and in round 3 with the rule left out.
#[test]
fn the_check_waits_for_the_openings() {
    let row = params::row(5, 7, 3).unwrap();
    let d = described(Form::Bound, &row);
    for (i, fault, late) in
        [(0, 1, true), (6, 1, true), (6, 2, true), (6, 3, true), (6, 1, false), (6, 3, false)]
    {
        let spoil = |_: usize, runs: &mut [KeyGen], _: &mut [Vec<u8>], _: bool| {
            if let Some(k) = runs.get_mut(i) {
                k.off.late_check = !late;
                if fault == 3 { k.run.s.row.b = 550 } else { k.run.s.ramp.spoil = fault }
            }
        };
        assert_eq!(run(&d, 7, &|_| 1, &spoil).end, Some((if late { 4 } else { 2 }, i, Abort::Own)));
    }
}

/// The carried sum is that of the key check, in more than one block, and a failed draw adds zero.
#[test]
fn the_carried_sum_is_that_of_the_check() {
    let d = described(Form::Bound, &params::row(7, 10, 4).unwrap());
    let compare = |round: usize, runs: &mut [KeyGen], sent: &mut [Vec<u8>], replies: bool| {
        if round == 3 && !replies {
            for i in [0, 8, 9] {
                let k = &mut runs[i].run;
                // Party 8 deals more seeds than a block holds.
                assert!(i != 8 || k.dealers.iter().filter(|&&j| j == i).count() > super::super::BLOCK);
                let carried = k.check().unwrap();
                k.part.clear();
                assert_eq!(bind(k, &carried), sent[i]);
                let (mut sum, holders) = (vec![0; ramp::SIZE], &k.held[..super::super::BLOCK + 1]);
                k.s.ramp.carry(&k.sid, &k.salt, holders, &k.seeds, &mut sum).unwrap();
                assert!(sum.iter().any(|&x| x != 0));
                let before = sum.clone();
                k.s.ramp.spoil = 1;
                k.s.ramp.carry(&k.sid, &k.salt, holders, &k.seeds, &mut sum).unwrap();
                k.s.ramp.spoil = 0;
                assert_eq!(sum, before);
            }
        }
    };
    assert_eq!(run(&d, 10, &|_| 1, &compare).end, None);
}

/// A fault at a copy changes its contribution. The plain rule sends it under the old pad, and this form under a new one.
#[test]
fn a_pad_serves_one_contribution() {
    let d = small();
    let t = honest(&d, 5);
    let sent = |plain: bool, fault: i64| {
        let k = &mut step(start(&d, 2, 1).0, &t.replies[0][2]).0.run;
        k.toss(&t.replies[1][2]).unwrap();
        let mut carried = k.check().unwrap();
        carried[0] += fault;
        if plain { k.bind(&carried) } else { bind(k, &carried) }
    };
    assert_eq!(sent(false, 0), t.sent[2][2]);
    for plain in [true, false] {
        let (one, two) = (sent(plain, 0), sent(plain, 1));
        assert_eq!(
            (one[..64] == two[..64], one[66..64 + FRACTION] == two[66..64 + FRACTION]),
            (plain, plain)
        );
    }
}

#[test]
fn each_message_and_reply_has_its_length() {
    let d = small();
    for at in 1..5 {
        for long in [true, false] {
            let change = |round: usize, _: &mut [KeyGen], all: &mut [Vec<u8>], replies: bool| {
                if round == at && replies {
                    let len = all[2].len();
                    all[2].resize(if long { len + 1 } else { len - 1 }, 0);
                }
            };
            assert_eq!(run(&d, 5, &|_| 1, &change).end, Some((at, 2, Abort::Malformed)));
        }
    }
    let (t, mut relay) = (honest(&d, 5), Relay::new(&d).unwrap());
    for (sent, replies) in t.sent.iter().zip(&t.replies) {
        assert_eq!(relay.round(&sent[..4]).err(), Some(Abort::Refused));
        let mut long = sent.clone();
        long[4].push(0);
        assert_eq!(relay.round(&long).err(), Some(Abort::Malformed));
        assert_eq!(relay.round(sent).as_ref(), Ok(replies));
    }
    assert_eq!(relay.round(&t.sent[4]).err(), Some(Abort::Refused));
    assert_eq!((t.sent[3][0].len(), t.replies[3][0].len()), (64 + 32 * 4, 64 * 5 + 32));
}

/// A call of Encaps, Decaps or Sign that gives no value ends the run at its step.
#[test]
fn a_call_with_no_value_ends_the_run() {
    let d = small();
    ext::SILENT.set(1);
    assert_eq!(KeyGen::start(&[1; 64], &digest(&d), 1, &d, &BUILD, &[1; 64]).err(), Some(Abort::Refused));
    ext::SILENT.set(0);
    for (call, at, end) in [(2, 1, Abort::Malformed), (3, 4, Abort::Own)] {
        let t = run(&d, 5, &|_| 1, &|round, _, _, _| ext::SILENT.set(if round == at { call } else { 0 }));
        ext::SILENT.set(0);
        assert_eq!((t.end, t.disks.len()), (Some((at, 0, end)), 0));
    }
}

/// Each value toward a party enters its veil, so one changed bit of any message of rounds 2 and 4 ends the run.
#[test]
fn a_veil_reads_each_value_toward_its_owner() {
    let d = small();
    for at in [2, 4] {
        for (from, place) in [(0, 0), (0, 64), (4, 64), (4, 191), (2, 128), (0, 191)] {
            let change = |round: usize, _: &mut [KeyGen], all: &mut [Vec<u8>], replies: bool| {
                if round == at && !replies {
                    all[from][place] ^= 1;
                }
            };
            assert_eq!(run(&d, 5, &|_| 1, &change).end, Some((at, 0, Abort::Test)));
        }
    }
}

#[test]
fn each_byte_of_the_sum_of_gates_is_tested() {
    let d = small();
    for at in 320..352 {
        let change = |round: usize, _: &mut [KeyGen], all: &mut [Vec<u8>], replies: bool| {
            if round == 4 && replies {
                all[3][at] ^= 1;
            }
        };
        assert_eq!(run(&d, 5, &|_| 1, &change).end, Some((4, 3, Abort::Test)));
    }
}

/// What a party sends itself does not open its veils, and the values of the others do.
#[test]
fn a_veil_does_not_open_under_the_own_values() {
    let d = small();
    let t = honest(&d, 5);
    let sid = view(&digest(&d), &t.replies[0][0][..320]);
    let lst = hash(b"pingo/key-list", &[&sid, &t.replies[2][0]]).digest64();
    let got = parcels(&sid, 2, &t.replies[0][2][320..]);
    for (which, name, more) in [(0, &sid, &got[..]), (1, &lst, &[][..])] {
        let (sent, shown) = (&t.sent[1 + 2 * which], &t.replies[1 + 2 * which][0][128..192]);
        let others: Vec<u8> = [0, 1, 3, 4]
            .iter()
            .flat_map(|&j| sent[j][if j < 2 { 96 } else { 128 }..][..32].to_vec())
            .collect();
        let opens = |toward: &[u8]| {
            let mut x = sent[2][..64].to_vec();
            veil(which as u8, name, 2, more, toward, &mut x);
            x == shown
        };
        assert!(opens(&others) && !opens(&sent[2][64..]));
        assert!(sent[2][..32] != shown[..32] && sent[2][32..64] != shown[32..]);
    }
    // A veil reads its kind, its name and its owner.
    let of = |which, name: u8, i| {
        let mut x = [0; 64];
        veil(which, &[name; 64], i, &[], &[0; 128], &mut x);
        x
    };
    assert!(of(0, 0, 0) != of(1, 0, 0) && of(0, 0, 0) != of(0, 1, 0) && of(0, 0, 0) != of(0, 0, 1));
}

/// Parties 0 and 1 are corrupt, at 5 of 7 with five active. They alone hold the first seed beside party 2, which runs
/// again on its old bytes. The other parties are good, so the coordinator has only what they sent once.
struct Replay {
    d: Vec<u8>,
    t: Tape,
    corrupt: Vec<KeyGen>,
    /// How the coordinator fills the gates of the parties 3 to 6: 0 from the record, 1 on a root that it guesses, and 2
    /// on the true roots, as if these parties were hit too.
    fill: u8,
}

impl Replay {
    fn new() -> Replay {
        let d = described(Form::Bound, &params::row(5, 7, 5).unwrap());
        let t = honest(&d, 7);
        let corrupt = (0..2).map(|i| step(start(&d, i, 1).0, &t.replies[0][i]).0).collect();
        Replay { d, t, corrupt, fill: 0 }
    }

    /// The reply of round 1 to party 2, with another parcel of party 0: under this cm, on these coins and this seed.
    fn parcel(&mut self, cm: &Digest, coins: Option<u8>, seed: &[u8; 32]) -> Vec<u8> {
        self.corrupt.iter_mut().for_each(|c| c.run.seeds[..32].copy_from_slice(seed));
        let k = &self.corrupt[0].run;
        let new = coins.map(|c| ext::encaps(k.s.kem(2), &[c; 32]).unwrap());
        let (ct, ss) = new.as_ref().unwrap_or(&k.sent[1]);
        let mut sealed: Vec<u8> = (0..k.held.len())
            .filter(|&m| k.dealers[m] == 0 && (k.held[m] >> 2) & 1 == 1)
            .flat_map(|m| k.seeds[32 * m..32 * m + 32].to_vec())
            .collect();
        let keyed = |label: &[u8]| super::super::KeyGen::keyed(label, &k.s.did, 0, 2, cm, ct, ss);
        cover(&mut keyed(b"pingo/key-pad").finish(), &mut sealed);
        let parcel = [&ct[..], &sealed, &keyed(b"pingo/key-tag").with(&sealed).digest32()].concat();
        let mut reply = self.t.replies[0][2].clone();
        reply[..64].copy_from_slice(cm);
        reply[448..448 + parcel.len()].copy_from_slice(&parcel);
        assert_eq!(parcel.len(), KEM + sealed.len() + 32);
        reply
    }

    fn cm(&self) -> Digest {
        self.corrupt[0].run.own
    }

    /// The values same toward party 2 on its name: new ones of the corrupt parties, and the old ones of the others.
    fn sames(&mut self, k: &KeyGen) -> Vec<u8> {
        let mut out = self.t.replies[1][2][448..].to_vec();
        for c in 0..2 {
            self.corrupt[c].run.sid = k.run.sid;
            let new = self.corrupt[c].run.same_of(c, 2, 2, &k.run.sent[c]).digest32();
            out[32 * c..32 * c + 32].copy_from_slice(&new);
        }
        out
    }

    /// Party 2 on another first seed and a narrower check. It gives the round at which the run ended, and why. With
    /// old_sd the run takes the sd of its first run.
    fn verdict(&mut self, seed: &[u8; 32], b: i64, off: Off, old_sd: bool) -> (usize, Option<Abort>) {
        let cm = self.cm();
        let reply = self.parcel(&cm, None, seed);
        let (mut k, _) = step(start(&self.d, 2, 1).0, &reply);
        (k.off, k.run.s.row.b) = (off, b);
        let sames = self.sames(&k);
        let reply = [&self.t.replies[1][2][..448], &sames].concat();
        let (mut k, mut entry) = match k.reply(&reply) {
            Ok(Next::Send(k, out)) => (*k, out),
            other => return (3, other.err()),
        };
        let mut sds = self.t.replies[3][2].clone();
        if old_sd {
            let r = &mut k.run;
            for sd in [r.sd.to_vec(), sds[128..192].to_vec()] {
                let mut s = sealing(&r.sid, 2, &sd);
                s.squeeze(&mut r.own);
                cover(&mut s, &mut r.part);
            }
            entry = [&r.own[..], &r.part].concat();
        }
        let mut list = self.t.replies[2][2].clone();
        list[2 * ENTRY..3 * ENTRY].copy_from_slice(&entry);
        let (k, sent) = step(k, &list);
        let lst = k.run.lst();
        let one = |j: usize| match (j, self.fill) {
            (0 | 1, _) => gate(&lst, j, 2, &self.corrupt[j].run.pair_root(2)).to_vec(),
            (_, 0) => self.t.sent[3][j][128..160].to_vec(),
            (_, 1) => gate(&lst, j, 2, &[0; 64]).to_vec(),
            _ => gate(&lst, j, 2, &k.run.pair_root(j)).to_vec(),
        };
        let toward: Vec<u8> = [0, 1, 3, 4, 5, 6].into_iter().flat_map(one).collect();
        if !old_sd {
            sds[128..192].copy_from_slice(&sent[..64]);
            if !off.veiled_sd {
                veil(1, &lst, 2, &[], &toward, &mut sds[128..192]);
            }
        }
        let mut gates = [0; 32];
        sum(&toward, &mut gates);
        sds[448..].copy_from_slice(&gates);
        (5, k.reply(&sds).err())
    }
}

/// A dealer replays a hit party on seeds of its choice. The verdict of the key check stays hidden under all rules, and
/// shows with the check in round 3, or with no test of the gates beside an sd that is bare or does not name the seeds.
#[test]
fn a_replay_shows_no_verdict() {
    let mut r = Replay::new();
    let early = Off { late_check: true, ..Off::default() };
    // A bound at which one seed passes and another fails stands for the dealer's search.
    let mut least = |seed: u8| {
        let (mut fails, mut passes) = (256, 512);
        while passes - fails > 1 {
            let b = (fails + passes) / 2;
            *(if r.verdict(&[seed; 32], b, early, false).0 == 5 { &mut passes } else { &mut fails }) = b;
        }
        (passes, seed)
    };
    let mut found = [least(1), least(2), least(3)];
    found.sort();
    let (one, two) = (found[0], found[2]);
    assert!(one.0 < two.0, "{found:?}");
    let mut both = |off, old| [one.1, two.1].map(|seed| r.verdict(&[seed; 32], one.0, off, old));
    assert_eq!(both(Off::default(), false), [(5, Some(Abort::Test)); 2]);
    assert_eq!(both(early, false), [(5, Some(Abort::Test)), (3, Some(Abort::Own))]);
    let (hidden, shown) = ([(5, Some(Abort::Test)); 2], [(5, None), (5, Some(Abort::Own))]);
    for (veiled_sd, old) in [(false, false), (true, false), (false, true)] {
        for gates in [false, true] {
            let want = if gates && (veiled_sd || old) { shown } else { hidden };
            assert_eq!(both(Off { late_check: false, veiled_sd, gates }, old), want);
        }
    }
    // Gates that the coordinator forms with no root open nothing. If all honest parties are hit, the verdict shows.
    for (fill, want) in [(1, hidden), (2, shown)] {
        r.fill = fill;
        assert_eq!([one.1, two.1].map(|seed| r.verdict(&[seed; 32], one.0, Off::default(), false)), want);
    }
}

/// The coin of a hit party opens on the list of the good parties, and on no other. The plain form sends it bare.
#[test]
fn a_replay_shows_no_coin_on_another_list() {
    let mut r = Replay::new();
    let (coin, seed) =
        (r.t.replies[1][0][128..192].to_vec(), r.corrupt[0].run.seeds[..32].try_into().unwrap());
    let mut veiled = Vec::new();
    for (cm, coins, opens) in [(r.cm(), None, true), (r.cm(), Some(9), true), ([5; 64], None, false)] {
        let reply = r.parcel(&cm, coins, &seed);
        let (k, mut sent) = step(start(&r.d, 2, 1).0, &reply);
        veiled.push(sent[..64].to_vec());
        let got = parcels(&k.run.sid, 2, &reply[448..]);
        veil(0, &k.run.sid, 2, &got, &r.sames(&k), &mut sent[..64]);
        assert_eq!(sent[..64] == coin, opens);
        let mut plain = start(&r.d, 2, 1).0.run;
        assert_eq!(plain.compare(&reply).unwrap()[..64], coin);
    }
    // Other parcels on one name give another veil.
    assert!(veiled[0] == r.t.sent[1][2][..64] && veiled[0] != veiled[1]);
}

/// The contribution of party 0 that cancels those of all others in a recorded run at 5 of 5.
fn cancelling(d: &[u8], first: &Tape) -> Vec<u8> {
    let k = (0..3).fold(start(d, 0, 1).0, |k, round| step(k, &first.replies[round][0]).0);
    let (mut steps, mut image) = (vec![0u32; ramp::SIZE], vec![0u32; 1536]);
    for j in 1..5 {
        let part = k.run.unpadded(j, &first.replies[3][0][64 * j..64 * j + 64]).unwrap();
        let (f, t) =
            (wire::unpack(&part[..FRACTION], 10, ramp::SIZE), wire::unpack(&part[FRACTION..], 23, 1536));
        steps.iter_mut().zip(f.unwrap()).for_each(|(x, y)| *x = x.wrapping_sub(y) & 1023);
        image.iter_mut().zip(t.unwrap()).for_each(|(x, y)| *x = mldsa::ring::sub(*x, y));
    }
    let mut goal = Vec::new();
    wire::pack(&steps, 10, &mut goal);
    wire::pack(&image, 23, &mut goal);
    goal
}

/// The message of round 3 of a run that takes another contribution.
fn contribute(k: &mut KeyGen, part: &[u8]) -> Vec<u8> {
    let r = &mut k.run;
    let mut s = sealing(&r.sid, r.i, &r.sd[..]);
    s.squeeze(&mut r.own);
    r.part.copy_from_slice(part);
    cover(&mut s, &mut r.part);
    [&r.own[..], &r.part].concat()
}

fn planted(stored: &[u8]) -> bool {
    stored[2 + 288..2 + RECORD] == [0; PART]
}

/// The limit: if all honest parties repeat their bytes, one corrupt party plants a key. One good party stops it. All
/// parties certify the second key, and a verifier refuses it under the kid of the first.
#[test]
fn a_key_is_planted_only_if_all_honest_parties_repeat() {
    let d = small();
    let first = honest(&d, 5);
    let (goal, named) = (cancelling(&d, &first), super::super::named(&first.disks[0]).unwrap().1);
    let plant = |round: usize, runs: &mut [KeyGen], sent: &mut [Vec<u8>], replies: bool| {
        if round == 3 && !replies {
            sent[0] = contribute(&mut runs[0], &goal);
        }
    };
    for good in [false, true] {
        let t = run(&d, 5, &|i| if good && i == 4 { 2 } else { 1 }, &plant);
        assert_eq!((t.end, planted(&t.disks[1])), (None, !good));
        let (_, own, record) = super::super::named(&t.disks[1]).unwrap();
        let under = |kid| verify(&d, kid, &record, &t.replies[4][0]).err();
        assert_eq!([under(&own), under(&named)], [None, Some(Abort::Refused)]);
    }
}

/// Parties 1 to 3 run again on a second list, on which party 0 cancels all others. Party 4 is good and sends no gate on
/// it, so they refuse. With no test of the gates they sign the planted key, which then lacks one signature only, and
/// they sign it too if party 4 runs again.
#[test]
fn a_replay_signs_no_second_list() {
    let d = small();
    let first = honest(&d, 5);
    let again = |i: usize| (0..2).fold(start(&d, i, 1).0, |k, round| step(k, &first.replies[round][i]).0);
    let mut list = first.replies[2][0].clone();
    let mut cheater = again(0);
    list[..ENTRY].copy_from_slice(&contribute(&mut cheater, &cancelling(&d, &first)));
    for (off, hit) in [(false, 4), (true, 4), (false, 5)] {
        let mut runs: Vec<_> = (1..hit).map(|i| step(again(i), &list)).collect();
        runs.insert(0, step(again(0), &first.replies[2][0]));
        runs[0].0.run.listed.clone_from(&list);
        let (lst, c) = (runs[0].0.run.lst(), &runs[0].0.run);
        let sent: Vec<Vec<u8>> =
            (0..5).map(|j| runs.get(j).map_or(&first.sent[3][4], |r| &r.1).clone()).collect();
        let new: Vec<_> = (1..hit).map(|i| gate(&lst, 0, i, &c.pair_root(i))).collect();
        for (i, (mut k, _)) in runs.into_iter().enumerate().skip(1) {
            // The gate of the cheater and those of the copies are new, and that of a good party 4 is old.
            let mut gates = *new[i - 1];
            for j in (1..5).filter(|&j| j != i) {
                sum(&sent[j][64 + 32 * (i - usize::from(i > j))..][..32], &mut gates);
            }
            k.off.gates = off;
            match k.reply(&[&first.replies[3][0][..320], &gates].concat()) {
                Ok(Next::Certify(_, stored, _)) => assert!((off || hit == 5) && planted(&stored)),
                other => assert!(!off && hit == 4 && other.err() == Some(Abort::Test)),
            }
        }
    }
}

/// Each byte counts alone, and two changes of one bit do not cancel.
#[test]
fn same_reads_each_byte() {
    for at in 0..32 {
        let mut one = [7; 32];
        one[at] ^= 4;
        assert!(!super::super::same(&[7; 32], &one), "{at}");
    }
    let mut other = [7; 32];
    assert!(super::super::same(&[7; 32], &other));
    other[3] ^= 4;
    other[20] ^= 4;
    assert!(!super::super::same(&[7; 32], &other));
}
