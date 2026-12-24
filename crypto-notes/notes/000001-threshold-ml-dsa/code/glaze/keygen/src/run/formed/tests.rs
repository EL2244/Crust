//! Cheats, copies and falls that need the state of a run, each beside a twin.
use super::*;
use crate::Alone;
use crate::store::Store;
use glaze_joined::form::{BOUND, Form, LATE, PLAIN};
use glaze_joined::keys::List;
use glaze_joined::wire::prime;

/// Rules that a run leaves out.
#[derive(Clone, Copy, Default)]
pub(super) struct Off {
    pub(super) parcels: bool,
    pub(super) gates: bool,
}

const N: usize = 10;
const SET: [usize; 7] = [0, 1, 2, 3, 7, 8, 9];
const TWO: [u32; 2] = [0b0001111111, 0b1110001111];
const BUILD: Build = [7; 32];

/// A group of 7 of 10 on row 211. With centred set, it takes the paths of large keys.
struct Rig {
    description: Vec<u8>,
    centred: bool,
}

/// Messages and replies by round, the strings on disk, and the first refusal with its round and party.
#[derive(Default)]
struct Tape {
    sent: Vec<Vec<Vec<u8>>>,
    replies: Vec<Vec<Vec<u8>>>,
    disks: Vec<Zeroizing<Vec<u8>>>,
    record: Vec<u8>,
    end: Option<(usize, usize, Abort)>,
}

fn seed(i: usize) -> [u8; 64] {
    [100 + i as u8; 64]
}

fn step(k: KeyGen, reply: &[u8]) -> (KeyGen, Vec<u8>) {
    match k.reply(reply, &Alone) {
        Ok(Next::Send(k, out)) => (*k, out),
        other => panic!("a message: {:?}", other.err()),
    }
}

impl Rig {
    fn new(kind: u8, sets: &[u32], centred: bool) -> Rig {
        let keys: Vec<_> = (0..N).map(|i| store::enrol(&seed(i))).collect();
        let list = List::formed(Form { kind, level: 192 }, &[211], sets).unwrap();
        Rig { description: store::formed::describe(&list, &keys).unwrap(), centred }
    }

    fn setup(&self) -> Setup {
        let mut s = read(&self.description).unwrap();
        if self.centred {
            (s.class.centre, s.few) = (Some([1296 << 16, 54 << 16]), 0);
        }
        s
    }

    fn start(&self, i: usize, fresh: u8) -> (KeyGen, Vec<u8>) {
        KeyGen::begin(self.setup(), &seed(i), i, &BUILD, 1, &[fresh; 64]).unwrap()
    }

    /// Party i after so many replies of a tape.
    fn again(&self, t: &Tape, i: usize, rounds: usize) -> KeyGen {
        (0..rounds).fold(self.start(i, 1).0, |k, round| step(k, &t.replies[round][i]).0)
    }

    /// A whole run. change sees the round, the runs, and their messages or then the replies.
    fn run(
        &self,
        fresh: [u8; N],
        mut change: impl FnMut(usize, &mut [KeyGen], &mut [Vec<u8>], bool),
    ) -> Tape {
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..N).map(|i| self.start(i, fresh[i])).unzip();
        let (mut relay, mut t) = (Relay::on(self.setup()), Tape::default());
        for round in 1..6 {
            change(round, &mut runs, &mut sent, false);
            let mut replies = relay.round(&sent).unwrap();
            change(round, &mut runs, &mut replies, true);
            t.sent.push(core::mem::take(&mut sent));
            for (i, k) in core::mem::take(&mut runs).into_iter().enumerate() {
                match k.reply(&replies[i], &Alone) {
                    Ok(Next::Send(k, out)) => (runs.push(*k), sent.push(out)).0,
                    Ok(Next::Certify { record, stored, message }) => {
                        (t.disks.push(stored), sent.push(message), t.record = record).0
                    }
                    Err(e) => t.end = t.end.or(Some((round, i, e))),
                }
            }
            t.replies.push(replies);
            if t.end.is_some() {
                return t;
            }
        }
        assert_eq!(relay.record().unwrap(), t.record);
        t
    }

    fn honest(&self) -> Tape {
        let t = self.run([1; N], |_, _, _, _| {});
        assert_eq!(t.end, None);
        t
    }

    fn stop(
        &self,
        change: impl FnMut(usize, &mut [KeyGen], &mut [Vec<u8>], bool),
    ) -> Option<(usize, usize, Abort)> {
        self.run([1; N], change).end
    }

    fn load(&self, t: &Tape, i: usize) -> Result<Store, Abort> {
        store::loaded(self.setup(), (&store::kid(&t.record), i), &t.disks[i], &t.replies[4][0])
    }

    /// The key that the shares of SET add up to, if it is short and has the image t.
    fn key(&self, t: &Tape) -> Option<Vec<Int>> {
        let (key, gap) = self.summed(t);
        let short = key.iter().flatten().all(|x| x.abs() < 1 << 12);
        (short && gap.iter().flatten().all(|&x| x == 0)).then_some(key)
    }

    /// The sum of the shares of SET, and t less its image.
    fn summed(&self, t: &Tape) -> (Vec<Int>, Vec<Poly>) {
        let (s, mut sum) = (self.setup(), vec![[0i64; 256]; 11]);
        for i in SET {
            let mut keys = self.load(t, i).unwrap().joined_keys(&[(211, &SET)], &Alone).unwrap();
            let e = keys.entry(0);
            assert_eq!(e.scale, 12 << s.class.list.grid());
            (0..11 * 256).for_each(|c| sum[c / 256][c % 256] += e.share[c / 256][c % 256]);
        }
        let (record, down) = (self.load(t, 0).unwrap(), prime::inverse(1 << s.class.list.grid()));
        let u = record.record().centre().cloned().unwrap_or(vec![[0; 256]; 11]);
        let one = |x: i64, u: i64| {
            let whole = prime::mul(prime::reduce_signed(x), prime::inverse(12)) as i64 - u;
            prime::centre(prime::mul(prime::reduce_signed(whole), down))
        };
        let key: Vec<Int> = (0..11).map(|j| core::array::from_fn(|c| one(sum[j][c], u[j][c]))).collect();
        let gap = less(&last(&t.record), &record.record().public().image(&key));
        (key, gap)
    }
}

/// t of a record.
fn last(record: &[u8]) -> Vec<Poly> {
    store::unpack(&record[record.len() - 6 * PACKED..]).unwrap()
}

/// A short vector that a cheater knows.
fn short() -> Vec<Poly> {
    let value = |j: usize, c: usize| ring::from_signed((7 * j + c * c % 11) as i32 % 9 - 4);
    (0..11).map(|j| core::array::from_fn(|c| value(j, c))).collect()
}

fn less(a: &[Poly], b: &[Poly]) -> Vec<Poly> {
    a.iter().zip(b).map(|(a, b)| core::array::from_fn(|c| ring::sub(a[c], b[c]))).collect()
}

fn times(w: u32, x: &[Poly]) -> Vec<Poly> {
    x.iter().map(|p| p.map(|v| ring::mul(w, v))).collect()
}

/// Lets a run of round 3 send another contribution under its sd.
fn amend(k: &mut KeyGen, sent: &mut [u8], change: impl Fn(&mut [u8])) {
    let pad = |k: &mut KeyGen| {
        let mut s = sealing(&k.run.sid, k.run.i, &k.sd[..]);
        s.squeeze(&mut [0; 64]);
        cover(&mut s, &mut k.run.opening);
    };
    pad(k);
    change(&mut k.run.opening);
    pad(k);
    sent[64..64 + k.run.opening.len()].copy_from_slice(&k.run.opening);
}

/// Adds a vector to the image, which ends a contribution.
fn shift(op: &mut [u8], by: &[Poly]) {
    let at = op.len() - 6 * PACKED;
    let (mut x, mut out) = (store::unpack(&op[at..]).unwrap(), Vec::new());
    (0..6).for_each(|j| ring::add_assign(&mut x[j], &by[j]));
    store::pack(&x, &mut out);
    op[at..].copy_from_slice(&out);
}

/// How party j moves its image, so that the parties from first on move t by a vector.
fn moved(kind: u8, j: usize, first: usize, by: &[Poly]) -> Vec<Poly> {
    if kind == LATE {
        return times(if j == first { 1 << GRID } else { 0 }, by);
    }
    times(points::weight(&points::factors(N, j), !((1 << first) - 1)), by)
}

/// The contributions in a tape.
fn ops(rig: &Rig, t: &Tape) -> Vec<Vec<u8>> {
    let (s, list) = (rig.setup(), &t.replies[2][0]);
    let sid = view(&s, &t.replies[0][0][..64 * N * N]);
    opened(&s, &sid, &list[..list.len() - 32 * (N - 1)], &t.replies[3][0]).unwrap()
}

#[test]
fn honest_runs_give_the_shares_of_a_key_in_each_form() {
    for (kind, sets, centred) in [PLAIN, BOUND, LATE]
        .into_iter()
        .flat_map(|kind| [(kind, &[][..], false), (kind, &TWO, false), (kind, &[], true), (kind, &TWO, true)])
    {
        let rig = Rig::new(kind, sets, centred);
        let t = rig.honest();
        let key = rig.key(&t).expect("a key");
        // The widths are those of 210 pieces, or of ten noises.
        let square =
            |x: &[Int]| x.iter().flatten().map(|v| v * v).sum::<i64>() as f64 / (256 * x.len()) as f64;
        let want = if centred { [12_960.0, 540.0] } else { [210.0 * 5.026 * 51.84, 210.0 * 5.026 * 2.1756] };
        for (got, want) in [square(&key[..5]), square(&key[5..])].into_iter().zip(want) {
            assert!((got / want - 1.0).abs() < 0.15, "{kind} {centred} {got} {want}");
        }
    }
}

#[test]
fn start_tests_the_bytes_of_the_caller_and_reads_the_build() {
    let rig = Rig::new(BOUND, &TWO, false);
    let start = |build: u8, count, fresh: &[u8; 64]| {
        KeyGen::start(&seed(2), 2, &rig.description, &[build; 32], count, fresh).map(|x| x.1)
    };
    assert!(start(1, 1, &[1; 64]).is_ok() && start(1, 1, &[1; 64]) == start(1, 1, &[1; 64]));
    let cm = |build, count, fresh| start(build, count, &[fresh; 64]).unwrap()[..64].to_vec();
    assert!(cm(1, 1, 1) != cm(2, 1, 1) && cm(1, 1, 1) != cm(1, 2, 1) && cm(1, 1, 1) != cm(1, 1, 2));
    for (count, fresh) in [(1, [0; 64]), (1, seed(2)), (0, [1; 64])] {
        assert_eq!(start(1, count, &fresh), Err(Abort::Refused));
    }
    assert_eq!(start(0, 1, &[1; 64]), Err(Abort::Refused));
}

#[test]
fn each_message_and_reply_has_its_length() {
    for kind in [BOUND, LATE] {
        let rig = Rig::new(kind, &TWO, true);
        for (at, long) in (1..5).flat_map(|at| [(at, true), (at, false)]) {
            let change = |round, _: &mut [KeyGen], all: &mut [Vec<u8>], replies| {
                if round == at && replies {
                    let len = all[0].len();
                    all[0].resize(if long { len + 1 } else { len - 1 }, 0);
                }
            };
            assert_eq!(rig.stop(change), Some((at, 0, Abort::Malformed)));
        }
        let (t, mut relay) = (rig.honest(), Relay::on(rig.setup()));
        for (round, (sent, replies)) in t.sent.iter().zip(&t.replies).enumerate() {
            assert_eq!(relay.record().ok(), (round == 4).then(|| t.record.clone()));
            assert_eq!(relay.round(&sent[..N - 1]).err(), Some(Abort::Refused));
            for more in [false, true] {
                let mut bad = sent.clone();
                let len = bad[N - 1].len();
                bad[N - 1].resize(if more { len + 1 } else { len - 1 }, 0);
                assert_eq!(relay.round(&bad).err(), Some(Abort::Malformed));
            }
            assert_eq!(relay.round(sent).as_ref(), Ok(replies));
        }
        assert_eq!(relay.round(&t.sent[4]).err(), Some(Abort::Refused));
        let op = if kind == LATE { 11 * (192 + 1024) + 6 * PACKED } else { 17 * PACKED };
        let lengths = [t.sent[2][0].len(), t.sent[3][0].len(), t.replies[3][0].len()];
        assert_eq!(lengths, [64 + op + 32 * 9, 64 + 32 * 9, 64 * N + 32]);
    }
}

/// One changed bit in a reply to party 3 ends its run: in its own entries, in a listed digest of a parcel or the parcel,
/// in each coin, same and sd, in the first and the last agree, and in each half of the sum of gates.
#[test]
fn each_part_of_a_reply_is_tested() {
    let rig = Rig::new(BOUND, &TWO, false);
    let (size, mut cases) = (64 + 6 * PACKED, Vec::new());
    cases.extend([0, 64, 64 * N - 1].map(|at| (1, 64 * N * 3 + at, Abort::Refused)));
    cases.extend([64 * 3, 64 * (N * 9 + 4), 64 * N * N, 64 * N * N + KEM].map(|at| (1, at, Abort::Test)));
    cases.extend((0..N).map(|j| (2, 64 * j, Abort::Test)));
    cases.extend((0..N - 1).map(|a| (2, 64 * N + 32 * a, Abort::Test)));
    cases.extend([0, 63, 64, size - 1].map(|at| (3, 3 * size + at, Abort::Refused)));
    cases.extend([0, 8].map(|a| (3, N * size + 32 * a, Abort::Test)));
    cases.extend((0..N).map(|j| (4, 64 * j + 63, Abort::Test)));
    cases.extend([0, 15, 16, 31].map(|at| (4, 64 * N + at, Abort::Test)));
    let t = rig.honest();
    for (round, at, why) in cases {
        let mut reply = t.replies[round - 1][3].clone();
        reply[at] ^= 1;
        assert_eq!(rig.again(&t, 3, round - 1).reply(&reply, &Alone).err(), Some(why), "{round} {at}");
    }
    // A digest that others listed for others passes here, and changes the name of the run.
    let mut reply = t.replies[0][3].clone();
    reply[64 * (N * 9 + 5)] ^= 1;
    assert!(step(rig.start(3, 1).0, &reply).0.run.sid != rig.again(&t, 3, 1).run.sid);
}

/// Each value toward a party enters its veil. Its own values do not open it.
#[test]
fn a_veil_opens_under_the_values_of_all_others() {
    let rig = Rig::new(BOUND, &TWO, false);
    for (at, from, place) in [2, 4].into_iter().flat_map(|at| [(at, 0, 64), (at, 9, 351), (at, 4, 200)]) {
        let change = |round, _: &mut [KeyGen], all: &mut [Vec<u8>], replies: bool| {
            if round == at && !replies {
                all[from][place] ^= 1;
            }
        };
        assert_eq!(rig.stop(change), Some((at, 0, Abort::Test)));
    }
    let t = rig.honest();
    let k = rig.again(&t, 2, 3);
    for (which, name) in [(0, k.run.sid), (1, list_name(&k.run.sid, &k.run.listed))] {
        let (sent, shown) = (&t.sent[1 + 2 * which], &t.replies[1 + 2 * which][0][128..192]);
        let toward = |j: usize| sent[j][if j < 2 { 96 } else { 128 }..][..32].to_vec();
        let others: Vec<u8> = (0..N).filter(|&j| j != 2).flat_map(toward).collect();
        let opens = |toward: &[u8]| {
            let mut x = sent[2][..64].to_vec();
            veil(which as u8, &name, 2, toward, &mut x);
            x == shown
        };
        assert!(opens(&others) && !opens(&sent[2][64..]));
        assert!(sent[2][..32] != shown[..32] && sent[2][32..64] != shown[32..]);
    }
    let mut all = [0; 32];
    sum(&[[1; 32], [2; 32], [4; 32]].concat(), &mut all);
    assert_eq!(all, [7; 32]);
    let of = |which, name: u8, i| {
        let mut x = [0; 64];
        veil(which, &[name; 64], i, &[0; 288], &mut x);
        x
    };
    assert!(of(0, 0, 0) != of(1, 0, 0) && of(0, 0, 0) != of(0, 1, 0) && of(0, 0, 0) != of(0, 0, 1));
    let gates =
        [gate(&[0; 64], 0, 1, &[0; 64]), gate(&[1; 64], 0, 1, &[0; 64]), gate(&[0; 64], 1, 0, &[0; 64])];
    assert!(gates[0] != gates[1] && gates[0] != gates[2] && gates[0] != gate(&[0; 64], 0, 1, &[1; 64]));
}

/// A contribution shows only with its sd, and a fault at a copy sends another one under another pad.
#[test]
fn a_pad_serves_one_contribution() {
    let rig = Rig::new(BOUND, &TWO, false);
    let t = rig.honest();
    let (op, end) = (&ops(&rig, &t)[2], 64 + 6 * PACKED);
    let equal = |a: &[u8], b: &[u8]| a.iter().zip(b).filter(|(a, b)| a == b).count();
    assert!(equal(op, &t.sent[2][2][64..end]) < 64);
    let sent = |fault: u8, sid: u8| {
        let mut k = rig.again(&t, 2, 1);
        k.run.opening = Zeroizing::new(op.clone());
        k.run.opening[0] ^= fault;
        k.run.sid[0] ^= sid;
        (k.bind(), **k.sd)
    };
    assert_eq!(sent(0, 0).0, t.sent[2][2][..end]);
    assert!(equal(&sent(0, 0).0, &sent(1, 0).0) < 64 && sent(0, 0).1 != sent(0, 1).1);
}

/// Parties 0, 1 and 3 are corrupt. They alone hold the first seed beside party 2, which runs again on its old bytes.
/// All others are good, so the coordinator has only what they sent once.
struct Replay {
    rig: Rig,
    t: Tape,
}

impl Replay {
    fn new() -> Replay {
        let rig = Rig::new(BOUND, &TWO, false);
        Replay { t: rig.honest(), rig }
    }

    /// The reply of round 1 to party 2 with another first seed from party 0, whose digest is listed or not.
    fn parcel(&self, first: u8, listed: bool) -> Vec<u8> {
        let mut c = self.rig.start(0, 1).0.run;
        c.seeds[..32].fill(first);
        let (mut new, mut reply) = (Vec::new(), self.t.replies[0][2].clone());
        c.seal(2, &dealt_by(&c.held, 0), &mut new).unwrap();
        reply[64 * N * N..][..new.len()].copy_from_slice(&new);
        if listed {
            reply[128..192].copy_from_slice(&parcel(&c.s.did, 0, 2, &new));
        }
        reply
    }

    /// The values same toward party 2: new ones of the corrupt parties, and the old ones of the others.
    fn sames(&self, k: &KeyGen) -> Vec<u8> {
        let mut out = self.t.replies[1][2][64 * N..].to_vec();
        out[..96].copy_from_slice(&k.run.expected[..96]);
        out
    }

    /// How round 3 of party 2 ends on this seed, with its rests stretched by so many thousandths.
    fn verdict(&self, first: u8, stretch: i64, listed: bool, off: bool) -> (usize, Option<Abort>) {
        let mut k = self.rig.start(2, 1).0;
        (k.off.parcels, k.run.s.class.stretch) = (off, stretch);
        let k = match k.reply(&self.parcel(first, listed), &Alone) {
            Ok(Next::Send(k, _)) => *k,
            other => return (2, other.err()),
        };
        let reply = [&self.t.replies[1][2][..64 * N], &self.sames(&k)].concat();
        (3, k.reply(&reply, &Alone).err())
    }
}

/// A dealer replays a hit party on seeds of its choice, after the salt has shown. With no test of the listed digests
/// the verdict of the key check shows. With it the run ends alike on all seeds.
#[test]
fn a_replay_shows_no_verdict() {
    let r = Replay::new();
    // A length at which one seed passes and another fails stands for the dealer's search.
    let most = |first: u8| {
        let (mut passes, mut fails) = (1000, 1512);
        while fails - passes > 1 {
            let by = (fails + passes) / 2;
            *(if r.verdict(first, by, false, true).1.is_none() { &mut passes } else { &mut fails }) = by;
        }
        (passes, first)
    };
    let mut found = [most(1), most(2), most(3)];
    found.sort();
    let (one, two) = (found[2], found[0]);
    assert!(two.0 < one.0, "{found:?}");
    let both = |listed, off| [one.1, two.1].map(|first| r.verdict(first, one.0, listed, off));
    assert_eq!(both(false, true), [(3, None), (3, Some(Abort::Own))]);
    assert_eq!(both(false, false), [(2, Some(Abort::Test)); 2]);
    assert_eq!(both(true, false), [(3, Some(Abort::Test)); 2]);
}

/// The coin of a hit party opens on the list of the good parties, and on no other. Version 2 sends it bare.
#[test]
fn a_replay_shows_no_coin_on_another_list() {
    let r = Replay::new();
    let coin = &r.t.replies[1][0][128..192];
    for (reply, opens) in [(r.t.replies[0][2].clone(), true), (r.parcel(9, true), false)] {
        let (k, mut sent) = step(r.rig.start(2, 1).0, &reply);
        veil(0, &k.run.sid, 2, &r.sames(&k), &mut sent[..64]);
        assert_eq!(sent[..64] == *coin, opens);
        let cms: Vec<u8> = reply[..64 * N * N].chunks(64 * N).flat_map(|e| e[..64].to_vec()).collect();
        let bare = r.rig.start(2, 1).0.run.compare(&[&cms, &reply[64 * N * N..]].concat()).unwrap();
        assert_eq!(bare[..64], *coin);
    }
}

/// The parties from first on move t to the image of their short vector, since they know t from a first run.
fn plant(kind: u8, first: usize, t: &[Poly], runs: &mut [KeyGen], sent: &mut [Vec<u8>]) {
    for j in first..N {
        let by = less(&image(&runs[j].run.s, &runs[j].run.rho, &short()), t);
        amend(&mut runs[j], &mut sent[j], |op| shift(op, &moved(kind, j, first, &by)));
    }
}

fn planted(rig: &Rig, record: &[u8]) -> bool {
    last(record) == *image(&rig.setup(), &record[256..288].try_into().unwrap(), &short())
}

/// A limit: if all honest parties repeat their bytes, a coalition plants a key, and in the late form one party does.
/// One good party stops it.
#[test]
fn limit_a_key_is_planted_only_if_all_honest_parties_repeat() {
    for (kind, first) in [(BOUND, 4), (LATE, 9)] {
        let rig = Rig::new(kind, &TWO, false);
        let t = last(&rig.honest().record);
        for good in [false, true] {
            let mut fresh = [1; N];
            fresh[0] += good as u8;
            let end = rig.run(fresh, |round, runs, sent, replies| {
                if round == 3 && !replies {
                    plant(kind, first, &t, runs, sent);
                }
            });
            assert_eq!((end.end, planted(&rig, &end.record)), (None, !good));
        }
    }
}

/// Parties 1 to 3 run again on a second list, on which the parties from 4 on plant a key. Party 0 is good and sends no
/// gate on it, so they send sd under a veil that stays shut and sign nothing. With no test of the gates they sign the
/// planted key, which then lacks one signature only. They sign it too if party 0 runs again.
#[test]
fn a_replay_signs_no_second_list() {
    let rig = Rig::new(BOUND, &TWO, false);
    let first = rig.honest();
    for (off, good) in [(false, true), (true, true), (false, false)] {
        let mut runs: Vec<_> = (0..N).map(|i| rig.again(&first, i, 2)).collect();
        let mut sent = first.sent[2].clone();
        plant(BOUND, 4, &last(&first.record), &mut runs, &mut sent);
        let mut relay = Relay::on(rig.setup());
        (0..2).for_each(|round| drop(relay.round(&first.sent[round])));
        let replies = relay.round(&sent).unwrap();
        let (runs, mut sent): (Vec<_>, Vec<_>) =
            runs.into_iter().zip(&replies).map(|(k, reply)| step(k, reply)).unzip();
        if good {
            sent[0] = first.sent[3][0].clone();
        }
        let replies = relay.round(&sent).unwrap();
        for (i, mut k) in runs.into_iter().enumerate().take(4).skip(1) {
            // The sd of the copies show only where no party is good. The coordinator puts in those of the first run.
            assert_eq!(replies[i][64 * i..][..64] == first.replies[3][0][64 * i..][..64], !good);
            k.off.gates = off;
            match k.reply(&[&first.replies[3][0][..64 * N], &replies[i][64 * N..]].concat(), &Alone) {
                Ok(Next::Certify { record, .. }) => assert!((off || !good) && planted(&rig, &record)),
                other => assert!(!off && good && other.err() == Some(Abort::Test)),
            }
        }
    }
}

/// A copy that signs two records takes two hedges.
#[test]
fn the_hedge_names_the_record() {
    let rig = Rig::new(BOUND, &TWO, false);
    let t = rig.honest();
    let k = rig.again(&t, 5, 3);
    let text = store::certifies(&store::kid(&t.record), 5);
    let hedge = hash("glaze/key-hedge", &[&k.hedge[..], &text]).digest32();
    assert_eq!(ext::sign(&k.run.signer[0], store::CONTEXT, &text, &hedge).unwrap(), t.sent[4][5]);
    assert!(k.run.signer[1] == [0; 32] && **k.hedge != [0; 64] && **k.hedge != **rig.again(&t, 4, 0).hedge);
}

/// Points of images fix what each party holds: after the fall of six parties, the listed point of a seventh gives the
/// image of its sum of pieces. In the late form each part is masked, and only the sum over all parties is short.
#[test]
fn points_show_and_masked_sums_do_not() {
    let rig = Rig::new(BOUND, &TWO, false);
    let images: Vec<_> = ops(&rig, &rig.honest()).iter().map(|op| store::unpack(op).unwrap()).collect();
    assert!(aligned(&images, 7));
    let rig = Rig::new(LATE, &TWO, true);
    let (mut dealt, p) = (Vec::new(), parts(&rig.setup()));
    let t = rig.run([1; N], |round, runs, replies, after| {
        if round == 2 && after {
            for (k, reply) in runs.iter().zip(replies) {
                let (c, (rho, salt)) = (&k.run, toss(&k.run.sid, &reply[..64 * N]));
                let source = crate::draws::Source::new(&c.s.class, &c.sid, &salt, c.i);
                let made = crate::rests::direct(&source, &c.seeds, &[], &Alone).unwrap();
                let own: Vec<_> = made.totals.carried[..11].iter().map(glaze::fips::reduce).collect();
                dealt.push((own.clone(), image(&c.s, &rho, &own).to_vec()));
            }
        }
    });
    let (all, mut wide, mut sum) = (ops(&rig, &t), vec![0u32; 2816], vec![[0; 256]; 6]);
    for (l, op) in all.iter().enumerate() {
        let fractions = wire::unpack(&op[..p[0]], GRID, 2816).unwrap();
        let bare = |c: usize| ring::centre(dealt[l].0[c / 256][c % 256]) as u32 & 63;
        assert!((0..2816).filter(|&c| fractions[c] == bare(c)).count() < 100);
        let words = op[p[0]..p[0] + p[1]].chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap()));
        wide.iter_mut().zip(words).for_each(|(to, x)| *to = to.wrapping_add(x));
        let small = wide.iter().filter(|&&x| (x as i32).unsigned_abs() < 1 << 24).count();
        assert!(if l + 1 < N { small < 60 } else { small == 2816 });
        let off = less(&store::unpack(&op[p[0] + p[1]..]).unwrap(), &dealt[l].1);
        (0..6).for_each(|j| ring::add_assign(&mut sum[j], &off[j]));
        assert_eq!(sum.iter().flatten().filter(|&&x| x == 0).count() > 8, l + 1 == N);
    }
    assert!(sum == vec![[0; 256]; 6]);
}

/// A false image from up to N - T parties is refused where points open. A limit: in the late form one party spoils the
/// key unseen.
#[test]
fn limit_a_false_image_passes_in_the_late_form() {
    for (kind, first, passes) in [(BOUND, 9, false), (BOUND, 7, false), (BOUND, 6, true), (LATE, 9, true)] {
        let rig = Rig::new(kind, &TWO, false);
        let t = rig.run([1; N], |round, runs, sent, replies| {
            for j in (first..N).filter(|_| round == 3 && !replies) {
                let by = image(&runs[j].run.s, &runs[j].run.rho, &short());
                amend(&mut runs[j], &mut sent[j], |op| shift(op, &moved(kind, j, first, &by)));
            }
        });
        assert_eq!(t.end, (!passes).then_some((4, 0, Abort::Test)));
        // The gap is far too long for any signature of these shares to pass.
        let long = |x: &&u32| ring::centre(**x).abs() > 1 << 18;
        assert!(!passes || rig.summed(&t).1.iter().flatten().filter(long).count() > 1200);
    }
}

/// The bound on u_0, at both ends, and the range of packed values.
#[test]
fn opened_values_keep_their_ranges() {
    for kind in [BOUND, LATE] {
        let rig = Rig::new(kind, &TWO, true);
        let (s, all) = (rig.setup(), ops(&rig, &rig.honest()));
        let (p, top) = (parts(&s), 1i32 << (18 + s.class.list.grid()));
        let with = |at: usize, bytes: &[u8]| {
            let mut ops = vec![vec![0; all[0].len()]; N];
            ops[9][at..at + bytes.len()].copy_from_slice(bytes);
            if kind == LATE { from_sums(&s, &[1; 32], &ops) } else { from_points(&s, &[1; 32], &ops) }
        };
        for (x, fits) in [(top - 1, true), (1 - top, true), (top, false), (-top, false)] {
            for at in [p[0], p[0] + p[1] - if kind == LATE { 4 } else { PACKED }] {
                let bytes = if kind == LATE { x as u32 } else { ring::from_signed(x) }.to_le_bytes();
                let got = with(at, &bytes[..3 + (kind == LATE) as usize]);
                assert_eq!(got.err(), (!fits).then_some(Abort::Test));
            }
        }
        assert_eq!(with(p[0] + p[1], &ring::Q.to_le_bytes()[..3]).err(), Some(Abort::Malformed));
        if kind == LATE {
            // U rises from U_0 to the fraction, and t is the sum of the images less that of U, over 64.
            let mut ops = vec![vec![0; all[0].len()]; N];
            (ops[1][0], ops[2][0], ops[3][p[0] + p[1]]) = (40, 30, 134);
            ops[4][p[0]..p[0] + 4].copy_from_slice(&(-100i32).to_le_bytes());
            let (u, t) = from_sums(&s, &[1; 32], &ops).unwrap();
            assert_eq!((ring::centre(u[0][0]), u[11][0]), (-1, 6));
            let mut whole = vec![[0; 256]; 11];
            whole[0][0] = ring::from_signed(-58);
            let mut back = times(64, &t);
            (0..6).for_each(|j| ring::add_assign(&mut back[j], &image(&s, &[1; 32], &whole)[j]));
            assert!(back[0][0] == 134 && back.iter().flatten().skip(1).all(|&x| x == 0));
        }
    }
}

/// A failed draw or check ends the run before it commits, a draw that differs is seen before anyone opens, and a fault
/// in memory ends the run before it signs.
#[test]
fn faults_end_the_run() {
    for (kind, sets) in [BOUND, LATE].into_iter().flat_map(|k| [(k, &[][..]), (k, &TWO)]) {
        let rig = Rig::new(kind, sets, true);
        let t = rig.honest();
        for fault in 0..6 {
            let mut k = rig.again(&t, 3, 1);
            if fault < 5 {
                k.run.s.class.spoil = Some(fault)
            } else {
                k.run.s.class.stretch = 1500
            }
            assert_eq!(k.reply(&t.replies[1][3], &Alone).err(), Some(Abort::Own));
        }
        for (level, first) in [(0, 0), (1, 1), (3, 7)] {
            let mut k = rig.again(&t, 4, 1);
            k.run.s.class.bend = std::sync::Arc::new(Some((level, first)).into());
            match k.reply(&t.replies[1][4], &Alone) {
                Ok(Next::Send(_, out)) => {
                    let from = out.len() - 32 * (N - 1);
                    assert!(level > 0 && out[from..] != t.sent[2][4][from..]);
                }
                other => assert!(level == 0 && other.err() == Some(Abort::Own)),
            }
        }
        for place in 0..3 {
            let mut k = rig.again(&t, 3, 3);
            let r = &mut k.run;
            *[&mut r.roots[5][63], r.seeds.last_mut().unwrap_or(&mut r.entries[0]), &mut r.signer[1][0]]
                [place] ^= 1;
            assert_eq!(k.reply(&t.replies[3][3], &Alone).err(), (place < 2).then_some(Abort::Own));
        }
    }
}

/// A fault in a batch that the common sums have read changes nothing that is kept, and one in the sums of a level, in a
/// share, in Y or after the rounding ends the run or Keys, off the grid and on it.
#[test]
fn a_sum_that_differs_is_seen() {
    let slip = |at: u8| std::sync::Arc::new(std::sync::Mutex::new(Some(at)));
    for kind in [BOUND, LATE] {
        let (listed, all) = (Rig::new(kind, &TWO, true), Rig::new(kind, &[], false));
        let (t, u) = (listed.honest(), all.honest());
        let keys = |at: u8| {
            let mut s = all.setup();
            s.class.slip = slip(at);
            let store = store::loaded(s, (&store::kid(&u.record), 2), &u.disks[2], &u.replies[4][0]).unwrap();
            let two: [(u8, &[usize]); 2] = [(211, &SET), (211, &[0, 1, 2, 3, 4, 5, 6])];
            let parts = |mut k: store::JoinedKeys| {
                [0, 1].map(|x| k.entry(x)).map(|e| [&e.share[..], &e.rest].concat())
            };
            store.joined_keys(&two, &Alone).map(parts)
        };
        for at in 0..9 {
            let end = listed.run([1; N], |round, runs, _, replies| {
                if round == 2 && !replies {
                    runs[2].run.s.class.slip = slip(at);
                }
            });
            assert_eq!(end.end, (at > 0).then_some((2, 2, Abort::Own)), "place {at}");
            assert!(at > 0 || end.disks == t.disks);
            assert!(keys(at) == if at > 0 { Err(Abort::Test) } else { Ok(keys(10).unwrap()) }, "place {at}");
        }
        // A fault in a dealt piece between p and f and the common sums leaves the contribution, and the tags end the run.
        let end = listed.run([1; N], |round, runs, _, replies| {
            if round == 2 && !replies {
                runs[2].run.s.class.slip = slip(9);
            }
        });
        let tags = t.sent[2][2].len() - 32 * (N - 1);
        assert_eq!(end.end.map(|stop| (stop.0, stop.2)), Some((3, Abort::Test)));
        assert!(end.sent[2][2][..tags] == t.sent[2][2][..tags] && keys(9) == Err(Abort::Test));
    }
}

/// A run keeps no secret past its last use.
#[test]
fn a_run_drops_each_secret_after_its_last_use() {
    for sets in [&[][..], &TWO] {
        let look = |round, runs: &mut [KeyGen], _: &mut [Vec<u8>], replies: bool| {
            if let (Some(k), false) = (runs.get(2), replies) {
                let r = &k.run;
                assert_eq!((**r.kem == [0; 64], **r.run == [0; 64]), (round > 1, round > 2));
                assert_eq!((r.sent.is_empty(), **k.sd == [0; 64]), (round > 1, round != 3));
                assert_eq!(r.seeds.is_empty(), round > 2 && !sets.is_empty());
            }
        };
        assert_eq!(Rig::new(LATE, sets, false).stop(look), None);
    }
}

/// A record and a stored string on the grid: a low part of 64 is refused, and a long rest under a true tag fails the
/// check, in its high part, while a change of the low part gives another rest.
#[test]
fn a_store_on_the_grid_keeps_both_parts() {
    let rig = Rig::new(LATE, &TWO, false);
    let t = rig.honest();
    for (x, why) in [(63, None), (64, Some(Abort::Malformed))] {
        let mut record = t.record.clone();
        record[288] = x;
        assert_eq!(store::formed::name(&rig.description, &record).err(), why);
    }
    // The high part of U lies from -2^18 to 2^18.
    let large = Rig::new(LATE, &TWO, true);
    let end = large.honest();
    for (x, fits) in [(1 << 18, true), (-(1 << 18), true), ((1 << 18) + 1, false), (-(1 << 18) - 1, false)] {
        let (mut record, mut high) = (end.disks[0].to_vec(), Vec::new());
        store::pack(&[[ring::from_signed(x); 256]], &mut high);
        record[290 + 10 * PACKED..][..PACKED].copy_from_slice(&high);
        let why = store::loaded(large.setup(), (&[0; 64], 0), &record, &end.replies[4][0]).err();
        assert_eq!(why, Some(if fits { Abort::Refused } else { Abort::Malformed }));
    }
    let (kid, body) = (store::kid(&t.record), 2 + t.record.len());
    let rest = |at: usize, bit: u8| {
        let (mut bad, end) = (t.disks[2].to_vec(), t.disks[2].len() - 32);
        bad[body + 32 * (N - 1) + at] ^= bit;
        let tag = store::tag(&kid, 2, &bad[body..end]);
        bad[end..].copy_from_slice(&tag[..]);
        let store = store::formed::load(&rig.description, (&kid, 2), &bad, &t.replies[4][0]).unwrap();
        store.joined_keys(&[(211, &SET)], &Alone).map(|mut k| k.entry(0).rest[0][0])
    };
    let good = rest(0, 0).unwrap();
    assert_eq!(rest(44 * PACKED + 1, 0x40), Err(Abort::Own));
    assert_eq!((rest(44 * PACKED, 1).unwrap() ^ good, rest(55 * PACKED, 1).unwrap() ^ good), (1 << 12, 1));
    let all = Rig::new(LATE, &[], false);
    let again = all.honest();
    assert!(all.load(&again, 2).unwrap().joined_keys(&[(201, &SET)], &Alone).is_err());
}
