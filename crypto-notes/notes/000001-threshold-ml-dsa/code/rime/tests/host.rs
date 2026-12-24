//! Slips of a host that would convict an honest party or break the order of batches, each beside a twin: stale replies
//! end in silence, and the other calls refuse.
use rime::*;

fn run(d: &[u8], seeds: &[Key], fresh: u8) -> Option<Vec<u8>> {
    let mut relay = Relay::new(d).unwrap();
    let start = |(i, s)| KeyGen::start_at(i as u16 + 1, s, d, &[fresh; 32]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = seeds.iter().enumerate().map(start).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&sent).unwrap();
        sent.clear();
        for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply).ok()? {
                Next::Round(run, message) => {
                    runs.push(*run);
                    sent.push(message);
                }
                Next::Certified(message) => sent.push(message),
            }
        }
    }
    relay.finish(&sent).ok()
}

/// A description of 2 of 3, its seeds, and the data of two runs on it.
fn two(suite: Suite) -> (Vec<u8>, Vec<Key>, Vec<u8>, Vec<u8>) {
    let seeds: Vec<Key> = (1..=3).map(|i| [i; 32]).collect();
    let keys: Vec<_> = seeds.iter().map(|s| identity_key(s).unwrap()).collect();
    let d = describe(suite, false, 2, b"group", &keys);
    let data = |from: u8| (from..from + 20).find_map(|f| run(&d, &seeds, f)).unwrap();
    let (a, b) = (data(1), data(21));
    (d, seeds, a, b)
}

const NAMES: [Key; 2] = [[7; 32], [8; 32]];
const SALTS: [Key; 2] = [[1; 32], [2; 32]];
const REFUSED: Option<Abort> = Some(Abort::Refused);

fn open() -> (Vec<OpenSigner>, Group, Group) {
    let (d, seeds, a, b) = two(Suite::Open65);
    let x = seeds.iter().map(|s| OpenSigner::recover(s, &d, &a).unwrap()).collect();
    (x, group(&d, &a).unwrap(), group(&d, &b).unwrap())
}

fn clear() -> (Vec<ClearSigner>, ClearGroup, ClearGroup) {
    let (d, seeds, a, b) = two(Suite::Clear65);
    let x = seeds.iter().map(|s| ClearSigner::recover(s, &d, &a).unwrap()).collect();
    (x, ClearGroup::new(&d, &a).unwrap(), ClearGroup::new(&d, &b).unwrap())
}

/// The hash of the crate on a label and a list of parts.
fn hashed<const N: usize>(label: &str, list: &[&[u8]]) -> [u8; N] {
    let (mut input, mut out) = (label.as_bytes().to_vec(), [0; N]);
    input.resize(64, 0);
    for part in list {
        input.extend((part.len() as u64).to_le_bytes());
        input.extend(*part);
    }
    parts::shake256(&input, &mut out);
    out
}
/// A value in the frame of party i on a step and a request.
fn frame(g: &Group, i: u8, step: u8, request: &[u8], value: &[u8]) -> Vec<u8> {
    let head: Digest = hashed("rime/keygen/reply", &[g.gid(), &[i, 0], &[step, 0], request]);
    [&head[..], value].concat()
}
/// Whether the reply stands in this frame.
fn framed(g: &Group, i: u8, step: u8, request: &[u8], reply: &[u8]) -> bool {
    frame(g, i, step, request, &reply[64..]) == reply
}

#[test]
fn each_reply_of_the_open_form_names_key_party_step_and_request() {
    let (x, g, _) = open();
    let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
    let q = s.offer(&g, &NAMES).unwrap();
    assert_eq!(q, NAMES);
    let ((o1, h1), (o2, h2)) = (x[0].offer(&q[0], &[1; 48]).unwrap(), x[1].offer(&q[1], &[2; 48]).unwrap());
    assert!(framed(&g, 1, 1, &q[0], &h1) && framed(&g, 2, 1, &q[1], &h2));
    let q = s.begin(&g, &[h1, h2], &SALTS).unwrap();
    let (a, b) = (x[0].commit(o1, &q[0], &[3; 48]).unwrap(), x[1].commit(o2, &q[1], &[4; 48]).unwrap());
    assert!(framed(&g, 1, 2, &q[0], &a.2));
    s.committed(&g, &[a.2, b.2]).unwrap();
    let q = s.reveal(&g, b"c", b"m", &[5; 32]).unwrap();
    let asked = x[0].read_reveal(a.0, &q[0]).unwrap();
    assert_eq!((asked.signers(), asked.ctx(), asked.msg()), (3, &b"c"[..], &b"m"[..]));
    let (state, early) = x[0].reveal(asked, g.gid(), 3, b"c", b"m").unwrap();
    assert!(framed(&g, 1, 3, &q[0], &early));
    let q = s.request_pair(&g, 1, &early).unwrap();
    let asked = x[1].read_pair(b.0, &q).unwrap();
    assert_eq!(asked.request().msg(), b"m");
    let reply = x[1].reveal_and_sign(asked, g.gid(), 3, b"c", b"m").unwrap();
    assert!(framed(&g, 2, 6, &q, &reply));
    // The local value stays the one that was judged.
    assert_eq!([s.request_pair(&g, 1, &early).err(), s.request_pair(&g, 2, &[]).err()], [REFUSED; 2]);
    assert_eq!(s.revealed(&g, &[early, reply.clone()]).err(), REFUSED);
    let q = s.revealed(&g, &[vec![], reply]).unwrap();
    let last = x[0].sign(state, &q[0]).unwrap();
    assert!(q[1].is_empty() && framed(&g, 1, 4, &q[0], &last));
    assert!(s.signed(&g, &[last, vec![]]).unwrap().is_some());
    for len in [31, 33] {
        assert_eq!(x[0].offer(&vec![0; len], &[1; 48]).err(), Some(Abort::Malformed));
    }
}

/// In the second run party 2 complains falsely about party 1 after Sign in mode 1.
#[test]
fn so_does_each_reply_of_the_clear_form() {
    let (x, c, _) = clear();
    let (g, gid) = (c.group(), c.group().gid());
    for complain in [false, true] {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 1, &NAMES).unwrap();
        assert_eq!(q[1], [&NAMES[1][..], &[1]].concat());
        let ((o1, h1), (o2, h2)) =
            (x[0].offer(&q[0], &[1; 48]).unwrap(), x[1].offer(&q[1], &[2; 48]).unwrap());
        assert!(framed(g, 2, 1, &q[1], &h2));
        let (hd, q) = (h1[64..].to_vec(), s.begin(&c, &[h1, h2], &SALTS, 1).unwrap());
        let (a, b) = (x[0].commit(o1, &q[0], &[3; 48]).unwrap(), x[1].commit(o2, &q[1], &[4; 48]).unwrap());
        assert!(framed(g, 2, 2, &q[1], &b.2));
        s.committed(&c, &[a.2, b.2]).unwrap();
        let q = s.reveal(&c, b"c", b"m", &[5; 32]).unwrap();
        let asked = x[0].read_reveal(a.0, &q[0]).unwrap();
        assert_eq!((asked.signers(), asked.ctx(), asked.msg()), (3, &b"c"[..], &b"m"[..]));
        let (state, early) = x[0].reveal(asked, gid, 3, b"c", b"m").unwrap();
        assert!(framed(g, 1, 3, &q[0], &early));
        let q = s.request_pair(&c, 1, &early).unwrap();
        let asked = x[1].read_pair(b.0, &q).unwrap();
        assert_eq!(asked.request().ctx(), b"c");
        let (far, reply) = x[1].reveal_and_sign(asked, gid, 3, b"c", b"m").unwrap();
        let reply = reply.unwrap();
        assert!(framed(g, 2, 6, &q, &reply));
        assert_eq!([s.request_pair(&c, 1, &early).err(), s.request_pair(&c, 2, &[]).err()], [REFUSED; 2]);
        assert_eq!(s.revealed(&c, &[early, reply.clone()]).err(), REFUSED);
        // A Reveal value of 464 bytes begins the reply.
        let reply = if complain { [&reply[..64 + 464], &[1, 1, 0]].concat() } else { reply };
        let Ok(Judged::Passed(q)) = s.revealed(&c, &[vec![], reply]) else { panic!("Reveal passes") };
        s.forget(2);
        let (near, value) = x[0].sign(state, &q[0]);
        assert!(q[1].is_empty() && framed(g, 1, 4, &q[0], value.as_ref().unwrap()));
        match s.signed(&c, &[value.unwrap(), vec![]]).unwrap() {
            Judged::Passed(_) => {
                let q = s.want().unwrap();
                let values = [x[0].respond(near, &q[0]).1.unwrap(), x[1].respond(far, &q[1]).1.unwrap()];
                assert!(!complain && s.want().is_none() && framed(g, 2, 5, &q[1], &values[1]));
                assert!(s.responded(&c, &values).unwrap().is_some() && !s.is_open());
            }
            Judged::Disputed(q) => {
                assert!(s.want().is_none() && s.is_open());
                assert_eq!(
                    [s.offer(&c, 1, &NAMES).err(), s.accused(&c, &[vec![], vec![]]).err()],
                    [REFUSED; 2]
                );
                let (a, b) = (x[0].attest(near, &q[0], &[1; 32]), x[1].attest(far, &q[1], &[1; 32]));
                let ((kept, a), b) = (a.unwrap(), b.unwrap().1);
                assert!(complain && framed(g, 1, 7, &q[0], &a) && s.answers(&c, 2, &b));
                assert_eq!(s.attested(&c, &[b.clone(), a.clone()]).err(), REFUSED);
                assert_eq!(s.attested(&c, std::slice::from_ref(&a)).err(), REFUSED);
                let Ok(Attested::Verdict(v)) = s.attested(&c, &[a, b.clone()]) else {
                    panic!("equal claims")
                };
                assert_eq!((v.convicted, v.suspects, s.order(), s.is_open()), (2, 0, &[1, 3, 2][..], false));
                // The partner's true claim is no evidence.
                assert_eq!(x[0].accuse(kept, &[&hd[..], &b[64..]].concat()).err(), REFUSED);
            }
        }
    }
    for request in [&[0; 31][..], &[0; 32], &[0; 34], &[2; 33]] {
        assert_eq!(x[0].offer(request, &[1; 48]).err(), Some(Abort::Malformed));
    }
    assert_eq!(ClearCoordinator::new(&c, &[1, 2, 3]).unwrap().offer(&c, 2, &NAMES).err(), REFUSED);
}

#[test]
fn bytes_under_another_frame_answer_nothing() {
    let (x, g, other) = open();
    let mut s = OpenCoordinator::new(&g, &[2, 3, 1]).unwrap();
    let early = x[1].offer(&NAMES[0], &[1; 48]).unwrap().1;
    assert!(!s.answers(&g, 2, &early), "no request yet");
    let q = s.offer(&g, &NAMES).unwrap();
    let value = &early[64..];
    assert!(s.answers(&g, 2, &early) && !s.answers(&other, 2, &early));
    assert!(!s.answers(&g, 1, &early) && !s.answers(&g, 3, &early) && !s.answers(&g, 17, &early));
    assert!(!s.answers(&g, 1, &frame(&g, 1, 1, &q[0], value)), "no signer");
    let wrong =
        [frame(&other, 2, 1, &q[0], value), frame(&g, 3, 1, &q[0], value), frame(&g, 2, 2, &q[0], value)];
    assert!(wrong.iter().chain([&frame(&g, 2, 1, &q[1], value)]).all(|b| !s.answers(&g, 2, b)));
    for at in 0..64 {
        let mut changed = early.clone();
        changed[at] ^= 1;
        assert!(!s.answers(&g, 2, &changed) && !s.answers(&g, 2, &early[..=at]));
    }
    assert!(s.answers(&g, 2, &early[..65]));
}

/// How the replies of parties 1 and 2 to Commit reach a coordinator.
#[derive(Clone, Copy, PartialEq)]
enum Link {
    /// As they were sent.
    Sent,
    /// Replies that answer no request are dropped, and the timer ends.
    Timed,
    /// Each value is taken as a reply to this request, as on a link with no frames.
    Bare,
}
fn carried(g: &Group, how: Link, q: &[Vec<u8>], v: [Vec<u8>; 2]) -> Vec<Vec<u8>> {
    let one = |(m, v): (usize, Vec<u8>)| match how {
        Link::Timed if !framed(g, m as u8 + 1, 2, &q[m], &v) => vec![],
        Link::Bare => frame(g, m as u8 + 1, 2, &q[m], &v[64..]),
        _ => v,
    };
    v.into_iter().enumerate().map(one).collect()
}

/// The end of an open session up to revealed and its suspects, on handles that a run on another key passes on, or with
/// a stored reply of party 2 to the Commit request of another session.
fn open_run(how: Link, foreign: bool, stored: bool) -> (Option<Abort>, Parties) {
    let (x, own, other) = open();
    let g = if foreign { &other } else { &own };
    let ((o1, h1), (o2, h2)) =
        (x[0].offer(&NAMES[0], &[1; 48]).unwrap(), x[1].offer(&NAMES[1], &[2; 48]).unwrap());
    let begin = |salt| {
        let mut s = OpenCoordinator::new(g, &[1, 2, 3]).unwrap();
        let q = s.offer(g, &NAMES).unwrap();
        let hs = [frame(g, 1, 1, &q[0], &h1[64..]), frame(g, 2, 1, &q[1], &h2[64..])];
        let q = s.begin(g, &hs, &[[1; 32], [salt; 32]]).unwrap();
        (s, q)
    };
    let ((mut s, q), lost) = (begin(2), begin(if stored { 3 } else { 2 }).1);
    let (a, b) = (x[0].commit(o1, &q[0], &[3; 48]).unwrap(), x[1].commit(o2, &lost[1], &[4; 48]).unwrap());
    let run = || {
        s.committed(g, &carried(g, how, &q, [a.2, b.2]))?;
        let q = s.reveal(g, b"", b"m", &[5; 32])?;
        let reveal = |p: &OpenSigner, c, q| p.reveal(p.read_reveal(c, q)?, own.gid(), 3, b"", b"m");
        let v = [reveal(&x[0], a.0, &q[0])?.1, reveal(&x[1], b.0, &q[1])?.1];
        let v = [0, 1].map(|m| frame(g, m as u8 + 1, 3, &q[m], &v[m][64..]));
        s.revealed(g, &v).map(drop)
    };
    (run().err(), s.suspects())
}

#[test]
fn open_handles_of_another_run_and_stored_replies_convict_nobody() {
    assert_eq!([Link::Sent, Link::Timed].map(|how| open_run(how, false, false)), [(None, 0); 2], "the twins");
    assert_eq!([open_run(Link::Sent, true, false), open_run(Link::Sent, false, true)], [(REFUSED, 0); 2]);
    let nobody = Some(Abort::Nobody);
    assert_eq!(
        [open_run(Link::Timed, true, false), open_run(Link::Timed, false, true)],
        [(nobody, 3), (nobody, 2)]
    );
    let bare = [open_run(Link::Bare, true, false).0, open_run(Link::Bare, false, true).0];
    assert_eq!(bare, [Some(Abort::Party(1)), Some(Abort::Party(2))], "the control");
}

/// The same in clear Rime, where the lost request lists another handle of party 1.
fn clear_run(how: Link, foreign: bool, stored: bool) -> (Option<Abort>, Parties) {
    let (x, own, other) = clear();
    let c = if foreign { &other } else { &own };
    let (g, offer) = (c.group(), |i: usize, fresh| x[i].offer(&[0; 33], &[fresh; 48]).unwrap());
    let ((o1, h1), (o2, h2)) = (offer(0, 1), offer(1, 2));
    let begin = |h1: &[u8]| {
        let mut s = ClearCoordinator::new(c, &[1, 2, 3]).unwrap();
        let q = s.offer(c, 0, &NAMES).unwrap();
        let hs = [frame(g, 1, 1, &q[0], &h1[64..]), frame(g, 2, 1, &q[1], &h2[64..])];
        let q = s.begin(c, &hs, &SALTS, 0).unwrap();
        (s, q)
    };
    let ((mut s, q), lost) = (begin(&h1), begin(&if stored { offer(0, 9).1 } else { h1.clone() }).1);
    let (a, b) = (x[0].commit(o1, &q[0], &[3; 48]).unwrap(), x[1].commit(o2, &lost[1], &[4; 48]).unwrap());
    let run = || {
        s.committed(c, &carried(g, how, &q, [a.2, b.2]))?;
        let q = s.reveal(c, b"", b"m", &[5; 32])?;
        let reveal = |p: &ClearSigner, c, q| p.reveal(p.read_reveal(c, q)?, own.group().gid(), 3, b"", b"m");
        let v = [reveal(&x[0], a.0, &q[0])?.1, reveal(&x[1], b.0, &q[1])?.1];
        let v = [0, 1].map(|m| frame(g, m as u8 + 1, 3, &q[m], &v[m][64..]));
        s.revealed(c, &v).map(drop)
    };
    (run().err(), s.suspects())
}

#[test]
fn clear_handles_of_another_run_and_stored_replies_convict_nobody() {
    assert_eq!(
        [Link::Sent, Link::Timed].map(|how| clear_run(how, false, false)),
        [(None, 0); 2],
        "the twins"
    );
    assert_eq!([clear_run(Link::Sent, true, false), clear_run(Link::Sent, false, true)], [(REFUSED, 0); 2]);
    let nobody = Some(Abort::Nobody);
    assert_eq!(
        [clear_run(Link::Timed, true, false), clear_run(Link::Timed, false, true)],
        [(nobody, 3), (nobody, 2)]
    );
    let bare = [clear_run(Link::Bare, true, false).0, clear_run(Link::Bare, false, true).0];
    assert_eq!(bare, [Some(Abort::Party(1)), Some(Abort::Party(2))], "the control");
}

#[test]
fn a_list_holds_each_party_once() {
    let ((_, g, _), (_, c, _)) = (open(), clear());
    for list in [&[3, 1, 2][..], &[1, 2], &[1, 2, 2], &[1, 2, 4], &[0, 1, 2], &[1, 2, 3, 3], &[1, 2, 17]] {
        let fine = list == [3, 1, 2];
        assert_eq!(OpenCoordinator::new(&g, list).map(|s| s.signers()).ok(), fine.then_some(5));
        assert_eq!(ClearCoordinator::new(&c, list).map(|s| s.signers()).ok(), fine.then_some(5));
    }
}

/// What happens to the reply of the first signer at one step: nothing, silence or a false value. Or it abstains at
/// each attempt in the bytes of outcomes from one place to another, or at the first attempt alone in mode 1 of the clear
/// form, or the channel of party 1 closes at Commit.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Turn {
    Passes,
    Silent(u8),
    False(u8),
    Abstains(usize, usize),
    Marks,
    Closes,
}
fn turned(turn: Turn, step: u8, mut v: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    if turn == Turn::Silent(step) {
        v[0].clear();
    } else if turn == Turn::False(step) {
        v[0].truncate(65);
    } else if let (Turn::Abstains(from, to), 4) = (turn, step) {
        v[0].truncate(64 + to);
        v[0][64 + from..].iter_mut().for_each(|b| *b = 3 * ((*b | *b >> 1) & 0x55));
    } else if (turn, step) == (Turn::Marks, 4) && v[0][65] & 3 == 1 {
        v[0][65] |= 2;
    }
    v
}
/// The places of the two signers.
fn places(s: Parties) -> Vec<usize> {
    (0..3).filter(|i| s >> i & 1 == 1).collect()
}

/// One batch number n of the open form. It gives the signers that were asked for a handle, and tests at each step that
/// no second batch opens.
fn open_batch(
    (x, g): (&[OpenSigner], &Group),
    s: &mut OpenCoordinator,
    offers: &mut [Option<OpenOffer>],
    n: u8,
    turn: Turn,
) -> (Parties, Result<bool, Abort>) {
    let (set, ids, mut asked, mut v) = (s.signers(), places(s.signers()), 0, vec![]);
    assert_eq!(s.begin(g, &[vec![], vec![]], &SALTS).err(), REFUSED, "offer comes first");
    for (&i, q) in ids.iter().zip(s.offer(g, &[[n; 32], [n; 32]]).unwrap()) {
        let made = (!q.is_empty()).then(|| x[i].offer(&q, &[n; 48]).unwrap());
        asked |= u16::from(made.is_some()) << i;
        v.push(made.map_or(vec![], |(o, reply)| (offers[i].replace(o), reply).1));
    }
    let run = || {
        let closed = |s: &mut OpenCoordinator| {
            assert!(s.is_open() && s.signers() == set);
            assert_eq!([s.offer(g, &NAMES).err(), s.begin(g, &[vec![], vec![]], &SALTS).err()], [REFUSED; 2]);
        };
        let q = s.begin(g, &turned(turn, 1, v), &[[n; 32], [!n; 32]])?;
        closed(s);
        let made =
            ids.iter().zip(&q).map(|(&i, q)| x[i].commit(offers[i].take().unwrap(), q, &[!n; 48]).unwrap());
        let (both, v): (Vec<_>, Vec<_>) = made.map(|r| ((r.0, r.1), r.2)).unzip();
        let (states, next): (Vec<_>, Vec<_>) = both.into_iter().unzip();
        ids.iter().zip(next).for_each(|(&i, o)| offers[i] = Some(o));
        for parties in [2, 1, 1, 0] {
            s.forget(if turn == Turn::Closes { parties } else { 0 });
        }
        s.committed(g, &turned(turn, 2, v))?;
        closed(s);
        let q = s.reveal(g, b"", b"m", &[n; 32])?;
        closed(s);
        let read = ids.iter().zip(states).zip(&q).map(|((&i, c), q)| (i, x[i].read_reveal(c, q).unwrap()));
        let (states, v): (Vec<_>, Vec<_>) =
            read.map(|(i, r)| x[i].reveal(r, g.gid(), set, b"", b"m").unwrap()).unzip();
        let q = s.revealed(g, &turned(turn, 3, v))?;
        closed(s);
        let v = ids.iter().zip(states).zip(&q).map(|((&i, r), q)| x[i].sign(r, q).unwrap()).collect();
        Ok(s.signed(g, &turned(turn, 4, v))?.is_some())
    };
    (asked, run())
}

/// Batches on one coordinator from the list 1, 2, 3: what happens, the signers asked for a handle, the end, and the
/// list and the suspects after it.
type Story = [(Turn, Parties, Result<bool, Abort>, [Party; 3], Parties); 10];
const STORY: Story = [
    (Turn::Passes, 3, Ok(true), [1, 2, 3], 0),
    // The next handles serve the next batch. Silence at Reveal sends party 1 to the end.
    (Turn::Silent(3), 0, Err(Abort::Nobody), [2, 3, 1], 1),
    // After silence at Commit all signers make a new Offer. Fewer than T are left, and party 1 returns.
    (Turn::Silent(2), 4, Err(Abort::Nobody), [3, 1, 2], 2),
    (Turn::Silent(1), 5, Err(Abort::Nobody), [3, 2, 1], 1),
    // Party 3 keeps the handle that no request has named.
    (Turn::False(1), 2, Err(Abort::Party(2)), [3, 1, 2], 0),
    (Turn::False(4), 1, Err(Abort::Party(1)), [3, 2, 1], 0),
    (Turn::False(3), 2, Err(Abort::Party(2)), [3, 1, 2], 0),
    (Turn::False(2), 1, Err(Abort::Party(1)), [3, 2, 1], 0),
    (Turn::Silent(4), 6, Err(Abort::Nobody), [3, 1, 2], 2),
    (Turn::Passes, 1, Ok(true), [3, 1, 2], 0),
];

#[test]
fn one_open_batch_runs_at_a_time_and_named_parties_go_to_the_end() {
    let (x, g, _) = open();
    let (mut s, mut offers) = (OpenCoordinator::new(&g, &[1, 2, 3]).unwrap(), [None, None, None]);
    for (n, (turn, asked, end, order, suspects)) in STORY.into_iter().enumerate() {
        assert_eq!(open_batch((&x, &g), &mut s, &mut offers, n as u8, turn), (asked, end), "batch {n}");
        assert_eq!((s.order(), s.suspects(), s.is_open()), (&order[..], suspects, false), "batch {n}");
    }
    assert!(s.attempts().0 > 0 && s.attempts().1 > 0);
    // A closed channel takes its handle along.
    s.forget(4);
    assert_eq!(open_batch((&x, &g), &mut s, &mut offers, 20, Turn::Closes), (4, Ok(true)));
    assert_eq!(open_batch((&x, &g), &mut s, &mut offers, 21, Turn::Passes), (1, Ok(true)));
    assert_eq!(open_batch((&x, &g), &mut s, &mut offers, 22, Turn::Abstains(0, 3)), (0, Ok(false)));
    assert_eq!((s.order(), s.suspects(), s.is_open()), (&[3, 2, 1][..], 1, false));
    // Between offer and begin its signer is silent, also if its handle waited.
    assert_eq!(s.offer(&g, &NAMES).unwrap().iter().map(Vec::len).collect::<Vec<_>>(), [32, 0]);
    s.forget(4);
    let reply = x[1].offer(&NAMES[0], &[1; 48]).unwrap().1;
    assert_eq!(s.begin(&g, &[reply, vec![]], &SALTS).err(), Some(Abort::Nobody));
    assert_eq!((s.order(), s.suspects()), (&[2, 1, 3][..], 4));
}

/// A channel that closes between offer and begin ends no round of offers without a name.
#[test]
fn a_round_of_offers_ends_in_a_batch_or_a_name() {
    let ((x, g, _), (y, c, _)) = (open(), clear());
    for (closed, end, order) in
        [(0, None, [1, 2, 3]), (4, None, [1, 2, 3]), (2, Some(Abort::Nobody), [1, 3, 2])]
    {
        let kept = |v: Vec<u8>, i: usize| if closed >> i & 1 == 1 { vec![] } else { v };
        let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
        let q = s.offer(&g, &NAMES).unwrap();
        let v = [0, 1].map(|i| x[i].offer(&q[i], &[1; 48]).unwrap().1);
        s.forget(closed);
        assert_eq!(s.offer(&g, &SALTS).err(), REFUSED);
        assert_eq!([s.answers(&g, 1, &v[0]), s.answers(&g, 2, &v[1])], [true, end.is_none()]);
        assert!(end.is_none() || s.begin(&g, &v, &SALTS).err() == REFUSED, "the reply of a dropped signer");
        let [a, b] = v;
        assert_eq!(s.begin(&g, &[a, kept(b, 1)], &SALTS).err(), end);
        assert_eq!((s.order(), s.suspects(), s.is_open()), (&order[..], closed & 3, end.is_none()));
        assert_eq!(s.offer(&g, &NAMES).map(|q| q[0].len()).ok(), end.map(|_| 0), "party 1 keeps its handle");

        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 1, &NAMES).unwrap();
        let v = [0, 1].map(|i| y[i].offer(&q[i], &[1; 48]).unwrap().1);
        s.forget(closed);
        assert_eq!(s.offer(&c, 0, &SALTS).err(), REFUSED);
        assert_eq!([s.answers(&c, 1, &v[0]), s.answers(&c, 2, &v[1])], [true, end.is_none()]);
        assert!(end.is_none() || s.begin(&c, &v, &SALTS, 1).err() == REFUSED);
        let [a, b] = v;
        assert_eq!(s.begin(&c, &[a, kept(b, 1)], &SALTS, 1).err(), end);
        assert_eq!((s.order(), s.suspects(), s.is_open()), (&order[..], closed & 3, end.is_none()));
        assert_eq!(s.offer(&c, 1, &NAMES).map(|q| q[0].len()).ok(), end.map(|_| 0));
    }
}

/// Party 1 gives no handle. That of party 2 waits for party 2, under the mode of its offer.
#[test]
fn a_handle_that_came_waits_for_its_party_and_mode() {
    let ((x, g, _), (y, c, _)) = (open(), clear());
    let lengths = |q: Vec<Vec<u8>>| q.iter().map(Vec::len).collect::<Vec<_>>();
    let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
    let q = s.offer(&g, &NAMES).unwrap();
    let v = [vec![], x[1].offer(&q[1], &[1; 48]).unwrap().1];
    assert_eq!(s.begin(&g, &v, &SALTS).err(), Some(Abort::Nobody));
    assert_eq!((s.signers(), lengths(s.offer(&g, &SALTS).unwrap())), (6, vec![0, 32]));
    for (mode, asked) in [(0, [0, 33]), (1, [33, 33])] {
        let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
        let q = s.offer(&c, 0, &NAMES).unwrap();
        let v = [vec![], y[1].offer(&q[1], &[1; 48]).unwrap().1];
        assert_eq!(s.begin(&c, &v, &SALTS, 1).err(), Some(Abort::Nobody));
        assert_eq!(lengths(s.offer(&c, mode, &SALTS).unwrap()), asked);
    }
}

/// A call under another key, out of turn or on a stale reply leaves the batch as it is, and the twin then passes.
#[test]
fn a_refused_call_changes_nothing() {
    let ((x, g, other), (y, c, far)) = (open(), clear());
    let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
    let q = s.offer(&g, &NAMES).unwrap();
    let (o, v): (Vec<_>, Vec<_>) = (0..2).map(|i| x[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
    assert_eq!(s.begin(&other, &v, &SALTS).err(), REFUSED);
    let q = s.begin(&g, &v, &SALTS).unwrap();
    let made = o.into_iter().enumerate().map(|(i, o)| x[i].commit(o, &q[i], &[2; 48]).unwrap());
    let (mut states, v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
    assert_eq!(
        [s.revealed(&g, &v).err(), s.signed(&g, &v).err(), s.committed(&g, &v[..1]).err()],
        [REFUSED; 3]
    );
    s.committed(&g, &v).unwrap();
    let q = s.reveal(&g, b"", b"m", &[5; 32]).unwrap();
    assert_eq!(s.request_pair(&g, 1, &v[0]).err(), REFUSED);
    let asked = x[0].read_reveal(states.remove(0), &q[0]).unwrap();
    let early = x[0].reveal(asked, g.gid(), 3, b"", b"m").unwrap().1;
    assert_eq!(s.request_pair(&other, 1, &early).err(), REFUSED);
    assert!(s.request_pair(&g, 1, &early).is_ok() && s.order() == [1, 2, 3]);

    let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
    let q = s.offer(&c, 0, &NAMES).unwrap();
    let (o, v): (Vec<_>, Vec<_>) = (0..2).map(|i| y[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
    assert_eq!(s.begin(&far, &v, &SALTS, 0).err(), REFUSED);
    let q = s.begin(&c, &v, &SALTS, 0).unwrap();
    let made = o.into_iter().enumerate().map(|(i, o)| y[i].commit(o, &q[i], &[2; 48]).unwrap());
    let (mut states, v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
    assert_eq!([s.revealed(&c, &v).err(), s.signed(&c, &v).err()], [REFUSED; 2]);
    assert_eq!([s.responded(&c, &v).err(), s.committed(&c, &v[..1]).err()], [REFUSED; 2]);
    s.committed(&c, &v).unwrap();
    let q = s.reveal(&c, b"", b"m", &[5; 32]).unwrap();
    assert_eq!(s.request_pair(&c, 1, &v[0]).err(), REFUSED);
    let asked = y[0].read_reveal(states.remove(0), &q[0]).unwrap();
    let early = y[0].reveal(asked, c.group().gid(), 3, b"", b"m").unwrap().1;
    assert_eq!(s.request_pair(&far, 1, &early).err(), REFUSED);
    assert!(s.request_pair(&c, 1, &early).is_ok() && s.order() == [1, 2, 3]);
}

/// Two signers: a short reply of the remote signer convicts it, a false value of the local signer convicts this one, and
/// its silence makes it the suspect. Each ends the batch, wherever the local signer stands.
#[test]
fn the_order_for_two_signers_names_the_right_party() {
    let ((x, g, _), (y, c, _)) = (open(), clear());
    for (own, far, turn) in [(0, 1), (1, 0)].into_iter().flat_map(|p| [0, 1, 2].map(|k| (p.0, p.1, k))) {
        let named = [far, own, own][turn] as Party + 1;
        let end = if turn < 2 { (Abort::Party(named), 0) } else { (Abort::Nobody, named) };
        let left = (&[3 - named, 3, named][..], end.1, false);
        let early = |v: Vec<u8>| v[..[v.len(), 65, 0][turn]].to_vec();
        let short = |g: &Group, q: &[u8]| {
            let mut v = vec![vec![], vec![]];
            v[far] = frame(g, far as u8 + 1, 6, q, &[0]);
            v
        };
        let mut s = OpenCoordinator::new(&g, &[1, 2, 3]).unwrap();
        let q = s.offer(&g, &NAMES).unwrap();
        let (o, v): (Vec<_>, Vec<_>) = (0..2).map(|i| x[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
        let q = s.begin(&g, &v, &SALTS).unwrap();
        let made = o.into_iter().enumerate().map(|(i, o)| x[i].commit(o, &q[i], &[2; 48]).unwrap());
        let (mut states, v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
        s.committed(&g, &v).unwrap();
        let q = s.reveal(&g, b"", b"m", &[5; 32]).unwrap();
        let asked = x[own].read_reveal(states.remove(own), &q[own]).unwrap();
        let value = early(x[own].reveal(asked, g.gid(), 3, b"", b"m").unwrap().1);
        let last = s.request_pair(&g, own as Party + 1, &value).and_then(|q| s.revealed(&g, &short(&g, &q)));
        assert_eq!(last.err(), Some(end.0));
        assert_eq!((s.order(), s.suspects(), s.is_open()), left);

        let (mut s, gid) = (ClearCoordinator::new(&c, &[1, 2, 3]).unwrap(), c.group().gid());
        let q = s.offer(&c, 0, &NAMES).unwrap();
        let (o, v): (Vec<_>, Vec<_>) = (0..2).map(|i| y[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
        let q = s.begin(&c, &v, &SALTS, 0).unwrap();
        let made = o.into_iter().enumerate().map(|(i, o)| y[i].commit(o, &q[i], &[2; 48]).unwrap());
        let (mut states, v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
        s.committed(&c, &v).unwrap();
        let q = s.reveal(&c, b"", b"m", &[5; 32]).unwrap();
        let asked = y[own].read_reveal(states.remove(own), &q[own]).unwrap();
        let value = early(y[own].reveal(asked, gid, 3, b"", b"m").unwrap().1);
        let request = s.request_pair(&c, own as Party + 1, &value);
        assert_eq!(request.and_then(|q| s.revealed(&c, &short(c.group(), &q))).err(), Some(end.0));
        assert_eq!((s.order(), s.suspects(), s.is_open()), left);
    }
}

/// The same in the clear form.
fn clear_batch(
    (x, c): (&[ClearSigner], &ClearGroup),
    s: &mut ClearCoordinator,
    offers: &mut [Option<ClearOffer>],
    (n, mode, next): (u8, u8, u8),
    turn: Turn,
) -> (Parties, Result<bool, Abort>) {
    let (set, ids, mut asked, mut v) = (s.signers(), places(s.signers()), 0, vec![]);
    assert_eq!(s.begin(c, &[vec![], vec![]], &SALTS, 0).err(), REFUSED, "offer comes first");
    for (&i, q) in ids.iter().zip(s.offer(c, mode, &[[n; 32], [n; 32]]).unwrap()) {
        let made = (!q.is_empty()).then(|| x[i].offer(&q, &[n; 48]).unwrap());
        asked |= u16::from(made.is_some()) << i;
        v.push(made.map_or(vec![], |(o, reply)| (offers[i].replace(o), reply).1));
    }
    let run = || {
        let closed = |s: &mut ClearCoordinator| {
            assert!(s.is_open() && s.signers() == set);
            let second = [s.offer(c, 0, &NAMES).err(), s.begin(c, &[vec![], vec![]], &SALTS, 0).err()];
            assert_eq!(second, [REFUSED; 2]);
        };
        let q = s.begin(c, &turned(turn, 1, v), &[[n; 32], [!n; 32]], next)?;
        closed(s);
        let made =
            ids.iter().zip(&q).map(|(&i, q)| x[i].commit(offers[i].take().unwrap(), q, &[!n; 48]).unwrap());
        let (both, v): (Vec<_>, Vec<_>) = made.map(|r| ((r.0, r.1), r.2)).unzip();
        let (states, later): (Vec<_>, Vec<_>) = both.into_iter().unzip();
        ids.iter().zip(later).for_each(|(&i, o)| offers[i] = Some(o));
        s.forget(u16::from(turn == Turn::Closes));
        s.committed(c, &turned(turn, 2, v))?;
        closed(s);
        let q = s.reveal(c, b"", b"m", &[n; 32])?;
        let read = ids.iter().zip(states).zip(&q).map(|((&i, o), q)| (i, x[i].read_reveal(o, q).unwrap()));
        let (states, v): (Vec<_>, Vec<_>) =
            read.map(|(i, r)| x[i].reveal(r, c.group().gid(), set, b"", b"m").unwrap()).unzip();
        let Judged::Passed(q) = s.revealed(c, &turned(turn, 3, v))? else { panic!("a dispute") };
        closed(s);
        let signed = ids.iter().zip(states).zip(&q).map(|((&i, r), q)| x[i].sign(r, q));
        let (mut records, v): (Vec<_>, Vec<_>) = signed.map(|r| (r.0, r.1.unwrap())).unzip();
        let Judged::Passed(mut sig) = s.signed(c, &turned(turn, 4, v))? else { panic!("a dispute") };
        while let Some(q) = s.want() {
            closed(s);
            let answers = ids.iter().zip(records).zip(&q).map(|((&i, r), q)| x[i].respond(r, q));
            let v: Vec<_>;
            (records, v) = answers.map(|r| (r.0, r.1.unwrap())).unzip();
            sig = s.responded(c, &turned(turn, 5, v))?;
        }
        Ok(sig.is_some())
    };
    (asked, run())
}

#[test]
fn so_it_is_in_the_clear_form_with_handles_of_both_modes() {
    let (x, c, _) = clear();
    let (mut s, mut offers) = (ClearCoordinator::new(&c, &[1, 2, 3]).unwrap(), [None, None, None]);
    for (n, (turn, asked, end, order, suspects)) in STORY.into_iter().enumerate() {
        let made = clear_batch((&x, &c), &mut s, &mut offers, (n as u8, 0, 0), turn);
        assert_eq!(made, (asked, end), "batch {n}");
        assert_eq!((s.order(), s.suspects(), s.is_open()), (&order[..], suspects, false), "batch {n}");
    }
    assert!(s.attempts().0 > 0 && s.attempts().1 > 0);
    // The next handles wait under the mode that Commit named, and a batch of mode 1 ends with or without a signature.
    assert_eq!(clear_batch((&x, &c), &mut s, &mut offers, (20, 0, 1), Turn::Passes).0, 0);
    let mut ends = [0; 2];
    for n in 21..41 {
        let (asked, end) = clear_batch((&x, &c), &mut s, &mut offers, (n, 1, 1), Turn::Passes);
        assert!(!s.is_open() && (n > 21 || asked == 0));
        ends[usize::from(end.unwrap())] += 1;
    }
    assert!(ends[0] > 0 && ends[1] > 0, "{ends:?}");
    let silent = (41..81).map(|n| clear_batch((&x, &c), &mut s, &mut offers, (n, 1, 1), Turn::Silent(5)).1);
    assert!(
        silent.map_while(Result::ok).count() < 40 && s.suspects() == 1 << (s.order()[2] - 1) && !s.is_open()
    );
    let first = places(s.signers())[0];
    assert_eq!(clear_batch((&x, &c), &mut s, &mut offers, (89, 0, 1), Turn::Abstains(1, 5)).1, Ok(false));
    assert_eq!((usize::from(s.order()[2]), s.suspects()), (first + 1, 1 << first));
    s.forget(7);
    assert_eq!(clear_batch((&x, &c), &mut s, &mut offers, (90, 1, 1), Turn::Passes).0, s.signers());
    // A signature names nobody, also beside an abstention.
    for n in 91..111 {
        let signed = clear_batch((&x, &c), &mut s, &mut offers, (n, 1, 1), Turn::Marks).1.unwrap();
        assert!(!signed || s.suspects() == 0);
    }
    // A channel that closes at Commit takes the next handle along, and the coordinator still hears replies in this batch.
    let (mut s, mut offers) = (ClearCoordinator::new(&c, &[1, 2, 3]).unwrap(), [None, None, None]);
    assert_eq!(clear_batch((&x, &c), &mut s, &mut offers, (120, 0, 0), Turn::Closes), (3, Ok(true)));
    assert_eq!(clear_batch((&x, &c), &mut s, &mut offers, (121, 0, 0), Turn::Passes).0, 1);
}

/// An outsider convicts party 2 on its false claim and the key of the pair, and on nothing less.
fn outsider(c: &ClearGroup, cell: &[u8], honest: &[u8], lie: &[u8], key: &Key) {
    let flip = |b: &[u8], at: usize| {
        let mut b = b.to_vec();
        b[at] ^= 1;
        b
    };
    let other: Key = flip(key, 0).try_into().unwrap();
    assert!(c.convicts(2, 1, cell, lie, key));
    assert!(!c.convicts(1, 2, cell, honest, key) && !c.convicts(1, 2, cell, honest, &other));
    assert!(!c.convicts(2, 1, cell, lie, &other));
    for (i, l) in [(1, 2), (2, 3), (3, 1), (2, 2), (0, 1), (2, 0), (4, 1), (2, 4)] {
        assert!(!c.convicts(i, l, cell, lie, key));
    }
    for at in [0, 1, 68] {
        assert!(!c.convicts(2, 1, &flip(cell, at), lie, key));
    }
    for at in [0, 64] {
        assert!(!c.convicts(2, 1, cell, &flip(lie, at), key));
    }
    assert!(!c.convicts(2, 1, &cell[..68], lie, key) && !c.convicts(2, 1, &[cell, &[0]].concat(), lie, key));
    assert!(!c.convicts(2, 1, cell, &lie[..63], key) && !c.convicts(2, 1, cell, &[lie, &[0]].concat(), key));
    // A signed claim counts on a cell of a pair seed or a tag alone, and for a pair of two parties.
    let identity: Key = hashed("rime/keygen/identity", &[&[2; 32]]);
    let signed = |l: u8, cell: &[u8], claim: &Digest| {
        let said: Digest = hashed("rime/keygen/attest", &[c.group().gid(), &[2, 0], &[l, 0], cell, claim]);
        [&claim[..], &parts::sign(&identity, b"rime/keygen/attest", &said, &[0; 32]).unwrap()].concat()
    };
    for (purpose, len) in [(11, 48), (4, 32), (5, 0)] {
        let (cell, mut value) = ([&[purpose][..], &cell[1..]].concat(), [[0; 136]]);
        assert_eq!(c.convicts(2, 1, &cell, &signed(1, &cell, &[7; 64]), key), len > 0);
        parts::f(key, purpose, 1, cell[5..].try_into().unwrap(), &mut value);
        let parts: [&[u8]; 4] = [c.group().gid(), &[0, 1, 32, 0], &cell, &value[0][..len]];
        assert!(!c.convicts(2, 1, &cell, &signed(1, &cell, &hashed("rime/clear-65/attest", &parts)), key));
    }
    for l in [0, 2, 4] {
        assert!(!c.convicts(2, l, cell, &signed(l as u8, cell, &[7; 64]), key));
    }
}

/// Party 2 complains about the tag of party 1 and signs a false claim on it. A refused reply to Accuse leaves the
/// dispute open, and the true one then ends it.
#[test]
fn an_accusal_outlasts_a_refused_reply() {
    let (x, c, _) = clear();
    let (g, gid) = (c.group(), c.group().gid());
    let mut s = ClearCoordinator::new(&c, &[1, 2, 3]).unwrap();
    let q = s.offer(&c, 0, &NAMES).unwrap();
    let (o, v): (Vec<_>, Vec<_>) = (0..2).map(|i| x[i].offer(&q[i], &[1; 48]).unwrap()).unzip();
    let handles = [&v[0][64..], &v[1][64..]].concat();
    let q = s.begin(&c, &v, &SALTS, 0).unwrap();
    let made = o.into_iter().enumerate().map(|(i, o)| x[i].commit(o, &q[i], &[2; 48]).unwrap());
    let (states, v): (Vec<_>, Vec<_>) = made.map(|r| (r.0, r.2)).unzip();
    s.committed(&c, &v).unwrap();
    let q = s.reveal(&c, b"", b"m", &[5; 32]).unwrap();
    // The name of the session, from the audited attempts and the parts of the request.
    let (aud, cms, sum) = (&q[0][64..96], &q[0][96..224], &q[0][224..q[0].len() - 2]);
    let (mut live, mut audited): (Vec<u16>, _) = ((0..sum.len() as u16 / 1920 + 4).collect(), vec![]);
    for word in aud[..16].as_chunks().0 {
        audited.push(live.remove(u32::from_le_bytes(*word) as usize % live.len()));
    }
    audited.sort();
    let packed: Vec<u8> = audited.iter().flat_map(|a| a.to_le_bytes()).collect();
    let mu = parts::message_hash(&parts::key_hash(g.public_key()), b"", b"m").unwrap();
    let ssid: Digest =
        hashed("rime/clear-65/session", &[gid, &mu, &[3, 0], &handles, &[0], &packed, aud, cms, sum]);
    let read = states.into_iter().enumerate().map(|(i, o)| (i, x[i].read_reveal(o, &q[i]).unwrap()));
    let (mut states, v): (Vec<_>, Vec<_>) =
        read.map(|(i, r)| x[i].reveal(r, gid, 3, b"", b"m").unwrap()).unzip();
    let Ok(Judged::Passed(q)) = s.revealed(&c, &v) else { panic!("Reveal passes") };
    let (record, value) = x[0].sign(states.remove(0), &q[0]);
    let v = [value.unwrap(), frame(g, 2, 4, &q[1], &[1, 1, 0])];
    let Ok(Judged::Disputed(q)) = s.signed(&c, &v) else { panic!("a complaint") };
    let (kept, honest) = x[0].attest(record, &q[0], &[1; 32]).unwrap();
    let (cell, claim) = ([&[4, 1, 0, 0, 0], &ssid[..]].concat(), [7; 64]);
    let said: Digest = hashed("rime/keygen/attest", &[gid, &[2, 0], &[1, 0], &cell, &claim]);
    let identity: Key = hashed("rime/keygen/identity", &[&[2; 32]]);
    let signature = parts::sign(&identity, b"rime/keygen/attest", &said, &[0; 32]).unwrap();
    let lie = frame(g, 2, 7, &q[1], &[&claim[..], &signature].concat());
    assert_eq!(s.disputed_cell(), Some(([1, 2], cell.clone())));
    let Ok(Attested::Accuse(q)) = s.attested(&c, &[honest.clone(), lie.clone()]) else {
        panic!("the claims differ")
    };
    let key = x[0].accuse(kept, &q[0]).unwrap();
    assert_eq!(s.disputed_cell(), Some(([1, 2], cell.clone())));
    outsider(&c, &cell, &honest[64..], &lie[64..], key[64..].try_into().unwrap());
    s.forget(1);
    assert_eq!(s.accused(&c, &[honest, vec![]]).err(), REFUSED);
    let v = s.accused(&c, &[key, vec![]]).unwrap();
    assert_eq!((v.convicted, v.suspects, s.order(), s.is_open()), (2, 0, &[1, 3, 2][..], false));
    assert_eq!(s.disputed_cell(), None);
}

#[test]
fn a_request_is_hedged_for_the_own_offer_alone() {
    let (d, seeds, a, b) = two(Suite::Masked65);
    let x = |i: usize, data| Signer::recover(&seeds[i], &d, data).unwrap();
    let (offer, hd) = x(0, &a).offer(&[1; 48]);
    let request = [&hd[..], &[7; 32]].concat();
    // The new salt hashes the hidden seed, so that nobody else can seek two salts with one hash.
    let salt: Key = hashed("rime/keygen/hedge", &[&seeds[0], &[7; 32], &[2; 32]]);
    assert_eq!(x(0, &a).hedged(&offer, &request, &[2; 32]), Ok([&hd[..], &salt].concat()));
    assert_eq!(x(1, &a).hedged(&offer, &request, &[2; 32]), Err(Abort::Refused));
    assert_eq!(x(0, &b).hedged(&offer, &request, &[2; 32]), Err(Abort::Refused));
    assert_eq!(x(0, &a).hedged(&x(0, &a).offer(&[2; 48]).0, &request, &[2; 32]), Err(Abort::Refused));
}

#[test]
fn a_run_starts_at_its_place_and_a_repair_under_its_key() {
    let (d, seeds, a, b) = two(Suite::Seeded65);
    for place in 0..5 {
        let started = KeyGen::start_at(place, &seeds[1], &d, &[1; 32]);
        assert_eq!(started.err(), (place != 2).then_some(Abort::Refused));
    }
    let confirmed = |data| {
        let ack = |s| Signer::recover(s, &d, data).unwrap().acknowledge(&[1; 32]).unwrap();
        confirm(&d, data, &seeds.iter().map(ack).collect::<Vec<_>>()).unwrap()
    };
    let g = group(&d, &a).unwrap();
    let ek = repair_key(&[9; 32], &d, &confirmed(&a), 2).unwrap().1;
    assert_eq!(repair_key_for(g.gid(), &[9; 32], &d, &confirmed(&a), 2), Ok(ek));
    assert_eq!(repair_key_for(g.gid(), &[9; 32], &d, &confirmed(&b), 2), Err(Abort::Refused));
    assert_eq!(
        (g.row().threshold(), g.row().parties(), g.row().options()),
        (2, 3, (Suite::Seeded65, false, false))
    );
}

#[test]
fn a_description_shows_its_row_before_key_generation() {
    let keys: Vec<_> = (1..=4).map(|i| identity_key(&[i; 32]).unwrap()).collect();
    let options = Options { bound: true, wanted: true, attempts: 12 };
    let d = describe_with(Suite::Masked87, options, 3, b"group", &keys);
    let row = description_row(&d).unwrap();
    assert_eq!(
        (row.threshold(), row.parties(), row.options(), row.attempts()),
        (3, 4, (Suite::Masked87, true, true), 12)
    );
    assert_eq!(description_row(&d[..d.len() - 1]).err(), Some(Abort::Malformed));
}
