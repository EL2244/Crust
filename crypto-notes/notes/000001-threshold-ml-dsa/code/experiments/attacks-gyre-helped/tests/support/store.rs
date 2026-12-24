//! Key generation and batches with a record of all messages, and attempts whose replies a play may change.
#![allow(dead_code)]
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::world::{Keys, request};
use gyre_helped::engine::{Relay, relay};
use gyre_helped::ext::kem_key;
use gyre_helped::field::add;
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, collect};
use gyre_helped::hash::{Digest, digest, short};
use gyre_helped::key::{HelperKey, Public};
use gyre_helped::keygen::{self, Committee, Party, Step};
use gyre_helped::links::{Linking, Links};
use gyre_helped::pack::Geometry;
use gyre_helped::prepare::Preparer;
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{Signer, challenge, digits_of, formatted};
use gyre_helped::wire::{Abort, Reader, Writer};
use mldsa::Poly;

/// The task of each key generation.
pub const TASK: [u8; 32] = [5; 32];

/// The lasting and the fresh seed of party p.
pub fn seeds(p: usize) -> ([u8; 64], [u8; 32]) {
    (harness::seed::fixed("store/lasting", p as u64), harness::seed::fixed("store/fresh", p as u64))
}

fn authentic(c: &Committee) -> Vec<Vec<u8>> {
    (0..c.parties()).map(|p| kem_key(&seeds(p).0)).collect()
}

/// The messages that one party took, each with the step at which it stood.
pub type Taken = Vec<(Step, Vec<u8>)>;

/// The first bytes of some replies in key generation.
pub const DEAL: u8 = 18;
pub const OPEN: u8 = 19;
pub const SEAL: u8 = 20;
pub const FINAL: u8 = 21;

/// A key generation that has ended, with the first refusal and the step at which it fell.
pub struct Run {
    pub parties: Vec<Party>,
    pub taken: Vec<Taken>,
    pub refused: Option<(Step, Abort)>,
}

/// Party p as it starts on a fresh seed.
pub fn party(c: &Committee, p: usize, fresh: &[u8; 32]) -> Party {
    Party::new(c, p, &TASK, authentic(c), &seeds(p).0, fresh).unwrap()
}

/// Runs key generation. deliver(p, step, message) gives the messages that reach party p, of which the first draws
/// its reply, and reply(p, taken, bytes) gives what leaves it (bytes is empty after a refusal). The run ends where the
/// coordinator cannot go on.
pub fn generate(
    c: &Committee,
    mut deliver: impl FnMut(usize, Step, Vec<u8>) -> Vec<Vec<u8>>,
    mut reply: impl FnMut(usize, &Taken, Vec<u8>) -> Vec<u8>,
) -> Run {
    let parties = (0..c.parties()).map(|p| party(c, p, &seeds(p).1)).collect();
    let mut run = Run { parties, taken: vec![Vec::new(); c.parties()], refused: None };
    let mut due = Ok(keygen::first_message(c, &TASK));
    while let Ok(messages) = due {
        let mut replies = vec![Vec::new(); c.parties()];
        for (p, message) in messages.into_iter().enumerate().filter_map(|(p, m)| Some((p, m?))) {
            let step = run.parties[p].step();
            for (i, message) in deliver(p, step, message).into_iter().enumerate() {
                let out = run.parties[p].round(&message);
                run.taken[p].push((step, message));
                run.refused = run.refused.or(out.as_ref().err().map(|e| (step, *e)));
                if i == 0 {
                    replies[p] = reply(p, &run.taken[p], out.unwrap_or_default());
                }
            }
        }
        due = keygen::relay(c, &replies);
    }
    run
}

/// A run in which nothing is changed.
pub fn generate_honest(c: &Committee) -> Run {
    generate(c, |_, _, m| vec![m], |_, _, r| r)
}

impl Run {
    /// The keys, if all parties are done.
    pub fn keys(&mut self) -> Option<Keys> {
        self.parties.iter().all(|p| p.step() == Step::Done).then(|| Keys {
            holders: self.parties.iter_mut().filter_map(|p| p.holder_key()).collect(),
            helpers: self.parties.iter_mut().filter_map(|p| p.helper_key()).collect(),
            public: self.parties[0].take_public().unwrap(),
        })
    }
}

/// The numbers of the shape, as the hashes of key generation take them.
pub fn shape_bytes(c: &Committee) -> Vec<u8> {
    c.shape().iter().flat_map(|&x| (x as u32).to_le_bytes()).chain([u8::from(c.shared)]).collect()
}

/// The public name of the run.
pub fn run_name(c: &Committee) -> Digest {
    let listed = digest(b"gyre-helped/parties", &[&authentic(c).concat()]);
    digest(b"gyre-helped/keygen", &[&TASK, &shape_bytes(c), &listed])
}

/// The pair keys and run keys of a corrupt party, from its own seeds and the messages that it took.
pub fn links(c: &Committee, p: usize, taken: &Taken) -> Links {
    let (name, (lasting, fresh)) = (run_name(c), seeds(p));
    let private = short(b"gyre-helped/private", &[&fresh, &lasting, &name]);
    let mut linking = Linking::new(p, &name, authentic(c), &lasting, &fresh, &private).unwrap();
    linking.first().unwrap();
    linking.second(&taken[1].1).unwrap();
    linking.third(&taken[2].1).unwrap()
}

/// What the network sees of a real batch of one group and of its hand-off.
pub struct Record {
    /// The messages to each helper in the batch.
    pub to: Vec<Vec<Vec<u8>>>,
    /// The message of each sender.
    pub sent: Vec<Vec<u8>>,
    pub handed: Handed,
}

/// The message of a relay for helper a.
pub fn part(to: &Relay, a: usize) -> &[u8] {
    match to {
        Relay::All(m) => m,
        Relay::Each(m) => &m[a],
    }
}

/// A real batch of one group by helpers on the given keys, each under the public data that its host gives it, and its
/// hand-off by all helpers to the signers s, who run under their own. The coordinator runs the batch on the data of
/// the last helper.
pub fn prepare(
    (helpers, theirs): (&[HelperKey], &[&Public]),
    (signers, public): (&mut [Signer], &Public),
    s: &[u32],
    task: [u8; 32],
) -> Result<Record, String> {
    let (last, text) = (theirs[theirs.len() - 1], |e: Abort| format!("refused ({e:?})"));
    let geo = Geometry::new(last.helpers(), last.corrupt(), last.lanes()).unwrap();
    let seed = |a: usize| harness::seed::fixed("store/batch", a as u64);
    let new = |key: &HelperKey| Preparer::for_key(theirs[key.me()], key.copy(), task, &seed(key.me()), 1);
    let running: Option<Vec<Preparer>> = helpers.iter().map(new).collect();
    let mut running = running.ok_or("a key refuses the data")?;
    let (mut next, mut to) = (Relay::All(task.to_vec()), vec![Vec::new(); helpers.len()]);
    loop {
        (0..to.len()).for_each(|a| to[a].push(part(&next, a).to_vec()));
        let replies: Vec<_> = std::thread::scope(|scope| {
            let each = running.iter_mut().zip(&to).map(|(h, m)| scope.spawn(|| h.round(m.last().unwrap())));
            each.collect::<Vec<_>>().into_iter().map(|t| t.join().unwrap()).collect::<Result<_, _>>()
        })
        .map_err(text)?;
        if replies.iter().all(Vec::is_empty) {
            break;
        }
        next = relay(&geo, &replies).map_err(text)?;
    }
    let (rid, named) = (running[0].rid(), Vec::from_iter(0..helpers.len() as u32));
    let (mut senders, open): (Vec<_>, Vec<_>) =
        running.into_iter().zip(theirs).map(|(h, p)| h.sender(p).unwrap()).unzip();
    let bytes = request(signers, 0, s, public.level(), &named).encode();
    let sent = senders.iter_mut().zip(theirs).map(|(a, p)| a.hand_off(p, &bytes));
    let sent: Vec<_> = sent.collect::<Result<_, _>>().map_err(text)?;
    let handed = collect(public, &rid, &open[0], &bytes, &sent).map_err(text)?;
    for (q, &j) in s.iter().enumerate() {
        signers[j as usize].take(public, &handed.takes[q]).map_err(text)?;
    }
    Ok(Record { to, sent, handed })
}

/// An attempt after round 2, as the coordinator holds it.
pub struct Opened {
    pub session: Session,
    pub e: Vec<u32>,
    pub w1: Vec<u32>,
    pub c_hat: Poly,
    pub psi: Vec<u32>,
    pub psi2: Vec<u32>,
    /// The messages of round 2.
    pub second: Vec<Vec<u8>>,
}

/// The message with each of its values changed.
pub fn changed(message: &[u8], change: impl Fn(usize, u32) -> u32) -> Vec<u8> {
    let values = Reader::new(message).list(1 << 20).unwrap();
    let mut w = Writer::new();
    w.values(&Vec::from_iter(values.iter().enumerate().map(|(i, &v)| change(i, v))));
    w.finish()
}

/// Rounds 1 and 2 on the approved message. more(c) is added to the message of the last signer in round 2.
pub fn two_rounds(
    public: &Public,
    handed: &Handed,
    lane: usize,
    signers: &mut [Signer],
    more: impl Fn(&Poly) -> Vec<u32>,
) -> Result<Opened, Abort> {
    let (s, m) = (&handed.request.signers, formatted(b"", APPROVED).unwrap());
    let (mut session, one) = Session::open(public, handed, 0, lane, &m)?;
    let e = session.sum_one(&round(signers, s, |p| p.round1_among(public, s, &m, &one))?)?;
    let two = session.claim_one(&e)?;
    let w1 = w1_of(&handed.d_low[0][lane], &digits_of(&e));
    let c_hat = challenge(&public.mu(b"", APPROVED).unwrap(), &w1).1;
    let (mut second, more) = (round(signers, s, |p| p.round2(public, &two))?, more(&c_hat));
    let last = second.last_mut().unwrap();
    *last = changed(last, |i, v| add(v, more.get(i).copied().unwrap_or(0)));
    let (psi, psi2) = session.sum_two(public, &second)?;
    Ok(Opened { session, e, w1, c_hat, psi, psi2, second })
}

/// No change of a message.
pub fn nothing(_: &Poly) -> Vec<u32> {
    Vec::new()
}
