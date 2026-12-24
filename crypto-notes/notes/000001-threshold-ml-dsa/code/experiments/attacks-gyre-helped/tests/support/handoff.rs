//! A real batch, and the adversary's side of a hand-off: a coordinator and corrupt senders that test no rule.
#![allow(dead_code)]
use attacks_gyre_helped::dealer::round;
use attacks_gyre_helped::lock::APPROVED;
use attacks_gyre_helped::run::{self, Rounds};
use attacks_gyre_helped::world::Keys;
use gyre_helped::circuit::{Attempts, Ready};
use gyre_helped::engine::{Helper, Step};
use gyre_helped::field::{add, mul, sub};
use gyre_helped::finish::Session;
use gyre_helped::hand_off::{Handed, Request, SHOWN_LANE, Sender, label_of, pack_digits, pack_mask, width};
use gyre_helped::hash::{Digest, short, values};
use gyre_helped::key::{HelperKey, N1, N2, Public, inner, vector};
use gyre_helped::pack::{Geometry, lane, point, weights};
use gyre_helped::prepare::Preparer;
use gyre_helped::public_test::w1_of;
use gyre_helped::shows::{Many, View};
use gyre_helped::sign::{Signer, challenge, digits_of, formatted};
use gyre_helped::wire::{Abort, Reader};
use harness::Meter;
use mldsa::Poly;

#[allow(clippy::large_enum_variant)]
enum Role {
    Honest(Preparer),
    Corrupt(Helper<Many<Attempts>>),
}

impl Rounds for Role {
    fn step(&self) -> Step {
        match self {
            Role::Honest(p) => p.step(),
            Role::Corrupt(h) => h.step(),
        }
    }

    fn round(&mut self, geo: &Geometry, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        match self {
            Role::Honest(p) => p.round(incoming),
            Role::Corrupt(h) => h.round(geo, incoming),
        }
    }
}

/// A batch that has passed: its public data, a sender for each honest helper and the points of each corrupt one.
pub struct Passed {
    pub rid: Digest,
    pub shown: Vec<u8>,
    pub senders: Vec<Option<Sender>>,
    pub points: Vec<Vec<Ready>>,
}

/// An honest run of one batch of the circuit with its check.
pub fn batch(keys: &Keys, corrupt: &[usize], groups: usize) -> Passed {
    let (public, task) = (&keys.public, [1; 32]);
    let geo = Geometry::new(public.helpers(), public.corrupt(), public.lanes()).unwrap();
    let role = |key: &HelperKey| {
        let (a, seed) = (key.me(), [key.me() as u8; 32]);
        if !corrupt.contains(&a) {
            return Role::Honest(Preparer::for_key(public, key.copy(), task, &seed, groups).unwrap());
        }
        let parts = (0..groups).map(|_| Attempts::for_key(View::of(geo.to_points[a].clone()), public));
        let program = Many::of(parts.collect());
        Role::Corrupt(Helper::new(&geo, a, key.peers().to_vec(), public.kid(), task, &seed, program))
    };
    let mut roles: Vec<Role> = keys.helpers.iter().map(role).collect();
    run::batch(&mut Meter::new(geo.m).with_long_steps(), &geo, &mut roles, &task).unwrap();
    let mut out = Passed { rid: [0; 64], shown: Vec::new(), senders: Vec::new(), points: Vec::new() };
    for role in roles {
        match role {
            Role::Honest(p) => {
                out.rid = p.rid();
                let (sender, shown) = p.sender(public).unwrap();
                out.shown = shown;
                out.senders.push(Some(sender));
                out.points.push(Vec::new());
            }
            Role::Corrupt(mut h) => {
                out.senders.push(None);
                out.points.push(h.program_mut().unwrap().parts.iter_mut().map(|p| p.ready()).collect());
            }
        }
    }
    out
}

/// The message of one sender: its values, and a MAC for each signer.
pub type Sent = (Vec<u32>, Vec<[u8; 32]>);

/// The masks of sender a and signer j for one group, from their pair key.
pub fn masks(key: &[u8; 32], a: u32, j: u32, label: &Digest, group: u32, n: usize) -> Vec<u32> {
    values(
        b"gyre-helped/hand-off",
        &[key, &a.to_le_bytes(), &j.to_le_bytes(), label, &group.to_le_bytes()],
        n,
    )
}

/// What a corrupt sender with number a sends on the given values of each group, from its keys with the holders.
pub fn send(request: &Request, label: &Digest, a: u32, keys: &[[u8; 32]], plain: &[Vec<u32>]) -> Sent {
    let mut out = Vec::new();
    for (&g, v) in request.groups.iter().zip(plain) {
        let pads: Vec<_> =
            request.signers.iter().map(|&j| masks(&keys[j as usize], a, j, label, g, v.len())).collect();
        out.extend((0..v.len()).map(|c| pads.iter().fold(v[c], |x, pad| sub(x, pad[c]))));
    }
    let mac =
        |&j: &u32| short(b"gyre-helped/mac", &[&keys[j as usize], &a.to_le_bytes(), &j.to_le_bytes(), label]);
    (out, request.signers.iter().map(mac).collect())
}

/// The outputs and tags of a corrupt helper for one group, as Algorithm 6 lists them.
pub fn outputs(key: &HelperKey, group: &Ready, signers: &[u32]) -> Vec<u32> {
    let e = pack_digits(&group.e);
    let v0 = vector(&e, &group.xi, &group.x);
    let tags = signers.iter().flat_map(|&i| inner(&key.k()[i as usize], &v0).0);
    [&group.xi[..], &group.x, &e, &pack_mask(&group.m)].concat().into_iter().chain(tags).collect()
}

/// The message of a sender that has sent nothing: zeros.
pub fn nothing(request: &Request) -> Sent {
    let t = request.signers.len();
    (vec![0; request.groups.len() * width(t)], vec![[0; 32]; t])
}

impl Passed {
    /// The public part of the groups of a request.
    pub fn shown_of(&self, public: &Public, request: &Request) -> Vec<u8> {
        let each = public.lanes() * SHOWN_LANE;
        request.groups.iter().flat_map(|&g| self.shown[g as usize * each..][..each].to_vec()).collect()
    }

    /// The label of a request.
    pub fn label(&self, public: &Public, request: &Request) -> Digest {
        label_of(public, &self.rid, request, &self.shown_of(public, request))
    }

    /// The message of honest sender a, or its refusal in words.
    pub fn honest(&mut self, public: &Public, request: &Request, a: u32) -> Result<Sent, String> {
        let sender = self.senders[a as usize].as_mut().unwrap();
        let reply = sender.hand_off(public, &request.encode());
        let reply = reply.map_err(|e| format!("refused by sender {a} ({e:?})"))?;
        let (mut r, t) = (Reader::new(&reply), request.signers.len());
        let v = r.values(request.groups.len() * width(t)).unwrap();
        Ok((v, (0..t).map(|_| r.short().unwrap()).collect()))
    }

    /// The true message of corrupt helper a, which it may send any number of times.
    pub fn corrupt(&self, keys: &Keys, request: &Request, a: u32) -> Sent {
        let key = &keys.helpers[a as usize];
        let plain = |&g: &u32| outputs(key, &self.points[a as usize][g as usize], &request.signers);
        let plain: Vec<_> = request.groups.iter().map(plain).collect();
        send(request, &self.label(&keys.public, request), a, key.holders(), &plain)
    }
}

/// The coordinator's step on one message for each named sender. It does what hand_off::collect does, with no test.
pub fn gather(public: &Public, rid: &Digest, shown: &[u8], request: &Request, sent: &[Sent]) -> Handed {
    let (k, each) = (public.lanes(), width(request.signers.len()));
    let places: Vec<u32> = request.senders.iter().map(|&a| point(a as usize)).collect();
    let w = weights(&places, &Vec::from_iter((0..k).map(lane)));
    let value = |p: usize, s: usize, c: usize| {
        (0..sent.len()).fold(0, |x, a| add(x, mul(w[s][a], sent[a].0[p * each + c])))
    };
    let part = |p: usize, s: usize| &shown[(p * k + s) * SHOWN_LANE..][..SHOWN_LANE];
    let low = |b: &[u8]| (0..N2).map(|c| u32::from(b[1 + 2 * c]) + 256 * u32::from(b[2 + 2 * c])).collect();
    let take = |q: usize| {
        let mac = (0..32).map(|b| sent.iter().fold(0, |x, m| x ^ m.1[q][b]));
        [&request.encode()[..], rid, shown].concat().into_iter().chain(mac).collect()
    };
    let groups = 0..request.groups.len();
    Handed {
        label: label_of(public, rid, request, shown),
        request: request.clone(),
        shares: groups
            .clone()
            .map(|p| (0..k).map(|s| (0..each).map(|c| value(p, s, c)).collect()).collect())
            .collect(),
        d_low: groups.clone().map(|p| (0..k).map(|s| low(part(p, s))).collect()).collect(),
        void: groups.map(|p| (0..k).map(|s| part(p, s)[0] == 1).collect()).collect(),
        takes: (0..request.signers.len()).map(take).collect(),
    }
}

/// Each signer takes the hand-off, in the order of the request, or the first refusal in words.
pub fn take(public: &Public, handed: &Handed, signers: &mut [Signer]) -> Result<(), String> {
    for (q, &j) in handed.request.signers.iter().enumerate() {
        let taken = signers[j as usize].take(public, &handed.takes[q]);
        taken.map_err(|e| format!("refused by signer {j} ({e:?})"))?;
    }
    Ok(())
}

/// Rounds 1 and 2 of an attempt on the approved message, with the first element of E claimed as it is or with its
/// lowest bit changed. A claim of zeros then fails the test and ends the attempt. It gives the transform of the
/// challenge and psi.
pub fn respond(
    public: &Public,
    handed: &Handed,
    (place, lane): (usize, usize),
    signers: &mut [Signer],
    lie: bool,
) -> Result<(Poly, Vec<u32>), String> {
    let (s, m) = (&handed.request.signers, formatted(b"", APPROVED).unwrap());
    let text = |e: Abort| format!("refused in signing ({e:?})");
    let (mut session, one) = Session::open(public, handed, place, lane, &m).unwrap();
    let first = round(signers, s, |p| p.round1_among(public, s, &m, &one)).map_err(text)?;
    let mut e = session.sum_one(&first).unwrap();
    e[0] ^= u32::from(lie);
    let two = session.claim_one(&e).unwrap();
    let second = round(signers, s, |p| p.round2(public, &two)).map_err(text)?;
    let psi = session.sum_two(public, &second).unwrap().0;
    let three = session.claim_two(public, &[0; N1], &[0; N2]).unwrap().0;
    s.iter().for_each(|&j| assert_eq!(signers[j as usize].round3(public, &three), Err(Abort::Failed)));
    let w1 = w1_of(&handed.d_low[place][lane], &digits_of(&e));
    Ok((challenge(&public.mu(b"", APPROVED).unwrap(), &w1).1, psi))
}
