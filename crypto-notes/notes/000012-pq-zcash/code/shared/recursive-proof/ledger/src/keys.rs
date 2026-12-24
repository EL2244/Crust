//! Accounts, addresses and the signing device (sections 1, 7 and 15).

use crate::bundle::Plan;
use crate::net::{tag, Net, SEAT_BITS, T_MAX};
use crate::prim::{kmac256, sha256};
use crate::signer::{self, Set};
use crate::{bytes, cmp, num, num2, word, Path, W, Z};

/// The number of the signature scheme.
pub const ALG: u64 = 1;

/// A signing key, of the design's scheme or of the network's other one.
struct Key {
    vk: W,
    own: Option<signer::Key>,
    other: Option<(crate::net::Other, W)>,
}
impl Key {
    fn new(net: &Net, seed: &W) -> Key {
        match net.other {
            Some(s) => Key { vk: (s.key)(seed), own: None, other: Some((s, *seed)) },
            None => {
                let k = Set::new(&net.chid).keygen(seed);
                Key { vk: k.vk, own: Some(k), other: None }
            }
        }
    }
    fn sign(&self, m: &W) -> Option<Vec<u64>> {
        self.other.map_or_else(|| self.own.as_ref()?.sign(m), |(s, seed)| Some((s.sign)(&seed, m)))
    }
}

/// A member's signing key and token key.
pub type Seat = (W, W);

/// A standard signature scheme whose key is named by the second word of a seat, and checked in a proof of its own.
pub trait Stock: Sync {
    /// The leaf word of the key with seed xi.
    fn leaf_word(&self, net: &Net, xi: &W, salt: &W) -> W;
    /// The salt, the public key and a signature on msg made with the randomness rnd.
    fn reply(&self, xi: &W, salt: &W, msg: &W, rnd: &W) -> Vec<u64>;
}

/// A quorum: t of up to 16 seats. The account key is its hash.
#[derive(Clone)]
pub struct Policy {
    pub t: u64,
    pub seats: Vec<Seat>,
    pub hv: W,
}
impl Policy {
    fn leaves(&self, net: &Net) -> Vec<W> {
        self.seats.iter().map(|s| net.h2(tag::KEYLEAF, &s.0, &s.1)).collect()
    }
    pub fn root(&self, net: &Net) -> W {
        net.root(tag::MEMBER, SEAT_BITS, &self.leaves(net))
    }
    pub fn path(&self, net: &Net, seat: usize) -> Path {
        net.path(tag::MEMBER, SEAT_BITS, &self.leaves(net), seat)
    }
    pub fn avk(&self, net: &Net) -> W {
        net.h(tag::POLICY, &[[self.t, ALG, SEAT_BITS as u64, 0], self.root(net), self.hv])
    }
}

/// What a host holds: the policy and the view root.
#[derive(Clone)]
pub struct Account {
    pub policy: Policy,
    pub avk: W,
    pub vr: W,
}
/// The keys of one address.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Address {
    pub beta: W,
    pub nk: W,
    pub ak: W,
    pub pk: W,
}
impl Account {
    pub fn new(net: &Net, t: u64, seats: Vec<Seat>, vr: W) -> Account {
        let policy = Policy { t, seats, hv: net.h(tag::HV, &[vr]) };
        Account { avk: policy.avk(net), policy, vr }
    }
    pub fn address(&self, net: &Net, j: &W) -> Address {
        let (beta, nk) = (net.h(tag::KEY, &[self.vr, num(1), *j]), net.h(tag::KEY, &[self.vr, num(2), *j]));
        let ak = net.h2(tag::OW, &self.avk, &beta);
        Address { beta, nk, ak, pk: net.h2(tag::PK, &ak, &net.h(tag::NK, &[nk])) }
    }
    /// The key that is hashed into a plan's randomness.
    pub fn hk(&self, net: &Net) -> W {
        net.h(tag::KEY, &[self.vr, num(3), Z])
    }
}

/// A signature on a message, at a seat of a policy.
#[derive(Clone, Debug)]
pub struct Approval {
    pub seat: usize,
    pub msg: W,
    pub sig: Vec<u64>,
}

/// The device in software: a function of its seed and the request.
pub struct Device {
    seed: [u8; 32],
}
/// A single account has a number, a shared one a label.
#[derive(Clone, Copy)]
pub enum Label {
    Single(u64),
    Shared(W),
}
impl Device {
    pub fn new(seed: [u8; 32]) -> Device {
        Device { seed }
    }
    /// A child of the seed, by the transparent pool's tagged SHA-256.
    fn child(&self, net: &Net, t: u64) -> [u8; 32] {
        sha256(&[&bytes(&[num(t), num(net.net)]), &self.seed[..]].concat())
    }
    fn sub(&self, net: &Net, role: u64, xs: &[W]) -> W {
        net.h(tag::ACCT, &[&[word(&self.child(net, 303)), num(role)], xs].concat())
    }
    fn sk(&self, net: &Net, label: Label) -> W {
        match label {
            Label::Single(i) => self.sub(net, 0, &[num(i)]),
            Label::Shared(l) => self.sub(net, 1, &[l]),
        }
    }
    fn key(&self, net: &Net, label: Label) -> Key {
        Key::new(net, &net.h(tag::KEY, &[self.sk(net, label), num(5), num(ALG)]))
    }
    fn named(net: &Net, role: u64, label: Label) -> Vec<u8> {
        let (kind, l) = match label {
            Label::Single(i) => (0u64, num(i)),
            Label::Shared(l) => (1, l),
        };
        [&role.to_le_bytes()[..], &bytes(&[net.chid]), &kind.to_le_bytes(), &ALG.to_le_bytes(), &bytes(&[l])].concat()
    }
    /// The seed of a standard key (role 0), and the key of its signer's randomness (role 1).
    fn stock_secret(&self, net: &Net, role: u64, label: Label) -> W {
        word(&kmac256(&self.child(net, 308), b"pq ml", &Device::named(net, role, label), 32))
    }
    fn token_key(&self, net: &Net, label: Label) -> W {
        let ask = kmac256(&self.child(net, 307), b"pq eo", &Device::named(net, 0, label), 64);
        net.h2(tag::TOKEN, &word(&ask[..32]), &word(&ask[32..]))
    }
    /// A member's pair.
    pub fn seat(&self, net: &Net, label: Label) -> Seat {
        match &net.stock {
            None => (self.key(net, label).vk, self.token_key(net, label)),
            Some(s) => (Z, s.leaf_word(net, &self.stock_secret(net, 0, label), &self.token_key(net, label))),
        }
    }
    /// The full viewing key of a single account.
    pub fn single(&self, net: &Net, i: u64) -> Account {
        let l = Label::Single(i);
        Account::new(net, 1, vec![self.seat(net, l)], self.view_root(net, l))
    }
    fn view_root(&self, net: &Net, single: Label) -> W {
        net.h(tag::KEY, &[self.sk(net, single), num(4), Z])
    }
    /// A member's part of a shared account's view root, for an account without transparent keys.
    pub fn part(&self, net: &Net, label: W, t: u64, seats: &[Seat]) -> W {
        let leaves = Policy { t, seats: seats.to_vec(), hv: Z }.leaves(net);
        self.sub(net, 2, &[&[label, Z, num(t)], &leaves[..]].concat())
    }
    /// The device's seat. The account key is recomputed, and a single account must be the device's own.
    /// With no enrollment, a shared account is held to the tests on its terms alone.
    fn place(&self, net: &Net, label: Label, acct: &Account, own: Seat) -> Result<usize, &'static str> {
        let need = |ok: bool, name| if ok { Ok(()) } else { Err(name) };
        let p = &acct.policy;
        need(acct.avk == p.avk(net) && p.hv == net.h(tag::HV, &[acct.vr]), "57")?;
        match label {
            Label::Single(_) => need(p.t == 1 && p.seats == [own] && acct.vr == self.view_root(net, label), "72")?,
            Label::Shared(l) => {
                need(p.t > 1 && l[0] % 256 == ALG, "84")?;
                need(p.t <= p.seats.len() as u64 && p.seats.len() as u64 <= T_MAX, "65")?
            }
        }
        p.seats.iter().position(|s| *s == own).ok_or("72")
    }
    /// Recomputes the descriptors from the plan's actions, tests the request, and signs. The error names the check.
    pub fn approve(&self, net: &Net, label: Label, acct: &Account, plan: &Plan) -> Result<Approval, &'static str> {
        let msg = || net.h2(tag::MSG, &plan.head.txid(net), &num2(0, plan.groups.len() as u64));
        if let Some(s) = &net.stock {
            let seat = self.place(net, label, acct, self.seat(net, label))?;
            plan.device_checks(net, acct)?;
            let msg = msg();
            let drawn = [bytes(&[msg, Z]), bytes(&[prover::hash::os_seed()])].concat();
            let rnd = word(&kmac256(&bytes(&[self.stock_secret(net, 1, label)]), b"pq ml r", &drawn, 32));
            return Ok(Approval {
                seat,
                msg,
                sig: s.reply(&self.stock_secret(net, 0, label), &self.token_key(net, label), &msg, &rnd),
            });
        }
        let key = self.key(net, label);
        let seat = self.place(net, label, acct, (key.vk, self.token_key(net, label)))?;
        plan.device_checks(net, acct)?;
        let msg = msg();
        Ok(Approval { seat, msg, sig: key.sign(&msg).ok_or("search")? })
    }
}

/// Founds a shared account: seats in rising order of keys, and the view root from all parts.
pub fn shared(net: &Net, devices: &[&Device], label: W, t: u64) -> Account {
    let mut members: Vec<(Seat, &Device)> = devices.iter().map(|d| (d.seat(net, Label::Shared(label)), *d)).collect();
    members.sort_by(|a, b| cmp(&a.0 .0, &b.0 .0).then(cmp(&a.0 .1, &b.0 .1)));
    let seats: Vec<Seat> = members.iter().map(|m| m.0).collect();
    let parts: Vec<W> = members.iter().map(|m| m.1.part(net, label, t, &seats)).collect();
    Account::new(net, t, seats, net.h(tag::VR, &[&[label, Z], &parts[..]].concat()))
}

/// A one-time account whose key the host holds. It signs bundles without spends, and fills idle signature checks.
pub struct HostKey<'a> {
    pub account: Account,
    sign: Box<dyn Fn(&W) -> Vec<u64> + 'a>,
}
impl<'a> HostKey<'a> {
    pub fn new(net: &'a Net, seed: &W) -> HostKey<'a> {
        let (account, seed) = (|seat| Account::new(net, 1, vec![seat], net.h(tag::KEY, &[*seed, num(4), Z])), *seed);
        if let Some(s) = &net.stock {
            return HostKey {
                account: account((Z, s.leaf_word(net, &seed, &Z))),
                sign: Box::new(move |m| s.reply(&seed, &Z, m, &Z)),
            };
        }
        let key = Key::new(net, &seed);
        HostKey { account: account((key.vk, Z)), sign: Box::new(move |m| key.sign(m).expect("the search ends")) }
    }
    pub fn sign(&self, msg: W) -> Approval {
        Approval { seat: 0, msg, sig: (self.sign)(&msg) }
    }
}
