//! Policies, notes, leaves, nullifiers, policy commitments, links and gates (A.2).
use crate::suite::*;
use base::{bytes, prf33, Dg};

/// Values lie below 2^51.
pub const VALUE_BITS: u32 = 51;
/// Key names of the four levels of a policy's key tree, from the leaves.
pub const PN: [&str; 4] = ["pn0", "pn1", "pn2", "pn3"];
/// The algorithm number of the preimage-proof signature.
pub const ALG_AP: u64 = 1;

/// A member's leaf hashes 64 bytes.
pub fn member_leaf(kd: &Dg, uw: &Dg) -> Dg {
    kh("pl", &[*kd, *uw].concat())
}

/// Every other leaf hashes 32 bytes.
pub fn filler_leaf(x: &Dg) -> Dg {
    kh("pl", x)
}

/// The tree over the 16 leaves: level 0 is the leaves, level 4 the root.
#[derive(Clone, Debug, PartialEq)]
pub struct KeyTree(pub Vec<Vec<Dg>>);

impl KeyTree {
    pub fn new(leaves: [Dg; 16]) -> KeyTree {
        let mut t = vec![leaves.to_vec()];
        for l in 0..4 {
            let up = t[l].chunks(2).map(|p| kh(PN[l], &p.concat())).collect();
            t.push(up);
        }
        KeyTree(t)
    }
    pub fn root(&self) -> Dg {
        self.0[4][0]
    }
    pub fn path(&self, i: usize) -> [Dg; 4] {
        std::array::from_fn(|l| self.0[l][(i >> l) ^ 1])
    }
}

/// A t-of-n policy with all that a prover needs of it.
#[derive(Clone, Debug, PartialEq)]
pub struct Policy {
    pub alg: u64,
    pub t: u64,
    /// (kd, uw) of each member, kd rising as bytes
    pub members: Vec<(Dg, Dg)>,
    pub tree: KeyTree,
    pub mask: Mask,
    /// the policy digest
    pub pol: Dg,
}

impl Policy {
    /// The members must be in their order already. vs is the account's view secret.
    pub fn new(su: Suite, alg: u64, t: u64, members: &[(Dg, Dg)], vs: &Dg) -> Policy {
        assert!(members.len() <= 15);
        let leaves = std::array::from_fn(|i| match members.get(i) {
            Some((kd, uw)) => member_leaf(kd, uw),
            None if i == 15 && su == Suite::Sealed => filler_leaf(&su.h2("bind", &[&bytes(vs)])),
            None => filler_leaf(&su.f(vs, "fill", &[&[i as u8]])),
        });
        let tree = KeyTree::new(leaves);
        let mask = su.ex("pol", &su.f(vs, "pol", &[])).s;
        let pol = policy(su, alg, t, &tree.root(), &mask);
        Policy { alg, t, members: members.to_vec(), tree, mask, pol }
    }
}

pub fn policy(su: Suite, alg: u64, t: u64, kr: &Dg, s: &Mask) -> Dg {
    su.com("pol", &kh("pol", &[&[alg, t][..], kr].concat()), s)
}

pub fn owner_x(su: Suite, nk: &Expanded, pol: &Dg) -> Dg {
    su.com("ow", &kh("ow", &[nk.x, *pol].concat()), &nk.s)
}
pub fn address_key_x(su: Suite, ow: &Dg, bl: &Expanded) -> Dg {
    su.com("pk", &kh("pk", &[*ow, bl.x].concat()), &bl.s)
}
pub fn commitment_x(su: Suite, v: u64, rho: &Dg, rcm: &Expanded, pk: &Dg) -> Dg {
    su.com("cm", &kh("cm", &[&[0, v][..], rho, &rcm.x, pk].concat()), &rcm.s)
}
pub fn nullifier_x(su: Suite, nk: &Dg, rcm: &Dg, bl: &Dg, leaf: &Dg) -> Dg {
    if let Some(h) = base::other_hash() {
        return su.com("nf", leaf, &(h.mask)([nk, rcm, bl], leaf).try_into().unwrap());
    }
    let mut kn = [0; 4];
    for (j, k) in [nk, rcm, bl].into_iter().enumerate() {
        let y = prf33(k, leaf, j as u8, 4);
        (0..4).for_each(|i| kn[i] ^= y[i]);
    }
    su.com("nf", leaf, &prf33(&kn, leaf, 3, 12).try_into().unwrap())
}

pub fn owner(su: Suite, nk: &Dg, pol: &Dg) -> Dg {
    owner_x(su, &su.ex("ow", nk), pol)
}
pub fn address_key(su: Suite, ow: &Dg, bl: &Dg) -> Dg {
    address_key_x(su, ow, &su.ex("pk", bl))
}
pub fn nullifier(su: Suite, nk: &Dg, rcm: &Dg, bl: &Dg, leaf: &Dg) -> Dg {
    nullifier_x(su, &su.ex("ow", nk).x, &su.ex("cm", rcm).x, &su.ex("pk", bl).x, leaf)
}

#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Note {
    pub v: u64,
    pub rho: Dg,
    pub rcm: Dg,
    pub pk: Dg,
}

impl Note {
    pub fn cm(&self, su: Suite) -> Dg {
        commitment_x(su, self.v, &self.rho, &su.ex("cm", &self.rcm), &self.pk)
    }
}

/// The four public words of a leaf.
#[derive(Clone, Copy, Debug, PartialEq, Default)]
pub struct Meta {
    pub mode: u64,
    pub amt: u64,
    pub w2: u64,
    pub w3: u64,
}

impl Meta {
    /// A proved output, less a fee bump.
    pub fn output(amt: u64) -> Meta {
        Meta { mode: 0, amt, w2: 0, w3: 0 }
    }
    pub fn mint(vm: u64, height: u64, rank: u64) -> Meta {
        Meta { mode: 1, amt: vm, w2: height, w3: rank }
    }
    pub fn words(&self) -> [u64; 4] {
        [self.mode, self.amt, self.w2, self.w3]
    }
    /// What a leaf is worth whose note has the value v.
    pub fn value(&self, v: u64) -> u64 {
        if self.mode == 1 { self.amt } else { v.wrapping_sub(self.amt) }
    }
}

pub fn leaf(cm: &Dg, m: &Meta) -> Dg {
    kh("leaf", &[*cm, m.words()].concat())
}
/// The empty value of the note tree.
pub fn empty_leaf() -> Dg {
    kh("leaf", &[])
}
/// A node of the note tree.
pub fn tree_node(l: &Dg, r: &Dg) -> Dg {
    base::node(l, r)
}

/// rk, with the mask of Ex(rk; seed)
pub fn policy_commitment(su: Suite, pol0: &Dg, pol1: &Dg, s: &Mask) -> Dg {
    su.com("rk", &kh("rk", &[*pol0, *pol1].concat()), s)
}
/// cv: a commitment to one word
pub fn cv(su: Suite, a: u64, s: &Mask) -> Dg {
    su.com("lk", &[a, 0, 0, 0], s)
}
/// A gate from its amount and seed.
pub fn gate(su: Suite, amount: u64, seed: &Dg) -> Dg {
    cv(su, amount, &su.ex("gate", seed).s)
}
/// lk_0
pub fn gates(g1: &Dg, g2: &Dg) -> Dg {
    kh("fg", &[*g1, *g2].concat())
}
