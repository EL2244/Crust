//! The bound form (specs/glaze-joined-forms.md): the steps of pool and signer behind gates from all signers, so that
//! copied processes, repeated bytes and restored disks show nothing beside one signer that is never copied. Each
//! round of a pool has a node and runs only on the gates of all others on it. In a block Reveal, Score and
//! Prove alone have a node, and their replies leave under a seal that the gates on it open.
pub mod coordinator;
pub mod pool;
pub mod sign;

use crate::form::{BOUND, Form, LATE};
use crate::keys::{Group, Key};
use crate::wire;
use crate::wire::{Digest, digest};
use glaze::draw::Draw;
use glaze::ring::{Int, N};
use zeroize::Zeroizing;

/// Bytes of a gate, of a link key and of the key of a seal.
pub const GATE: usize = 32;
/// Bytes of a string.
pub const STRING: usize = 64;
/// A gate.
pub type Gate = [u8; GATE];

/// The kinds of nodes. Commit takes its coins on the last node of the trunk.
pub(crate) const START: u8 = 0;
pub(crate) const TRUNK: u8 = 1;
pub(crate) const REVEAL: u8 = 2;
pub(crate) const SCORE: u8 = 3;
pub(crate) const PROVE: u8 = 4;

/// Whether the steps of this form run behind gates.
pub(crate) fn gated(form: Form) -> bool {
    form.kind == BOUND || form.kind == LATE
}

fn number(party: usize) -> [u8; 2] {
    (party as u16).to_le_bytes()
}

/// The link key of two parties, from their pair key.
pub fn link(pair: &[u8; 32], group: &Digest, one: usize, other: usize) -> Gate {
    let (low, high) = if one < other { (one, other) } else { (other, one) };
    Draw::new("glaze-joined/bound-link", &[pair, group, &number(low), &number(high)]).key()
}

/// The gate of one party toward another on a node.
pub fn gate(link: &Gate, node: &Digest, from: usize, to: usize) -> Gate {
    Draw::new("glaze-joined/bound-gate", &[link, node, &number(from), &number(to)]).key()
}

/// Lays the seal of a party on a node over the bytes, or takes it off. The key is the sum of the gates toward it.
pub fn seal(group: &Digest, set: &[usize], node: &Digest, party: usize, key: &Gate, bytes: &mut [u8]) {
    let mut members = Vec::with_capacity(2 * set.len());
    for i in 0..set.len() {
        members.extend_from_slice(&number(set[i]));
    }
    let mut d = Draw::new("glaze-joined/bound-seal", &[group, &members, node, &number(party), key]);
    let mut pad = Zeroizing::new(vec![0u8; bytes.len()]);
    d.fill(&mut pad);
    for i in 0..bytes.len() {
        bytes[i] ^= pad[i];
    }
}

/// A node of this kind on a digest and three strings.
fn node(kind: u8, before: &Digest, parts: [&[u8]; 3]) -> Digest {
    digest("glaze-joined/bound-node", &[&[kind], before, parts[0], parts[1], parts[2]])
}

/// The first node of a pool, on the task and all strings.
pub fn first(group: &Digest, task: &[u8], strings: &[u8]) -> Digest {
    node(START, group, [task, strings, &[]])
}

/// The digest of the part of a request that one party alone gets.
pub fn part(party: usize, private: &[u8]) -> Digest {
    digest("glaze-joined/bound-part", &[&number(party), private])
}

/// The node of a later request of a pool, on its common part and the digests of all private parts.
pub fn next(before: &Digest, round: u32, common: &[u8], parts: &[u8]) -> Digest {
    let common = digest("glaze-joined/bound-common", &[common]);
    node(TRUNK, before, [&round.to_le_bytes(), &common, parts])
}

/// The node of a step in a block, on the node before it and what all signers get alike.
pub fn branch(before: &Digest, step: u8, request: &[u8]) -> Digest {
    node(step, before, [request, &[], &[]])
}

/// The node of Reveal: the pool's last node, the block, the digest of the message and the digest that the block binds.
pub fn revealed(trunk: &Digest, block: usize, mu: &Digest, bound: &Digest) -> Digest {
    let mut request = (block as u32).to_le_bytes().to_vec();
    request.extend_from_slice(mu);
    request.extend_from_slice(bound);
    branch(trunk, REVEAL, &request)
}

/// Whether a request for Reveal lists the padded sums in place of their root: at 228 bits, where more than T sign.
pub(crate) fn lists_sums(g: &Group) -> bool {
    g.row.form.level == 228 && g.row.core.signers > g.row.core.t
}

/// The root of the padded sums of a block, from the end of a request for Reveal, if this has its length.
pub fn root(g: &Group, sid: &Digest, block: usize, rest: &[u8]) -> Option<Digest> {
    let (per, size) = (g.row.core.per_block, wire::cells_bytes(g));
    if rest.len() != if lists_sums(g) { per * size } else { 64 } {
        return None;
    }
    if !lists_sums(g) {
        return Some(wire::arrays::<64>(rest)[0]);
    }
    let mut leaves = Vec::with_capacity(per);
    for k in 0..per {
        leaves.push(wire::sum_leaf(sid, block, k, &rest[k * size..(k + 1) * size]));
    }
    let tree = wire::sum_tree(&leaves);
    Some(tree[tree.len() - 1][0])
}

fn absorb(out: &mut Vec<u8>, x: &Int) {
    for i in 0..N {
        out.extend_from_slice(&x[i].to_le_bytes());
    }
}

/// What one process holds from its one draw on: its seed, and its link keys by place. It is wiped when dropped.
pub(crate) struct Own {
    group: Digest,
    party: usize,
    set: Vec<usize>,
    seed: Zeroizing<Vec<u8>>,
    links: Zeroizing<Vec<Gate>>,
    /// A digest of the own key, the row, the form, kappa, the share and the rest.
    mark: Zeroizing<Vec<u8>>,
}

impl Own {
    /// The link keys with the members of the key's set, with zeros at the own place.
    fn links(key: &Key) -> Zeroizing<Vec<Gate>> {
        let mut links = Zeroizing::new(vec![[0u8; GATE]; key.set.len()]);
        for place in 0..key.set.len() {
            let other = key.set[place];
            if other != key.id {
                links[place] = link(&key.pairs[other], &key.group, key.id, other);
            }
        }
        links
    }

    fn mark(key: &Key) -> Zeroizing<Vec<u8>> {
        let (share, rest) = (&key.share, &key.tested.rest.x);
        let mut values = Zeroizing::new(Vec::with_capacity(8 * N * (1 + share.len() + rest.len())));
        absorb(&mut values, &key.tested.kappa);
        for j in 0..share.len() {
            absorb(&mut values, &share[j]);
        }
        for j in 0..rest.len() {
            absorb(&mut values, &rest[j]);
        }
        let (named, mut out) = ([key.row, key.form.kind, key.form.level], Zeroizing::new(vec![0u8; 32]));
        Draw::new("glaze-joined/bound-own", &[&key.pairs[key.id], &named, &values]).fill(&mut out);
        out
    }

    /// The one draw: the seed that the process keeps, and the string that it sends.
    pub(crate) fn draw(key: &Key, build: &[u8; 32], task: &[u8], count: u64, fresh: &[u8]) -> (Own, Vec<u8>) {
        let (party, count) = (number(key.id), count.to_le_bytes());
        let parts: [&[u8]; 7] = [&key.pairs[key.id], &key.group, &party, build, task, &count, fresh];
        let mut d = Draw::new("glaze-joined/bound-string", &parts);
        let (mut seed, mut string) = (Zeroizing::new(vec![0u8; 64]), vec![0u8; STRING]);
        d.fill(&mut seed);
        d.fill(&mut string);
        ct::open_slice(&string);
        let (links, mark) = (Own::links(key), Own::mark(key));
        (Own { group: key.group, party: key.id, set: key.set.clone(), seed, links, mark }, string)
    }

    /// Whether the key has the link keys and the digest of the draw. The verdict is opened.
    pub(crate) fn of(&self, key: &Key) -> bool {
        if key.set != self.set || key.pairs.len() <= self.set[self.set.len() - 1] {
            return false;
        }
        let (links, mut same) = (Own::links(key), true);
        for place in 0..links.len() {
            same &= moulin_mpc::channel::same(&links[place], &self.links[place]);
        }
        same && moulin_mpc::channel::same(&Own::mark(key), &self.mark)
    }

    /// The coins of the step on a node. Only Commit adds further bytes.
    pub(crate) fn coins(&self, node: &Digest, more: &[u8], out: &mut [u8; 64]) {
        Draw::new("glaze-joined/bound-coins", &[&self.seed, node, more]).fill(out);
    }

    /// The gates toward all others on a node, in the order of the set, and the sum of the gates toward this party.
    pub(crate) fn gates(&self, node: &Digest) -> (Vec<u8>, Awaited) {
        let mut sent = Vec::with_capacity(GATE * (self.set.len() - 1));
        let mut sum = Zeroizing::new(vec![0u8; GATE]);
        for place in 0..self.set.len() {
            let other = self.set[place];
            if other != self.party {
                sent.extend_from_slice(&gate(&self.links[place], node, self.party, other));
                let due = Zeroizing::new(gate(&self.links[place], node, other, self.party));
                for i in 0..GATE {
                    sum[i] ^= due[i];
                }
            }
        }
        ct::open_slice(&sent);
        (sent, Awaited { node: *node, sum })
    }

    /// The gates on a node, and then the reply under its seal.
    pub(crate) fn sealed(&self, node: &Digest, mut reply: Zeroizing<Vec<u8>>) -> (Vec<u8>, Awaited) {
        let (mut out, awaited) = self.gates(node);
        let mut key = Zeroizing::new([0u8; GATE]);
        key.copy_from_slice(&awaited.sum);
        seal(&self.group, &self.set, node, self.party, &key, &mut reply);
        ct::open_slice(&reply);
        out.extend_from_slice(&reply);
        (out, awaited)
    }
}

/// A node on which the process has sent its gates, and the sum of the gates that it awaits there.
pub(crate) struct Awaited {
    pub(crate) node: Digest,
    sum: Zeroizing<Vec<u8>>,
}

impl Awaited {
    /// Whether these bytes are the sum. The test has no early exit, and only its verdict is opened.
    pub(crate) fn met(&self, gates: &[u8]) -> bool {
        moulin_mpc::channel::same(&self.sum, gates)
    }
}
