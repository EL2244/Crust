//! The hand-off: each helper that passed a batch sends one message, and then T signers hold additive shares of a
//! group's k attempts, with no message from a helper to a signer.
//!
//! The coordinator names groups, T holders S with a fresh nonce of each, a level k' and senders H' with
//! |H'| > d + h + k' - 1 and 2|H'| > m + h. The label hashes these with kid, rid and the public part of the
//! groups. Sender a sends, for each output v among xi, x, E (five digits to an element), m (two values to an element)
//! and the tags tau_i = <K_i, V0> for i in S, the value v(a) - sum_{j in S} PRF(k_aj; label, v), and a MAC on label for
//! each j. The coordinator interpolates the lanes over H' and keeps them as its own share. Signer j tests the rules,
//! the public part and its nonce, strikes the nonce, tests the XOR of its MACs, drops void lanes, and holds
//! sum_a L_{s,a} PRF(k_aj; label, v) for lane s. For each lane, the coordinator's share and the signers' shares sum
//! to the lane's values.
use crate::circuit::Ready;
use crate::extension::F11;
use crate::field::{Q, add, mul, reduce, sub};
use crate::hash::{Digest, digest, short, values};
use crate::key::{E_VALUES, HelperKey, HolderKey, M_VALUES, MOST, N1, N2, OUTPUTS, Public, inner, vector};
use crate::pack::{lane, point, weights};
use crate::wire::{Abort, Reader, Writer};
use alloc::vec::Vec;
use zeroize::Zeroize;

/// Bytes of one lane's public part: a flag for a void lane, and D mod 1024 in two bytes for each of 1,536 values.
pub const SHOWN_LANE: usize = 1 + 2 * N2;
/// Bytes of a MAC.
pub const MAC_BYTES: usize = 32;

/// The values of one lane that a hand-off shares for T signers: the outputs and one tag in F for each signer.
pub fn width(signers: usize) -> usize {
    OUTPUTS + 11 * signers
}

/// Whether the circuit's outputs at one helper have their lengths for k lanes, with values below q. The lengths are
/// public; the values are read in full, and only the verdict on them becomes public.
pub fn fits(ready: &Ready, lanes: usize) -> bool {
    let mut lengths =
        ready.xi.len() == N1 && ready.x.len() == N2 && ready.e.len() == N2 && ready.m.len() == N1;
    lengths = lengths && ready.d.len() == lanes && ready.void.len() == lanes;
    let mut values = below(&ready.xi, Q) & below(&ready.x, Q) & below(&ready.e, Q) & below(&ready.m, Q);
    for s in 0..ready.d.len() {
        lengths = lengths && ready.d[s].len() == N2;
        values &= below(&ready.d[s], Q);
    }
    lengths && ct::open(values)
}

/// The public part of a group: for each lane a byte for void, then D mod 1024 in two bytes each.
pub fn shown(ready: &Ready) -> Vec<u8> {
    // Outputs that were given out before, or that do not fit, show nothing.
    let mut fit = ready.d.len() == ready.void.len();
    for s in 0..ready.d.len() {
        fit = fit && ready.d[s].len() == N2;
    }
    if !fit {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(ready.void.len() * SHOWN_LANE);
    for s in 0..ready.void.len() {
        out.push(ready.void[s] as u8);
        for c in 0..N2 {
            let low = ready.d[s][c] % 1024;
            out.push(low as u8);
            out.push((low >> 8) as u8);
        }
    }
    // The void flags and D mod 1024 are the public part of the group.
    ct::open_slice(&out);
    out
}

/// Whether all values lie below the bound, with no branch on them.
fn below(v: &[u32], bound: u32) -> bool {
    let mut ok = true;
    for i in 0..v.len() {
        ok &= v[i] < bound;
    }
    ok
}

/// Whether a list names no value twice and each lies below the bound.
fn distinct_below(list: &[u32], bound: usize) -> bool {
    let mut ok = true;
    for i in 0..list.len() {
        if list[i] as usize >= bound {
            ok = false;
        }
        for j in 0..i {
            if list[i] == list[j] {
                ok = false;
            }
        }
    }
    ok
}

/// The place of x in a list, or the list's length if it is not there.
pub fn place_of(list: &[u32], x: u32) -> usize {
    let mut at = list.len();
    for i in 0..list.len() {
        if at == list.len() && list[i] == x {
            at = i;
        }
    }
    at
}

/// E, five digits of base 16 to an element: sum_t 16^t e_{5i+t}. It is linear, so it acts on points.
pub fn pack_digits(e: &[u32]) -> Vec<u32> {
    let mut out = alloc::vec![0u32; E_VALUES];
    for c in 0..N2 {
        out[c / 5] = add(out[c / 5], mul(e[c], 1 << (4 * (c % 5))));
    }
    out
}

/// m, two values of base 1024 to an element: m_{2g} + 1024 m_{2g+1}. It is linear, so it acts on points.
pub fn pack_mask(m: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(M_VALUES);
    for g in 0..M_VALUES {
        out.push(add(m[2 * g], mul(m[2 * g + 1], 1024)));
    }
    out
}

/// The coordinator's naming of a hand-off: groups of the batch, the signers S with a nonce of each, the level k' and
/// the senders H'.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Request {
    /// Groups of the batch, by number.
    pub groups: Vec<u32>,
    /// The T holders who sign, by number.
    pub signers: Vec<u32>,
    /// A fresh nonce of each signer, in the order of the signers.
    pub nonces: Vec<Digest>,
    /// The level k' of the helpers' points of each K_i.
    pub level: u32,
    /// The helpers who send, by number.
    pub senders: Vec<u32>,
}

impl Request {
    /// The request as bytes: the three lists and the level, with the nonces after the signers.
    pub fn encode(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.values(&self.groups);
        w.values(&self.signers);
        for i in 0..self.nonces.len() {
            w.bytes(&self.nonces[i]);
        }
        w.number(self.level as usize);
        w.values(&self.senders);
        w.finish()
    }

    /// Reads a request from the start of a message. Each list holds at most 1,024 entries.
    pub fn read(r: &mut Reader) -> Result<Request, Abort> {
        let groups = r.list(MOST)?;
        let signers = r.list(MOST)?;
        let bytes = r.bytes(64 * signers.len())?;
        let mut nonces = Vec::with_capacity(signers.len());
        for i in 0..signers.len() {
            let mut n = [0u8; 64];
            n.copy_from_slice(&bytes[64 * i..64 * i + 64]);
            nonces.push(n);
        }
        let level = r.number(MOST)? as u32;
        let senders = r.list(MOST)?;
        Ok(Request { groups, signers, nonces, level, senders })
    }

    /// A whole message that holds a request.
    pub fn decode(bytes: &[u8]) -> Result<Request, Abort> {
        let mut r = Reader::new(bytes);
        let request = Request::read(&mut r)?;
        r.end()?;
        Ok(request)
    }
}

/// The rules that each party tests on its own copy of a request: at least one group and none twice, exactly T
/// distinct holders, the level that the helpers hold, and distinct helpers as senders with |H'| > d + h + k' - 1 and
/// 2|H'| > m + h.
pub fn rules(public: &Public, request: &Request) -> Result<(), Abort> {
    let n = request.senders.len();
    let mut ok = !request.groups.is_empty() && distinct_below(&request.groups, usize::MAX);
    ok = ok && request.signers.len() == public.threshold && distinct_below(&request.signers, public.holders);
    ok = ok && request.nonces.len() == request.signers.len() && request.level as usize == public.level;
    ok = ok && distinct_below(&request.senders, public.helpers);
    ok = ok
        && n > public.degree() + public.corrupt + public.level - 1
        && 2 * n > public.helpers + public.corrupt;
    if ok { Ok(()) } else { Err(Abort::Rule) }
}

/// label: kid, rid, the request and the public part of its groups.
pub fn label_of(public: &Public, rid: &Digest, request: &Request, shown: &[u8]) -> Digest {
    digest(b"gyre-helped/label", &[&public.kid, rid, &request.encode(), shown])
}

/// The n masks that sender a and signer j share for one group under one label.
fn masks(key: &[u8; 32], sender: u32, signer: u32, label: &Digest, group: u32, n: usize) -> Vec<u32> {
    let (a, j, g) = (sender.to_le_bytes(), signer.to_le_bytes(), group.to_le_bytes());
    values(b"gyre-helped/hand-off", &[key, &a, &j, label, &g], n)
}

/// Sender a's MAC on a label for signer j.
fn mac(key: &[u8; 32], sender: u32, signer: u32, label: &Digest) -> [u8; 32] {
    short(b"gyre-helped/mac", &[key, &sender.to_le_bytes(), &signer.to_le_bytes(), label])
}

/// sum_a weights_a parts_a[from + c] for c below n.
fn combine(weights: &[u32], parts: &[Vec<u32>], from: usize, n: usize) -> Vec<u32> {
    let mut out = Vec::with_capacity(n);
    for c in 0..n {
        let mut sum: u64 = 0;
        for a in 0..weights.len() {
            // Sums of up to 32 products stay below 2^52.
            sum += weights[a] as u64 * parts[a][from + c] as u64;
            if a % 32 == 31 {
                sum = reduce(sum) as u64;
            }
        }
        out.push(reduce(sum));
    }
    out
}

/// The Lagrange weights from the senders' points to each of the k lanes.
fn lane_weights(senders: &[u32], lanes: usize) -> Vec<Vec<u32>> {
    let mut nodes = Vec::with_capacity(senders.len());
    for a in 0..senders.len() {
        nodes.push(point(senders[a] as usize));
    }
    let mut targets = Vec::with_capacity(lanes);
    for s in 0..lanes {
        targets.push(lane(s));
    }
    weights(&nodes, &targets)
}

/// The public part of the named groups: for each group and lane, D mod 1024 and whether the lane is void.
struct Shown {
    d_low: Vec<Vec<Vec<u32>>>,
    void: Vec<Vec<bool>>,
}

/// The public part of the named groups, read from bytes. Each group has k lanes.
fn read_shown(lanes: usize, groups: usize, bytes: &[u8]) -> Result<Shown, Abort> {
    if bytes.len() != groups * lanes * SHOWN_LANE {
        return Err(Abort::Malformed);
    }
    let mut ok = true;
    let (mut d_low, mut void) = (Vec::with_capacity(groups), Vec::with_capacity(groups));
    for g in 0..groups {
        let (mut lows, mut voids) = (Vec::with_capacity(lanes), Vec::with_capacity(lanes));
        for s in 0..lanes {
            let at = (g * lanes + s) * SHOWN_LANE;
            if bytes[at] > 1 {
                ok = false;
            }
            voids.push(bytes[at] == 1);
            let mut low = Vec::with_capacity(N2);
            for c in 0..N2 {
                let x = bytes[at + 1 + 2 * c] as u32 | ((bytes[at + 2 + 2 * c] as u32) << 8);
                if x >= 1024 {
                    ok = false;
                }
                low.push(x);
            }
            lows.push(low);
        }
        d_low.push(lows);
        void.push(voids);
    }
    if ok { Ok(Shown { d_low, void }) } else { Err(Abort::Malformed) }
}

/// A helper that passed a batch, with the circuit's outputs for each group, ready to hand each group off once.
pub struct Sender {
    key: HelperKey,
    /// The key under which the batch ran; each hand-off must be under the same.
    kid: Digest,
    rid: Digest,
    groups: Vec<Ready>,
    spent: Vec<bool>,
}

impl Sender {
    /// The sender of a batch that passed under the key named kid, or None if the batch ran under another key (its
    /// circuit used another matrix, and its attempts would sign under the wrong one), the helper's key serves
    /// another key, or a group does not fit the key's lanes or geometry. It does not test that the helper's
    /// key made the groups, so with the feature testing off only Preparer::sender calls it, on its own parts.
    pub(crate) fn new(
        public: &Public,
        key: HelperKey,
        kid: Digest,
        rid: Digest,
        shape: [usize; 3],
        groups: Vec<Ready>,
    ) -> Option<Sender> {
        // The caller passes Helper::shape, on which each round of the batch ran, so a batch on a geometry other than
        // the key's is refused: at a lower bound h', h' + 1 helpers within the key's bound would read its nonces.
        let mut ok = kid == public.kid && shape == [public.helpers, public.corrupt, public.lanes];
        ok = ok && key.serves(public);
        for g in 0..groups.len() {
            if groups[g].kid != public.kid {
                ok = false;
            }
        }
        for g in 0..groups.len() {
            if !fits(&groups[g], public.lanes) {
                ok = false;
            }
        }
        let spent = alloc::vec![false; groups.len()];
        if ok { Some(Sender { key, kid, rid, groups, spent }) } else { None }
    }

    /// Whether a group has been handed off.
    pub fn is_spent(&self, group: usize) -> bool {
        group < self.spent.len() && self.spent[group]
    }

    /// The one message of a hand-off: for each named group, its masked outputs and tags, then a MAC for each signer.
    /// It refuses a request that breaks the rules, that leaves this helper out, or that names a group twice or a
    /// group that it has handed off before.
    pub fn hand_off(&mut self, public: &Public, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::STACK, {
            if public.kid != self.kid || !self.key.serves(public) {
                return Err(Abort::Rule);
            }
            let request = Request::decode(incoming)?;
            rules(public, &request)?;
            let me = self.key.me as u32;
            let mut ok = place_of(&request.senders, me) < request.senders.len();
            let mut fresh = true;
            let mut shown = Vec::new();
            for p in 0..request.groups.len() {
                let g = request.groups[p] as usize;
                if g >= self.groups.len() {
                    ok = false;
                } else {
                    fresh = fresh && !self.spent[g];
                    shown.extend_from_slice(&crate::hand_off::shown(&self.groups[g]));
                }
            }
            if !ok || !fresh {
                return Err(Abort::Rule);
            }
            let label = label_of(public, &self.rid, &request, &shown);
            let mut values = Vec::with_capacity(request.groups.len() * width(public.threshold));
            for p in 0..request.groups.len() {
                self.spent[request.groups[p] as usize] = true;
                let mut one = self.sent(&request, &label, p);
                values.extend_from_slice(&one);
                one.zeroize();
            }
            let mut w = Writer::new();
            w.values(&values);
            values.zeroize();
            for q in 0..request.signers.len() {
                let j = request.signers[q];
                w.bytes(&mac(&self.key.holders[j as usize], me, j, &label));
            }
            Ok(w.finish())
        })
    }

    /// The masked outputs and tags of the group at place p of the request.
    fn sent(&self, request: &Request, label: &Digest, p: usize) -> Vec<u32> {
        let g = request.groups[p];
        let group = &self.groups[g as usize];
        let mut e = pack_digits(&group.e);
        let mut out = Vec::with_capacity(width(request.signers.len()));
        out.extend_from_slice(&group.xi);
        out.extend_from_slice(&group.x);
        out.extend_from_slice(&e);
        let mut m = pack_mask(&group.m);
        out.extend_from_slice(&m);
        m.zeroize();
        let mut v0 = vector(&e, &group.xi, &group.x);
        for q in 0..request.signers.len() {
            let tag: F11 = inner(&self.key.k[request.signers[q] as usize], &v0);
            tag.push_to(&mut out);
        }
        v0.zeroize();
        e.zeroize();
        let me = self.key.me as u32;
        for q in 0..request.signers.len() {
            let j = request.signers[q];
            let mut pad = masks(&self.key.holders[j as usize], me, j, label, g, out.len());
            for c in 0..out.len() {
                out[c] = sub(out[c], pad[c]);
            }
            pad.zeroize();
        }
        out
    }
}

/// What the coordinator keeps of a hand-off: the label and request, its own share of each lane, and each signer's
/// message.
pub struct Handed {
    /// The label.
    pub label: Digest,
    /// The request.
    pub request: Request,
    /// For each named group and each lane, the coordinator's share of the lane's values (empty for a void lane).
    pub shares: Vec<Vec<Vec<u32>>>,
    /// For each named group and each lane, D mod 1024.
    pub d_low: Vec<Vec<Vec<u32>>>,
    /// For each named group and each lane, whether it is void.
    pub void: Vec<Vec<bool>>,
    /// For each signer, in the order of S, its message: the request, rid, the public part and the XOR of its MACs.
    pub takes: Vec<Vec<u8>>,
}

/// One sender's message: its values, and the MAC for each signer.
fn read_reply(bytes: &[u8], values: usize, signers: usize) -> Result<(Vec<u32>, Vec<[u8; 32]>), Abort> {
    let mut r = Reader::new(bytes);
    let v = r.values(values)?;
    let raw = r.bytes(MAC_BYTES * signers)?;
    r.end()?;
    let mut macs = Vec::with_capacity(signers);
    for q in 0..signers {
        let mut m = [0u8; 32];
        m.copy_from_slice(&raw[MAC_BYTES * q..MAC_BYTES * q + MAC_BYTES]);
        macs.push(m);
    }
    Ok((v, macs))
}

/// The coordinator's side: from the request it sent, the batch's rid and the public part of the named groups, and the
/// senders' messages in the order of H', it interpolates each lane and writes each signer's message.
pub fn collect(
    public: &Public,
    rid: &Digest,
    shown: &[u8],
    request_bytes: &[u8],
    replies: &[Vec<u8>],
) -> Result<Handed, Abort> {
    let request = Request::decode(request_bytes)?;
    rules(public, &request)?;
    let Shown { d_low, void } = read_shown(public.lanes, request.groups.len(), shown)?;
    if replies.len() != request.senders.len() {
        return Err(Abort::Malformed);
    }
    let label = label_of(public, rid, &request, shown);
    let (t, lanes, each) = (request.signers.len(), public.lanes, width(request.signers.len()));
    let mut parts = Vec::with_capacity(replies.len());
    let mut macs = Vec::with_capacity(replies.len());
    let mut ok = true;
    for a in 0..replies.len() {
        match read_reply(&replies[a], request.groups.len() * each, t) {
            Ok((v, m)) => {
                parts.push(v);
                macs.push(m);
            }
            Err(_) => ok = false,
        }
    }
    if !ok {
        return Err(Abort::Malformed);
    }
    let lw = lane_weights(&request.senders, lanes);
    let mut shares = Vec::with_capacity(request.groups.len());
    for p in 0..request.groups.len() {
        let mut group = Vec::with_capacity(lanes);
        for s in 0..lanes {
            group.push(if void[p][s] { Vec::new() } else { combine(&lw[s], &parts, p * each, each) });
        }
        shares.push(group);
    }
    let mut takes = Vec::with_capacity(t);
    for q in 0..t {
        let mut x = [0u8; 32];
        for a in 0..macs.len() {
            for b in 0..32 {
                x[b] ^= macs[a][q][b];
            }
        }
        let mut take = request_bytes.to_vec();
        take.extend_from_slice(rid);
        take.extend_from_slice(shown);
        take.extend_from_slice(&x);
        takes.push(take);
    }
    Ok(Handed { label, request, shares, d_low, void, takes })
}

/// One attempt as a signer holds it after a hand-off: its label, group and lane, the signers, D mod 1024, and its
/// additive share of the lane's outputs and tags.
pub struct Share {
    /// The label.
    pub label: Digest,
    /// The group's number in the batch.
    pub group: u32,
    /// The lane.
    pub lane: u32,
    /// The signers S.
    pub signers: Vec<u32>,
    /// D mod 1024, public.
    pub d_low: Vec<u32>,
    /// The share: xi, x, E, m, then one tag for each signer.
    pub values: Vec<u32>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.values.zeroize();
    }
}

/// The signer's side: it tests the public data, the rules, that it is among the signers, the public part, and that the nonce at
/// its place is live; it then strikes the nonce, tests that the XOR of MACs matches the label that it computes, and
/// returns its share of each lane that is not void.
pub fn accept(
    public: &Public,
    key: &HolderKey,
    nonces: &mut Vec<Digest>,
    incoming: &[u8],
) -> Result<Vec<Share>, Abort> {
    if !key.serves(public) {
        return Err(Abort::Rule);
    }
    let mut r = Reader::new(incoming);
    let request = Request::read(&mut r)?;
    let rid = r.digest()?;
    let shown = r.bytes(request.groups.len() * public.lanes * SHOWN_LANE)?;
    let given = r.short()?;
    r.end()?;
    rules(public, &request)?;
    let me = key.me as u32;
    let at = place_of(&request.signers, me);
    if at == request.signers.len() {
        return Err(Abort::Rule);
    }
    let Shown { d_low, void } = read_shown(public.lanes, request.groups.len(), shown)?;
    let live = live_place(nonces, &request.nonces[at]);
    if live == nonces.len() {
        return Err(Abort::Nonce);
    }
    // The nonce is struck at the first take that passes the rules and these tests, before any MAC is tested, whether
    // the MACs then hold or not, so that each nonce admits one try at a MAC.
    let mut kept = Vec::with_capacity(nonces.len());
    for i in 0..nonces.len() {
        if i != live {
            kept.push(nonces[i]);
        }
    }
    *nonces = kept;
    let label = label_of(public, &rid, &request, shown);
    let mut expected = given;
    for a in 0..request.senders.len() {
        let sender = request.senders[a];
        let m = mac(&key.helpers[sender as usize], sender, me, &label);
        for b in 0..32 {
            expected[b] ^= m[b];
        }
    }
    // All bytes are read before the verdict, which alone becomes public.
    let mut differ = 0u8;
    for b in 0..32 {
        differ |= expected[b];
    }
    if ct::open(differ != 0) {
        return Err(Abort::Echo);
    }
    let mut out = Vec::new();
    for p in 0..request.groups.len() {
        shares_of_group(key, &request, &label, &d_low[p], &void[p], p, &mut out);
    }
    Ok(out)
}

/// The place of a nonce among the live ones, or their number if it is not there.
pub(crate) fn live_place(nonces: &[Digest], nonce: &Digest) -> usize {
    let mut at = nonces.len();
    for i in 0..nonces.len() {
        if at == nonces.len() && nonces[i] == *nonce {
            at = i;
        }
    }
    at
}

/// Appends the signer's share of each lane of the group at place p that is not void.
fn shares_of_group(
    key: &HolderKey,
    request: &Request,
    label: &Digest,
    d_low: &[Vec<u32>],
    void: &[bool],
    p: usize,
    out: &mut Vec<Share>,
) {
    let me = key.me as u32;
    let group = request.groups[p];
    let each = width(request.signers.len());
    let mut streams = Vec::with_capacity(request.senders.len());
    for a in 0..request.senders.len() {
        let sender = request.senders[a];
        streams.push(masks(&key.helpers[sender as usize], sender, me, label, group, each));
    }
    let lw = lane_weights(&request.senders, void.len());
    for s in 0..void.len() {
        if !void[s] {
            let values = combine(&lw[s], &streams, 0, each);
            let signers = request.signers.clone();
            out.push(Share {
                label: *label,
                group,
                lane: s as u32,
                signers,
                d_low: d_low[s].clone(),
                values,
            });
        }
    }
    for a in 0..streams.len() {
        streams[a].zeroize();
    }
}

#[cfg(feature = "testing")]
impl Sender {
    /// A sender on parts that a test chooses, such as outputs that it deals itself.
    pub fn from_parts(
        public: &Public,
        key: HelperKey,
        kid: Digest,
        rid: Digest,
        shape: [usize; 3],
        groups: Vec<Ready>,
    ) -> Option<Sender> {
        Sender::new(public, key, kid, rid, shape, groups)
    }
}
