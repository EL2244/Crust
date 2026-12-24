//! Part A of key generation: seeds and pair keys (proofs/stateless-keygen.md, section 2, steps 1 to 6).
//!
//! Parties 0 to 3 hold the points 1 to 4, and set l is every party but l, so party i belongs to the three sets l other
//! than i. Each party draws from its purpose seed a contribution b to each of its sets, a part p for each peer and
//! one ML-KEM key for each peer. A dealer encapsulates to each peer's key and sends the contributions to the two sets
//! that it shares with that peer, and its part, under a pad from the shared key; it signs the hash of its table of
//! hashed contributions with the hashes of these items. A receiver tests what it opens against the table, and a false
//! item lets it complain by showing the seed of its own key, which anyone can judge. The seed of set l is the hash of
//! the contributions of the listed dealers in it, and the pair key of two parties is the hash of their two parts.
use super::wire::{Signatures, distinct, put_sigs, read_sigs};
use crate::Abort;
use crate::bytes::{Code, Reader};
use crate::code::same;
use crate::ext::{self, CT_LEN, EK_LEN, ID_SIG_LEN};
use crate::oracle::{Key, RULES, View, prf, view, view_at};
use crate::params::PARTIES;
use mldsa::Set;
use mldsa::listed::filled;
use zeroize::Zeroize;

/// Faulty parties that key generation bears.
pub const FAULTS: usize = 1;
/// Accepts of a list that make a certificate, and parties in a window: 2 f + 1.
pub const QUORUM: usize = 2 * FAULTS + 1;
/// Commits that open the key: Q = floor((N + f) / 2) + 1.
pub const COMMITS: usize = (PARTIES + FAULTS) / 2 + 1;
/// The most hellos of one peer that a party serves from its start on: draw numbers run from 0 to D - 1.
pub use crate::params::DRAWS;
/// Bytes of an item's masked body from a dealer: two contributions and a part.
pub const DEAL_BODY: usize = 3 * 32;
/// The longest task that a purpose names.
pub const TASK_CAP: usize = 1 << 12;

/// A purpose: the task, the identity keys of parties 0 to 3, who hold the points 1 to 4, with N = 4 and f = 1, and
/// the version of the rules. The callers approve it, and it serves once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Purpose {
    /// What the key is for.
    pub task: Vec<u8>,
    /// The identity public key of each party.
    pub identities: [Vec<u8>; 4],
    /// The version of the rules by which all messages, keys and key tags of this purpose are made.
    pub rules: u32,
}

impl Purpose {
    /// pi: G' of the task, N, f and the identity keys, under the version that the purpose names.
    pub fn digest(&self) -> View {
        let mut code = Code::new().string(&self.task).number(PARTIES as u32).number(FAULTS as u32);
        for i in 0..PARTIES {
            code = code.string(&self.identities[i]);
        }
        view_at(self.rules, b"purpose", &code.bytes)
    }

    /// Whether this code can serve the purpose: it names the version that the code follows, the task is short enough,
    /// and the identity keys have the length of an ML-DSA-65 public key, are not blank and are distinct, so that no
    /// signer speaks for two places.
    pub fn well_formed(&self) -> bool {
        let mut ok = self.rules == RULES && self.task.len() <= TASK_CAP;
        for i in 0..PARTIES {
            ok = ok && filled(Set::MlDsa65, &self.identities[i]);
            for j in 0..i {
                ok = ok && self.identities[i] != self.identities[j];
            }
        }
        ok
    }
}

/// A purpose seed: G' of the identity secret, pi, the draw number and 32 fresh bytes. So no seed serves two purposes
/// or two draws, whatever the fresh bytes are.
pub fn purpose_seed(identity_sk: &[u8], purpose: &View, draw: u8, fresh: &[u8; 32]) -> [u8; 64] {
    let room = Code::with_room(8 + identity_sk.len() + 64 + 4 + 32);
    let mut code = room.string(identity_sk).fixed(purpose).number(draw as u32).fixed(fresh);
    let out = view(b"purpose-seed", &code.bytes);
    code.bytes.zeroize();
    out
}

/// The key of F on a purpose seed.
fn own_key(sigma: &[u8; 64]) -> Key {
    let mut v = view(b"own", sigma);
    let mut k = [0u8; 32];
    k.copy_from_slice(&v[..32]);
    v.zeroize();
    k
}

/// 32 bytes of F(sigma; purpose, input).
fn own(sigma: &[u8; 64], purpose: &[u8], input: &[u8]) -> Key {
    let mut key = own_key(sigma);
    let mut out = [0u8; 32];
    prf(&key, purpose, input).squeeze(&mut out);
    key.zeroize();
    out
}

/// The seed of this party's ML-KEM key for a peer at a draw number.
pub fn kem_seed(sigma: &[u8; 64], peer: usize, draw: u8) -> [u8; 64] {
    let mut key = own_key(sigma);
    let mut out = [0u8; 64];
    prf(&key, b"kem", &Code::new().number(peer as u32).number(draw as u32).bytes).squeeze(&mut out);
    key.zeroize();
    out
}

/// The contribution b of this party to set l.
pub fn contribution(sigma: &[u8; 64], set: usize) -> Key {
    own(sigma, b"contribution", &Code::new().number(set as u32).bytes)
}

/// The part p of this party for a peer.
pub fn part(sigma: &[u8; 64], peer: usize) -> Key {
    own(sigma, b"part", &Code::new().number(peer as u32).bytes)
}

/// The coins of an encapsulation from this party to a peer's key. They read pi, the sender, the receiver and the
/// key's hash, so that a pair has one ciphertext for each hello, and a party that copies a peer's key into its own
/// hello meets another ciphertext.
fn coins(sigma: &[u8; 64], purpose: &View, from: usize, to: usize, key_hash: &View) -> Key {
    own(
        sigma,
        b"coins",
        &Code::new().fixed(purpose).number(from as u32).number(to as u32).fixed(key_hash).bytes,
    )
}

/// The cookie key of the signer, from the purpose seed and kd.
pub fn cookie_key(sigma: &[u8; 64], kd: &View) -> Key {
    own(sigma, b"cookie", kd)
}

/// G' of an encapsulation key, by which an item names its receiver's key.
pub fn key_hash(ek: &[u8]) -> View {
    view(b"kem-key", ek)
}

/// What an identity signature covers: pi, the signer, a kind and a body.
pub fn statement(purpose: &View, signer: usize, kind: &[u8], body: &[u8]) -> View {
    view(b"signed", &Code::new().fixed(purpose).number(signer as u32).string(kind).string(body).bytes)
}

/// The signer's signature on a statement, or Abort::Key unless it verifies under the identity key that the purpose
/// names for this signer and passes the other tests of [ext::sign].
pub fn sign(
    sk: &[u8],
    ids: &[Vec<u8>; 4],
    purpose: &View,
    signer: usize,
    kind: &[u8],
    body: &[u8],
) -> Result<Vec<u8>, Abort> {
    if signer >= PARTIES {
        return Err(Abort::Key);
    }
    match ext::sign(sk, &ids[signer], &statement(purpose, signer, kind, body)) {
        Some(sig) => Ok(sig),
        None => Err(Abort::Key),
    }
}

/// Whether a signature of party signer on a statement verifies under the identity key that the purpose names.
pub fn signed(
    ids: &[Vec<u8>; 4],
    purpose: &View,
    signer: usize,
    kind: &[u8],
    body: &[u8],
    sig: &[u8],
) -> bool {
    signer < PARTIES && ext::verify(&ids[signer], &statement(purpose, signer, kind, body), sig)
}

/// Whether at least count distinct parties signed a statement of this kind on the body.
pub fn enough(
    ids: &[Vec<u8>; 4],
    purpose: &View,
    sigs: &Signatures,
    kind: &[u8],
    body: &[u8],
    count: usize,
) -> bool {
    if !distinct(sigs) {
        return false;
    }
    let mut good = 0;
    for k in 0..sigs.len() {
        if signed(ids, purpose, sigs[k].0, kind, body, &sigs[k].1) {
            good += 1;
        }
    }
    good >= count
}

/// A certificate of a list: 2 f + 1 accepts of Lambda, and the signature of a coordinator that the callers named.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    /// Accepts of Lambda.
    pub accepts: Signatures,
    /// The coordinator's identity public key.
    pub key: Vec<u8>,
    /// Its signature on Lambda.
    pub sig: Vec<u8>,
}

impl Certificate {
    /// What a coordinator signs: its name and Lambda, under the number 4, which no party bears.
    fn statement(purpose: &View, key: &[u8], lambda: &View) -> View {
        let body = Code::new().fixed(&ext::identity_hash(key)).fixed(lambda);
        statement(purpose, PARTIES, b"certificate", &body.bytes)
    }

    /// The certificate of a coordinator with this key pair, or Abort::Key if its signature fails a test of [ext::sign].
    pub fn make(
        purpose: &View,
        lambda: &View,
        accepts: Signatures,
        key: &[u8],
        secret: &[u8],
    ) -> Result<Certificate, Abort> {
        match ext::sign(secret, key, &Certificate::statement(purpose, key, lambda)) {
            Some(sig) => Ok(Certificate { accepts, key: key.to_vec(), sig }),
            None => Err(Abort::Key),
        }
    }

    /// Whether 2 f + 1 distinct parties accepted Lambda, and a named coordinator signed it. A coordinator's name is
    /// the hash of its key ([ext::identity_hash]).
    pub fn valid(&self, ids: &[Vec<u8>; 4], purpose: &View, named: &[View], lambda: &View) -> bool {
        named.contains(&ext::identity_hash(&self.key))
            && ext::verify(&self.key, &Certificate::statement(purpose, &self.key, lambda), &self.sig)
            && enough(ids, purpose, &self.accepts, b"accept", lambda, QUORUM)
    }

    /// The certificate as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        put_sigs(&self.accepts, out);
        out.extend_from_slice(&self.key);
        out.extend_from_slice(&self.sig);
    }

    /// Reads a certificate.
    pub fn read(r: &mut Reader) -> Result<Certificate, Abort> {
        let accepts = read_sigs(r)?;
        let key = r.take(ext::ID_PK_LEN)?.to_vec();
        Ok(Certificate { accepts, key, sig: read_sig(r)? })
    }
}

/// Reads an identity signature.
pub fn read_sig(r: &mut Reader) -> Result<Vec<u8>, Abort> {
    Ok(r.take(ID_SIG_LEN)?.to_vec())
}

/// Reads an encapsulation key.
fn read_ek(r: &mut Reader) -> Result<Vec<u8>, Abort> {
    Ok(r.take(EK_LEN)?.to_vec())
}

/// Reads a party's number below 4.
pub fn read_party(r: &mut Reader) -> Result<usize, Abort> {
    let x = r.byte()? as usize;
    if x >= PARTIES {
        return Err(Abort::Malformed);
    }
    Ok(x)
}

/// A hello: one ML-KEM key for each peer, with a draw number, signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hello {
    /// The sender.
    pub from: usize,
    /// The draw number, below [DRAWS].
    pub draw: u8,
    /// The key for each peer; the sender's own place is empty.
    pub keys: [Vec<u8>; 4],
    /// The sender's signature.
    pub sig: Vec<u8>,
}

impl Hello {
    /// The signed body: the draw number and the keys in order of peer.
    fn body(draw: u8, keys: &[Vec<u8>; 4], from: usize) -> Vec<u8> {
        let mut out = vec![draw];
        for i in 0..PARTIES {
            if i != from {
                out.extend_from_slice(&keys[i]);
            }
        }
        out
    }

    /// This party's hello at a draw number.
    pub fn make(
        me: usize,
        draw: u8,
        sigma: &[u8; 64],
        sk: &[u8],
        ids: &[Vec<u8>; 4],
        purpose: &View,
    ) -> Result<Hello, Abort> {
        let mut keys = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for i in 0..PARTIES {
            if i != me {
                let mut seed = kem_seed(sigma, i, draw);
                keys[i] = ext::kem_public(&seed);
                seed.zeroize();
            }
        }
        let sig = sign(sk, ids, purpose, me, b"hello", &Hello::body(draw, &keys, me))?;
        Ok(Hello { from: me, draw, keys, sig })
    }

    /// Whether the draw number is in bounds, each key passes the check of FIPS 203 (section 7.2) and is not blank,
    /// and the sender's signature verifies. A party serves only valid hellos, so no dealing misses a key that fails.
    pub fn valid(&self, ids: &[Vec<u8>; 4], purpose: &View) -> bool {
        let mut keys = self.from < PARTIES;
        for i in 0..PARTIES {
            keys = keys && (i == self.from || ext::kem_valid(&self.keys[i]));
        }
        keys && self.draw < DRAWS
            && signed(
                ids,
                purpose,
                self.from,
                b"hello",
                &Hello::body(self.draw, &self.keys, self.from),
                &self.sig,
            )
    }

    /// The hello as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.from as u8);
        out.extend_from_slice(&Hello::body(self.draw, &self.keys, self.from));
        out.extend_from_slice(&self.sig);
    }

    /// Reads a hello.
    pub fn read(r: &mut Reader) -> Result<Hello, Abort> {
        let from = read_party(r)?;
        let draw = r.byte()?;
        let keys = Hello::read_keys(r, from)?;
        Ok(Hello { from, draw, keys, sig: read_sig(r)? })
    }

    /// Reads the keys for the sender's peers.
    fn read_keys(r: &mut Reader, from: usize) -> Result<[Vec<u8>; 4], Abort> {
        let mut keys = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for i in 0..PARTIES {
            if i != from {
                keys[i] = read_ek(r)?;
            }
        }
        Ok(keys)
    }

    /// G' of the values that the hello signs, by which a dealer counts the hellos that it served. A second signature
    /// on the same values counts once.
    pub fn digest(&self) -> View {
        view(b"hello", &Hello::body(self.draw, &self.keys, self.from))
    }
}

/// The entry of set l in dealer i's table: G'(pi, i, l, b).
pub fn entry(purpose: &View, dealer: usize, set: usize, b: &Key) -> View {
    let mut code = Code::new().fixed(purpose).number(dealer as u32).number(set as u32).fixed(b);
    let out = view(b"table-entry", &code.bytes);
    code.bytes.zeroize();
    out
}

/// A dealer's table from its purpose seed: the entry of each set l other than the dealer, zeros at its own place.
pub fn table(purpose: &View, me: usize, sigma: &[u8; 64]) -> [View; 4] {
    let mut t = [[0u8; 64]; 4];
    for l in 0..PARTIES {
        if l != me {
            let mut b = contribution(sigma, l);
            t[l] = entry(purpose, me, l, &b);
            b.zeroize();
        }
    }
    t
}

/// G(T_i), the hash of a dealer's table.
pub fn table_digest(purpose: &View, dealer: usize, t: &[View; 4]) -> View {
    let mut code = Code::new().fixed(purpose).number(dealer as u32);
    for l in 0..PARTIES {
        if l != dealer {
            code = code.fixed(&t[l]);
        }
    }
    view(b"table", &code.bytes)
}

/// An item: its receiver, the hash of the receiver's key, a ciphertext and the masked bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    /// The receiver.
    pub to: usize,
    /// G' of the encapsulation key that the item is for.
    pub key_hash: View,
    /// The ML-KEM ciphertext.
    pub ct: Vec<u8>,
    /// The bytes under the pad.
    pub masked: Vec<u8>,
}

/// A bound above the longest masked body of an item: a forward holds up to three contributions for each of two sets.
const MASKED_CAP: usize = 8 * 32;

impl Item {
    /// G' of the item, which the sender signs.
    pub fn digest(&self) -> View {
        let code =
            Code::new().number(self.to as u32).fixed(&self.key_hash).fixed(&self.ct).string(&self.masked);
        view(b"item", &code.bytes)
    }

    /// The item as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.to as u8);
        out.extend_from_slice(&self.key_hash);
        out.extend_from_slice(&self.ct);
        crate::link::put_string(out, &self.masked);
    }

    /// Reads an item.
    pub fn read(r: &mut Reader) -> Result<Item, Abort> {
        let to = read_party(r)?;
        let key_hash = r.view()?;
        let ct = r.take(CT_LEN)?.to_vec();
        let masked = r.string(MASKED_CAP)?.to_vec();
        Ok(Item { to, key_hash, ct, masked })
    }
}

/// What the pad of an item reads beside its kind: pi, the sender, the receiver, the hash of the receiver's key and the
/// context that fixes the bytes (the dealer's table digest, or Lambda for a forward), so that no two items share a pad.
fn pad_input(purpose: &View, from: usize, to: usize, key_hash: &View, context: &View) -> Vec<u8> {
    Code::new().fixed(purpose).number(from as u32).number(to as u32).fixed(key_hash).fixed(context).bytes
}

/// The pad of an item's body under the shared key, for a kind and what pad_input codes.
fn pad(shared: &Key, kind: &[u8], input: &[u8], n: usize) -> Vec<u8> {
    let mut out = vec![0u8; n];
    prf(shared, kind, input).squeeze(&mut out);
    out
}

/// body XOR pad, in place.
fn mask(body: &mut [u8], pad: &[u8]) {
    for i in 0..body.len() {
        body[i] ^= pad[i];
    }
}

/// Where an item goes: pi, its sender and its receiver, which its coins and its pad read.
pub struct Route {
    /// pi.
    pub purpose: View,
    /// The sender.
    pub from: usize,
    /// The receiver.
    pub to: usize,
}

/// An item from the route's sender to a peer's key: the ciphertext under coins from the purpose seed, and the body
/// under the pad. None if the key fails the checks of ML-KEM.
fn make_item(
    sigma: &[u8; 64],
    route: &Route,
    ek: &[u8],
    kind: &[u8],
    context: &View,
    body: &[u8],
) -> Option<Item> {
    let key_hash = key_hash(ek);
    let mut c = coins(sigma, &route.purpose, route.from, route.to, &key_hash);
    let made = ext::encapsulate(ek, &c);
    c.zeroize();
    match made {
        Some((ct, mut shared)) => {
            let mut masked = body.to_vec();
            let input = pad_input(&route.purpose, route.from, route.to, &key_hash, context);
            let mut p = pad(&shared, kind, &input, body.len());
            mask(&mut masked, &p);
            p.zeroize();
            shared.zeroize();
            Some(Item { to: route.to, key_hash, ct, masked })
        }
        None => None,
    }
}

/// The body of an item from a sender under a decapsulation key's seed, or None for a ciphertext of another length.
fn open_item(
    seed: &[u8; 64],
    item: &Item,
    kind: &[u8],
    purpose: &View,
    from: usize,
    context: &View,
) -> Option<Vec<u8>> {
    match ext::decapsulate(seed, &item.ct) {
        Some(mut shared) => {
            let mut body = item.masked.clone();
            let input = pad_input(purpose, from, item.to, &item.key_hash, context);
            let mut p = pad(&shared, kind, &input, body.len());
            mask(&mut body, &p);
            p.zeroize();
            shared.zeroize();
            Some(body)
        }
        None => None,
    }
}

/// What a dealer signs, and what a list names: its draw number, its table and the hashes of its items, in order of
/// receiver.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    /// The dealer.
    pub from: usize,
    /// The dealer's draw number, so that a receiver keeps the part of its newest purpose seed.
    pub draw: u8,
    /// The table; the dealer's own place is zeros.
    pub table: [View; 4],
    /// The hashes of the items, one for each receiver, in order of receiver.
    pub hashes: Vec<View>,
    /// The dealer's signature on G(T) and the hashes.
    pub sig: Vec<u8>,
}

impl Header {
    /// The signed body: the draw number, G(T) and the hashes.
    fn body(&self, purpose: &View) -> Vec<u8> {
        let mut code =
            Code::new().number(self.draw as u32).fixed(&table_digest(purpose, self.from, &self.table));
        for k in 0..self.hashes.len() {
            code = code.fixed(&self.hashes[k]);
        }
        code.bytes
    }

    /// Whether the dealer's signature verifies, its draw number is in bounds, its own place in the table is zeros and
    /// it names at most three items.
    pub fn valid(&self, ids: &[Vec<u8>; 4], purpose: &View) -> bool {
        self.from < PARTIES
            && self.draw < DRAWS
            && self.table[self.from] == [0u8; 64]
            && self.hashes.len() < PARTIES
            && signed(ids, purpose, self.from, b"deal", &self.body(purpose), &self.sig)
    }

    /// Whether the header names an item's hash.
    pub fn names(&self, item: &View) -> bool {
        let mut found = false;
        for k in 0..self.hashes.len() {
            found = found || self.hashes[k] == *item;
        }
        found
    }

    /// The header as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.from as u8);
        out.push(self.draw);
        for l in 0..PARTIES {
            if l != self.from {
                out.extend_from_slice(&self.table[l]);
            }
        }
        out.push(self.hashes.len() as u8);
        for k in 0..self.hashes.len() {
            out.extend_from_slice(&self.hashes[k]);
        }
        out.extend_from_slice(&self.sig);
    }

    /// Reads a header.
    pub fn read(r: &mut Reader) -> Result<Header, Abort> {
        let from = read_party(r)?;
        let draw = r.byte()?;
        let table = Header::read_table(r, from)?;
        let hashes = Header::read_hashes(r)?;
        Ok(Header { from, draw, table, hashes, sig: read_sig(r)? })
    }

    /// Reads the table of a dealer.
    fn read_table(r: &mut Reader, from: usize) -> Result<[View; 4], Abort> {
        let mut table = [[0u8; 64]; 4];
        for l in 0..PARTIES {
            if l != from {
                table[l] = r.view()?;
            }
        }
        Ok(table)
    }

    /// Reads at most three hashes of items.
    fn read_hashes(r: &mut Reader) -> Result<Vec<View>, Abort> {
        let count = r.byte()? as usize;
        if count >= PARTIES {
            return Err(Abort::Malformed);
        }
        let mut hashes = Vec::with_capacity(count);
        for _ in 0..count {
            hashes.push(r.view()?);
        }
        Ok(hashes)
    }
}

/// A dealing: the signed header and the items it names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dealing {
    /// The header.
    pub header: Header,
    /// The items, in order of receiver.
    pub items: Vec<Item>,
}

/// The body of a dealer's item to peer j: its contributions to the sets other than itself and j, in order of set,
/// then its part for j.
fn deal_body(sigma: &[u8; 64], me: usize, peer: usize) -> Vec<u8> {
    let mut body = Vec::with_capacity(DEAL_BODY);
    for l in 0..PARTIES {
        if l != me && l != peer {
            let mut b = contribution(sigma, l);
            body.extend_from_slice(&b);
            b.zeroize();
        }
    }
    let mut p = part(sigma, peer);
    body.extend_from_slice(&p);
    p.zeroize();
    body
}

impl Dealing {
    /// Deals to each hello in the list: for each peer with a hello, an item to its key for this dealer. A hello of the
    /// dealer itself, one whose key fails the checks of ML-KEM, and a peer's hello beyond the first in the list are
    /// passed over. The caller has checked the hellos.
    pub fn make(
        me: usize,
        draw: u8,
        sigma: &[u8; 64],
        sk: &[u8],
        ids: &[Vec<u8>; 4],
        purpose: &View,
        hellos: &[Hello],
    ) -> Result<Dealing, Abort> {
        let t = table(purpose, me, sigma);
        let context = table_digest(purpose, me, &t);
        let mut items = Vec::new();
        let mut done = [false; 4];
        for j in 0..PARTIES {
            for k in 0..hellos.len() {
                let h = &hellos[k];
                if h.from == j && j != me && !done[j] {
                    done[j] = true;
                    let mut body = deal_body(sigma, me, j);
                    let route = Route { purpose: *purpose, from: me, to: j };
                    let made = make_item(sigma, &route, &h.keys[me], b"deal", &context, &body);
                    body.zeroize();
                    if let Some(item) = made {
                        items.push(item);
                    }
                }
            }
        }
        let mut header = Header { from: me, draw, table: t, hashes: Vec::new(), sig: Vec::new() };
        for k in 0..items.len() {
            header.hashes.push(items[k].digest());
        }
        header.sig = sign(sk, ids, purpose, me, b"deal", &header.body(purpose))?;
        Ok(Dealing { header, items })
    }

    /// Hashes the items again and signs the header anew, after a change of the items.
    pub fn resign(&mut self, sk: &[u8], ids: &[Vec<u8>; 4], purpose: &View) -> Result<(), Abort> {
        self.header.hashes = Vec::new();
        for k in 0..self.items.len() {
            self.header.hashes.push(self.items[k].digest());
        }
        self.header.sig = sign(sk, ids, purpose, self.header.from, b"deal", &self.header.body(purpose))?;
        Ok(())
    }

    /// The dealing as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        self.header.put(out);
        out.push(self.items.len() as u8);
        for k in 0..self.items.len() {
            self.items[k].put(out);
        }
    }

    /// Reads a dealing.
    pub fn read(r: &mut Reader) -> Result<Dealing, Abort> {
        let header = Header::read(r)?;
        let count = r.byte()? as usize;
        if count >= PARTIES {
            return Err(Abort::Malformed);
        }
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(Item::read(r)?);
        }
        Ok(Dealing { header, items })
    }

    /// The place of the item for a receiver.
    pub fn item_for(&self, to: usize) -> Option<usize> {
        let mut at = None;
        for k in 0..self.items.len() {
            if self.items[k].to == to && at.is_none() {
                at = Some(k);
            }
        }
        at
    }
}

/// The listed dealers, in increasing order, each with the header whose table the list names.
pub type Listed = Vec<Header>;

/// Whether a list names at least f + 1 distinct dealers in increasing order, each with a valid header.
pub fn list_valid(ids: &[Vec<u8>; 4], purpose: &View, list: &Listed) -> bool {
    let mut ok = list.len() > FAULTS && list.len() <= PARTIES;
    for k in 0..list.len() {
        ok = ok && list[k].valid(ids, purpose);
        if k > 0 {
            ok = ok && list[k - 1].from < list[k].from;
        }
    }
    ok
}

/// Lambda: G' of pi and the listed dealers' tables.
pub fn list_digest(purpose: &View, list: &Listed) -> View {
    let mut code = Code::new().fixed(purpose).number(list.len() as u32);
    for k in 0..list.len() {
        code = code.number(list[k].from as u32).fixed(&table_digest(purpose, list[k].from, &list[k].table));
    }
    view(b"list", &code.bytes)
}

/// Whether a party is listed, and at which place.
pub fn listed_at(list: &Listed, party: usize) -> Option<usize> {
    let mut at = None;
    for k in 0..list.len() {
        if list[k].from == party {
            at = Some(k);
        }
    }
    at
}

/// Whether a header has the table that the list names for its dealer.
pub fn under(list: &Listed, header: &Header) -> bool {
    match listed_at(list, header.from) {
        Some(at) => list[at].table == header.table,
        None => false,
    }
}

/// Contributions that a party holds: b[i][l] of dealer i to set l, with a flag for each.
#[derive(Clone, Default)]
pub struct Bytes {
    /// The contributions.
    pub b: [[Key; 4]; 4],
    /// Which are held.
    pub held: [[bool; 4]; 4],
}

impl Drop for Bytes {
    fn drop(&mut self) {
        self.b.zeroize();
    }
}

impl Bytes {
    /// Records a contribution.
    pub fn put(&mut self, dealer: usize, set: usize, b: &Key) {
        self.b[dealer][set] = *b;
        self.held[dealer][set] = true;
    }
}

/// The contributions of a list that a party must hold: for each listed dealer i and each set l that holds both i and
/// the party, the pair (i, l).
pub fn needed(list: &Listed, me: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for k in 0..list.len() {
        let i = list[k].from;
        for l in 0..PARTIES {
            if l != i && l != me {
                out.push((i, l));
            }
        }
    }
    out
}

/// The contributions of a list that a holder forwards to a receiver, in order: for each set l that holds both, and
/// each listed dealer in it, b of that dealer to l.
pub fn shared(list: &Listed, holder: usize, receiver: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for l in 0..PARTIES {
        if l != holder && l != receiver {
            for k in 0..list.len() {
                if list[k].from != l {
                    out.push((list[k].from, l));
                }
            }
        }
    }
    out
}

/// A complaint: the receiver shows an item that its sender signed for it, under the context that the sender signed,
/// and the seed of the key that the item names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Complaint {
    /// The party that complains.
    pub by: usize,
    /// The accused dealer or holder.
    pub accused: usize,
    /// For a dealing, its header; for a forward, none.
    pub header: Option<Header>,
    /// For a forward, the holder's signature, which names the list.
    pub forward: Option<Vec<u8>>,
    /// The item.
    pub item: Item,
    /// The seed of the complaining party's key for the accused.
    pub seed: [u8; 64],
}

impl Drop for Complaint {
    fn drop(&mut self) {
        self.seed.zeroize();
    }
}

/// What a receiver finds in an item.
pub enum Opened {
    /// The item is not signed for this party's present key, and is passed over.
    Ignored,
    /// The body, which matches what the sender signed.
    Good(Vec<u8>),
    /// A signed item whose bytes miss the hashes: the receiver complains.
    False,
}

/// The contributions and part in a dealer's item, or a verdict. Party me at draw number draw reads the item from
/// the header's dealer.
pub fn open_deal(
    me: usize,
    draw: u8,
    sigma: &[u8; 64],
    purpose: &View,
    ids: &[Vec<u8>; 4],
    header: &Header,
    item: &Item,
) -> Opened {
    match open_body(me, draw, sigma, purpose, ids, header, item) {
        Opened::Good(body) => match_deal(purpose, header, me, body),
        other => other,
    }
}

/// The body of a dealer's item in the clear, before any test against a table: Opened::Ignored if the item is not
/// signed by its dealer for this party under the party's present key for that dealer.
pub fn open_body(
    me: usize,
    draw: u8,
    sigma: &[u8; 64],
    purpose: &View,
    ids: &[Vec<u8>; 4],
    header: &Header,
    item: &Item,
) -> Opened {
    let i = header.from;
    if i == me || !header.valid(ids, purpose) || !header.names(&item.digest()) || item.to != me {
        return Opened::Ignored;
    }
    let mut seed = kem_seed(sigma, i, draw);
    if item.key_hash != key_hash(&ext::kem_public(&seed)) {
        seed.zeroize();
        return Opened::Ignored;
    }
    let context = table_digest(purpose, i, &header.table);
    let body = open_item(&seed, item, b"deal", purpose, i, &context);
    seed.zeroize();
    match body {
        Some(body) => Opened::Good(body),
        None => Opened::Ignored,
    }
}

/// Tests a dealer's body against its table.
fn match_deal(purpose: &View, header: &Header, me: usize, mut body: Vec<u8>) -> Opened {
    if body.len() != DEAL_BODY {
        body.zeroize();
        return Opened::False;
    }
    let i = header.from;
    let mut at = 0;
    let mut ok = true;
    for l in 0..PARTIES {
        if l != i && l != me {
            let mut b = [0u8; 32];
            b.copy_from_slice(&body[at..at + 32]);
            ok = ok && same(&entry(purpose, i, l, &b), &header.table[l]);
            b.zeroize();
            at += 32;
        }
    }
    if ok {
        Opened::Good(body)
    } else {
        body.zeroize();
        Opened::False
    }
}

/// A forward: a holder's item to a receiver with the contributions of a list for the sets that they share, signed
/// with the list's digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forward {
    /// The holder.
    pub from: usize,
    /// Lambda.
    pub list: View,
    /// The item.
    pub item: Item,
    /// The holder's signature on Lambda and the item's hash.
    pub sig: Vec<u8>,
}

impl Forward {
    /// The signed body.
    fn body(list: &View, item: &View) -> Vec<u8> {
        Code::new().fixed(list).fixed(item).bytes
    }

    /// Whether the holder's signature verifies.
    pub fn valid(&self, ids: &[Vec<u8>; 4], purpose: &View) -> bool {
        signed(
            ids,
            purpose,
            self.from,
            b"forward",
            &Forward::body(&self.list, &self.item.digest()),
            &self.sig,
        )
    }

    /// Signs the forward anew, after a change of its item.
    pub fn resign(&mut self, sk: &[u8], ids: &[Vec<u8>; 4], purpose: &View) -> Result<(), Abort> {
        self.sig =
            sign(sk, ids, purpose, self.from, b"forward", &Forward::body(&self.list, &self.item.digest()))?;
        Ok(())
    }

    /// The forward as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.from as u8);
        out.extend_from_slice(&self.list);
        self.item.put(out);
        out.extend_from_slice(&self.sig);
    }

    /// Reads a forward.
    pub fn read(r: &mut Reader) -> Result<Forward, Abort> {
        let from = read_party(r)?;
        let list = r.view()?;
        let item = Item::read(r)?;
        Ok(Forward { from, list, item, sig: read_sig(r)? })
    }
}

/// A holder's forward to the receiver of a hello, from the contributions that it holds. None if it lacks one, or the
/// receiver's key fails the checks of ML-KEM.
pub fn make_forward(
    me: usize,
    sigma: &[u8; 64],
    sk: &[u8],
    ids: &[Vec<u8>; 4],
    purpose: &View,
    list: &Listed,
    held: &Bytes,
    hello: &Hello,
) -> Result<Option<Forward>, Abort> {
    let j = hello.from;
    if j == me {
        return Ok(None);
    }
    let keys = shared(list, me, j);
    let mut body = Vec::with_capacity(32 * keys.len());
    let mut ok = true;
    for k in 0..keys.len() {
        let (i, l) = keys[k];
        ok = ok && held.held[i][l];
        body.extend_from_slice(&held.b[i][l]);
    }
    let lambda = list_digest(purpose, list);
    let route = Route { purpose: *purpose, from: me, to: j };
    let made = make_item(sigma, &route, &hello.keys[me], b"forward", &lambda, &body);
    body.zeroize();
    match made {
        Some(item) if ok => {
            let sig = sign(sk, ids, purpose, me, b"forward", &Forward::body(&lambda, &item.digest()))?;
            Ok(Some(Forward { from: me, list: lambda, item, sig }))
        }
        _ => Ok(None),
    }
}

/// The contributions in a forward, or a verdict, for party me at draw number draw under a list.
pub fn open_forward(
    me: usize,
    draw: u8,
    sigma: &[u8; 64],
    purpose: &View,
    ids: &[Vec<u8>; 4],
    list: &Listed,
    fwd: &Forward,
) -> Opened {
    let l = fwd.from;
    let lambda = list_digest(purpose, list);
    if l >= PARTIES || l == me || fwd.list != lambda || fwd.item.to != me || !fwd.valid(ids, purpose) {
        return Opened::Ignored;
    }
    let mut seed = kem_seed(sigma, l, draw);
    if fwd.item.key_hash != key_hash(&ext::kem_public(&seed)) {
        seed.zeroize();
        return Opened::Ignored;
    }
    let body = open_item(&seed, &fwd.item, b"forward", purpose, l, &lambda);
    seed.zeroize();
    match body {
        Some(body) => match_forward(purpose, list, l, me, body),
        None => Opened::Ignored,
    }
}

/// Tests a forwarded body against the listed tables.
fn match_forward(purpose: &View, list: &Listed, holder: usize, me: usize, mut body: Vec<u8>) -> Opened {
    let keys = shared(list, holder, me);
    if body.len() != 32 * keys.len() {
        body.zeroize();
        return Opened::False;
    }
    let mut ok = true;
    for k in 0..keys.len() {
        let (i, l) = keys[k];
        let mut b = [0u8; 32];
        b.copy_from_slice(&body[32 * k..32 * k + 32]);
        match listed_at(list, i) {
            Some(at) => ok = ok && same(&entry(purpose, i, l, &b), &list[at].table[l]),
            None => ok = false,
        }
        b.zeroize();
    }
    if ok {
        Opened::Good(body)
    } else {
        body.zeroize();
        Opened::False
    }
}

/// Judges a complaint on a list, as anyone can from public values and the complaining party's hello: whether it
/// proves the accused false. It does if the accused signed the item for the key that the shown seed gives, the item is
/// a deal under the listed table or a forward that names the list, and it misses its hashes. Any other complaint
/// proves nothing, about either party: it bears no signature, so anyone can write one in an honest name.
pub fn judge(purpose: &View, ids: &[Vec<u8>; 4], hello: &Hello, list: &Listed, c: &Complaint) -> bool {
    let (j, i) = (c.by, c.accused);
    let shown = i < PARTIES && j < PARTIES && i != j && hello.from == j && hello.valid(ids, purpose);
    if !shown
        || ext::kem_public(&c.seed) != hello.keys[i]
        || c.item.to != j
        || c.item.key_hash != key_hash(&hello.keys[i])
        || !list_valid(ids, purpose, list)
    {
        return false;
    }
    let verdict = match (&c.header, &c.forward) {
        (Some(h), None) => judge_deal(purpose, ids, list, h, i, j, c),
        (None, Some(sig)) => judge_forward(purpose, ids, list, sig, i, j, c),
        _ => Opened::Ignored,
    };
    matches!(verdict, Opened::False)
}

/// The verdict on a dealt item of a complaint, which counts only under the listed table.
fn judge_deal(
    purpose: &View,
    ids: &[Vec<u8>; 4],
    list: &Listed,
    h: &Header,
    i: usize,
    j: usize,
    c: &Complaint,
) -> Opened {
    if !(h.from == i && under(list, h) && h.valid(ids, purpose) && h.names(&c.item.digest())) {
        return Opened::Ignored;
    }
    match open_item(&c.seed, &c.item, b"deal", purpose, i, &table_digest(purpose, i, &h.table)) {
        Some(body) => match_deal(purpose, h, j, body),
        None => Opened::False,
    }
}

/// The verdict on a forwarded item of a complaint, which counts only if its signature names this list.
fn judge_forward(
    purpose: &View,
    ids: &[Vec<u8>; 4],
    list: &Listed,
    sig: &[u8],
    holder: usize,
    me: usize,
    c: &Complaint,
) -> Opened {
    let lambda = list_digest(purpose, list);
    let fwd = Forward { from: holder, list: lambda, item: c.item.clone(), sig: sig.to_vec() };
    if !fwd.valid(ids, purpose) {
        return Opened::Ignored;
    }
    match open_item(&c.seed, &c.item, b"forward", purpose, holder, &lambda) {
        Some(body) => match_forward(purpose, list, holder, me, body),
        None => Opened::False,
    }
}

impl Complaint {
    /// The complaint as bytes.
    pub fn put(&self, out: &mut Vec<u8>) {
        out.push(self.by as u8);
        out.push(self.accused as u8);
        match (&self.header, &self.forward) {
            (Some(h), _) => {
                out.push(0);
                h.put(out);
            }
            (None, Some(sig)) => {
                out.push(1);
                out.extend_from_slice(sig);
            }
            (None, None) => out.push(2),
        }
        self.item.put(out);
        out.extend_from_slice(&self.seed);
    }

    /// Reads a complaint.
    pub fn read(r: &mut Reader) -> Result<Complaint, Abort> {
        let by = read_party(r)?;
        let accused = read_party(r)?;
        let (header, forward) = match r.byte()? {
            0 => (Some(Header::read(r)?), None),
            1 => (None, Some(read_sig(r)?)),
            _ => return Err(Abort::Malformed),
        };
        let item = Item::read(r)?;
        let mut seed = [0u8; 64];
        seed.copy_from_slice(r.take(64)?);
        Ok(Complaint { by, accused, header, forward, item, seed })
    }
}

/// A list as bytes: the count, then each header.
pub fn put_list(list: &Listed, out: &mut Vec<u8>) {
    out.push(list.len() as u8);
    for k in 0..list.len() {
        list[k].put(out);
    }
}

/// Reads a list of at most four headers.
pub fn read_list(r: &mut Reader) -> Result<Listed, Abort> {
    let count = r.byte()? as usize;
    if count > PARTIES {
        return Err(Abort::Malformed);
    }
    let mut list = Vec::with_capacity(count);
    for _ in 0..count {
        list.push(Header::read(r)?);
    }
    Ok(list)
}

/// A peer's part p for this party, with the draw number under which the peer dealt it.
#[derive(Clone, Copy, Default)]
pub struct Part {
    /// The dealer's draw number.
    pub draw: u8,
    /// The part.
    pub p: Key,
}

impl zeroize::DefaultIsZeroes for Part {}

/// Keeps a peer's part if the party holds none of it, or only one of a lower draw: the first part of the highest
/// draw stays, so that a replay of an old item cannot undo a repair. True if the part was kept.
pub fn keep_part(parts: &mut [Option<Part>; 4], peer: usize, new: &Part) -> bool {
    let newer = match &parts[peer] {
        Some(old) => old.draw < new.draw,
        None => true,
    };
    if newer {
        parts[peer] = Some(*new);
    }
    newer
}

/// What a party finds in a list, its items and its forwards: what it holds, the first false item, and what it lacks.
/// A party that complains still keeps the parts of its other items.
pub struct Gathered {
    /// What it holds of the list, with the parts of the items it read.
    pub held: Box<Held>,
    /// A complaint on the first signed item whose bytes miss the hashes.
    pub complaint: Option<Box<Complaint>>,
    /// The contributions that it lacks, as (dealer, set).
    pub missing: Vec<(usize, usize)>,
}

impl Gathered {
    /// Whether the party holds all its contributions of the list and found no false item.
    pub fn ready(&self) -> bool {
        self.complaint.is_none() && self.missing.is_empty()
    }
}

/// What a party holds of a list.
pub struct Held {
    /// Lambda.
    pub list: View,
    /// Its contributions of the list.
    pub bytes: Bytes,
    /// The part p of each peer for this party, with its draw, from the items read.
    pub parts: [Option<Part>; 4],
}

impl Drop for Held {
    fn drop(&mut self) {
        self.parts.zeroize();
    }
}

/// The secrets of one party in part A.
pub struct Own<'a> {
    /// The party.
    pub me: usize,
    /// Its draw number.
    pub draw: u8,
    /// Its purpose seed.
    pub sigma: &'a [u8; 64],
    /// pi.
    pub purpose: &'a View,
    /// The identity keys.
    pub ids: &'a [Vec<u8>; 4],
}

/// Step 4: reads the items from dealers and the forwards under a valid list, beside contributions that the party
/// held before (each tested again against the listed table), and gives the contributions and parts that it holds, a
/// complaint on the first false item, and what it lacks.
pub fn gather(
    own: &Own,
    list: &Listed,
    deals: &[(Header, Item)],
    fwds: &[Forward],
    prior: &[Bytes],
) -> Gathered {
    let (me, draw, sigma, purpose, ids) = (own.me, own.draw, own.sigma, own.purpose, own.ids);
    let mut held = Held { list: list_digest(purpose, list), bytes: Bytes::default(), parts: [None; 4] };
    take_own(sigma, purpose, list, me, &mut held.bytes);
    take_priors(purpose, list, me, prior, &mut held.bytes);
    let complaint = take_deals(me, draw, sigma, purpose, ids, list, deals, &mut held);
    let complaint = take_forwards(me, draw, sigma, purpose, ids, list, fwds, &mut held, complaint);
    let missing = lacking(list, me, &held.bytes);
    Gathered { held: Box::new(held), complaint: boxed(complaint), missing }
}

/// A complaint, if any, moved to the heap.
fn boxed(complaint: Option<Complaint>) -> Option<Box<Complaint>> {
    match complaint {
        Some(c) => Some(Box::new(c)),
        None => None,
    }
}

/// Takes the party's own contributions that match its listed table.
fn take_own(sigma: &[u8; 64], purpose: &View, list: &Listed, me: usize, held: &mut Bytes) {
    if let Some(at) = listed_at(list, me) {
        for l in 0..PARTIES {
            if l != me {
                take_contribution(sigma, purpose, &list[at], me, l, held);
            }
        }
    }
}

/// Takes the party's own contribution to set l if it matches the table of its header.
fn take_contribution(
    sigma: &[u8; 64],
    purpose: &View,
    header: &Header,
    me: usize,
    l: usize,
    held: &mut Bytes,
) {
    let mut b = contribution(sigma, l);
    if same(&entry(purpose, me, l, &b), &header.table[l]) {
        held.put(me, l, &b);
    }
    b.zeroize();
}

/// Takes the contributions of each earlier set.
fn take_priors(purpose: &View, list: &Listed, me: usize, prior: &[Bytes], held: &mut Bytes) {
    for k in 0..prior.len() {
        take_prior(purpose, list, me, &prior[k], held);
    }
}

/// Reads the dealers' items, and gives a complaint on the first false one.
fn take_deals(
    me: usize,
    draw: u8,
    sigma: &[u8; 64],
    purpose: &View,
    ids: &[Vec<u8>; 4],
    list: &Listed,
    deals: &[(Header, Item)],
    held: &mut Held,
) -> Option<Complaint> {
    let mut complaint = None;
    for k in 0..deals.len() {
        let c = take_deal(&Own { me, draw, sigma, purpose, ids }, list, &deals[k].0, &deals[k].1, held);
        if complaint.is_none() {
            complaint = c;
        }
    }
    complaint
}

/// Reads the forwards, and gives the earlier complaint, or one on the first false forward.
fn take_forwards(
    me: usize,
    draw: u8,
    sigma: &[u8; 64],
    purpose: &View,
    ids: &[Vec<u8>; 4],
    list: &Listed,
    fwds: &[Forward],
    held: &mut Held,
    mut complaint: Option<Complaint>,
) -> Option<Complaint> {
    for k in 0..fwds.len() {
        let c = take_forward(&Own { me, draw, sigma, purpose, ids }, list, &fwds[k], held);
        if complaint.is_none() {
            complaint = c;
        }
    }
    complaint
}

/// The contributions that the list needs at the party and that it does not hold.
fn lacking(list: &Listed, me: usize, held: &Bytes) -> Vec<(usize, usize)> {
    let need = needed(list, me);
    let mut missing = Vec::new();
    for k in 0..need.len() {
        if !held.held[need[k].0][need[k].1] {
            missing.push(need[k]);
        }
    }
    missing
}

/// Whether stored bytes hold each contribution that the list needs at this party, and each matches its listed table.
pub fn holds(purpose: &View, list: &Listed, me: usize, stored: &Bytes) -> bool {
    let mut tested = Bytes::default();
    take_prior(purpose, list, me, stored, &mut tested);
    let need = needed(list, me);
    let mut all = true;
    for k in 0..need.len() {
        all = all && tested.held[need[k].0][need[k].1];
    }
    all
}

/// Takes the contributions of an earlier set that the list still needs from this party and that match the listed
/// tables.
fn take_prior(purpose: &View, list: &Listed, me: usize, prior: &Bytes, held: &mut Bytes) {
    let need = needed(list, me);
    for k in 0..need.len() {
        let (i, l) = need[k];
        if let Some(at) = listed_at(list, i)
            && prior.held[i][l]
            && !held.held[i][l]
            && same(&entry(purpose, i, l, &prior.b[i][l]), &list[at].table[l])
        {
            held.put(i, l, &prior.b[i][l]);
        }
    }
}

/// Reads one dealer's item into what the party holds, or gives a complaint. An item under the listed table is tested
/// against it. An item under a table that the list does not name gives only its part, untested, since no table covers
/// a part, and draws no complaint, so an unlisted or later table holds up nothing.
fn take_deal(own: &Own, list: &Listed, header: &Header, item: &Item, held: &mut Held) -> Option<Complaint> {
    let (me, i) = (own.me, header.from);
    if !under(list, header) {
        if let Opened::Good(mut body) = open_body(me, own.draw, own.sigma, own.purpose, own.ids, header, item)
        {
            take_part(&body, header, held);
            body.zeroize();
        }
        return None;
    }
    match open_deal(me, own.draw, own.sigma, own.purpose, own.ids, header, item) {
        Opened::Ignored => None,
        Opened::False => Some(Complaint {
            by: me,
            accused: i,
            header: Some(header.clone()),
            forward: None,
            item: item.clone(),
            seed: kem_seed(own.sigma, i, own.draw),
        }),
        Opened::Good(mut body) => {
            take_part(&body, header, held);
            take_dealt(&body, i, me, &mut held.bytes);
            body.zeroize();
            None
        }
    }
}

/// Takes the contributions in the body of dealer i's item.
fn take_dealt(body: &[u8], i: usize, me: usize, held: &mut Bytes) {
    let mut k = 0;
    for l in 0..PARTIES {
        if l != i && l != me {
            let mut b = [0u8; 32];
            b.copy_from_slice(&body[32 * k..32 * k + 32]);
            held.put(i, l, &b);
            b.zeroize();
            k += 1;
        }
    }
}

/// Keeps the part at the end of a dealer's body of the right length, under the dealer's draw number.
fn take_part(body: &[u8], header: &Header, held: &mut Held) {
    if body.len() == DEAL_BODY {
        let mut part = Part { draw: header.draw, p: [0u8; 32] };
        part.p.copy_from_slice(&body[DEAL_BODY - 32..]);
        keep_part(&mut held.parts, header.from, &part);
        part.p.zeroize();
    }
}

/// Reads one forward into what the party holds, or gives a complaint.
fn take_forward(own: &Own, list: &Listed, fwd: &Forward, held: &mut Held) -> Option<Complaint> {
    match open_forward(own.me, own.draw, own.sigma, own.purpose, own.ids, list, fwd) {
        Opened::Ignored => None,
        Opened::False => Some(Complaint {
            by: own.me,
            accused: fwd.from,
            header: None,
            forward: Some(fwd.sig.clone()),
            item: fwd.item.clone(),
            seed: kem_seed(own.sigma, fwd.from, own.draw),
        }),
        Opened::Good(mut body) => {
            take_forwarded(&body, &shared(list, fwd.from, own.me), &mut held.bytes);
            body.zeroize();
            None
        }
    }
}

/// Takes the contributions in the body of a forward, in the order of keys.
fn take_forwarded(body: &[u8], keys: &[(usize, usize)], held: &mut Bytes) {
    for k in 0..keys.len() {
        let mut b = [0u8; 32];
        b.copy_from_slice(&body[32 * k..32 * k + 32]);
        held.put(keys[k].0, keys[k].1, &b);
        b.zeroize();
    }
}

/// kd_0 = G(pi, Lambda).
pub fn first_digest(purpose: &View, list: &View) -> View {
    view(b"kd0", &Code::new().fixed(purpose).fixed(list).bytes)
}

/// The first 32 bytes of G' on a purpose and input, as a key.
fn key_of(purpose: &[u8], input: &[u8]) -> Key {
    let mut v = view(purpose, input);
    let mut k = [0u8; 32];
    k.copy_from_slice(&v[..32]);
    v.zeroize();
    k
}

/// Step 6: the seed of set l, G(kd_0, l, b of each listed dealer in l), for a party that holds them; zeros for the
/// set that lacks the party.
pub fn set_seeds(kd0: &View, list: &Listed, me: usize, bytes: &Bytes) -> [Key; 4] {
    let mut seeds = [[0u8; 32]; 4];
    for l in 0..PARTIES {
        if l != me {
            let mut code = Code::with_room(68 + 36 * list.len()).fixed(kd0).number(l as u32);
            for k in 0..list.len() {
                let i = list[k].from;
                if i != l {
                    code = code.number(i as u32).fixed(&bytes.b[i][l]);
                }
            }
            seeds[l] = key_of(b"set-seed", &code.bytes);
            code.bytes.zeroize();
        }
    }
    seeds
}

/// Step 6: the pair key of me with each peer whose part it holds, G(kd_0, the part of the lower party, the part of
/// the higher). None where the peer's part is missing, so that nothing is sent or taken under a key that others can
/// compute, and none at its own place.
pub fn pair_keys(kd0: &View, me: usize, sigma: &[u8; 64], parts: &[Option<Part>; 4]) -> [Option<Key>; 4] {
    let mut keys = [None; 4];
    for j in 0..PARTIES {
        if let Some(theirs) = &parts[j]
            && j != me
        {
            keys[j] = Some(pair_key(kd0, me, j, sigma, theirs));
        }
    }
    keys
}

/// The pair key of me with peer j.
fn pair_key(kd0: &View, me: usize, j: usize, sigma: &[u8; 64], theirs: &Part) -> Key {
    let mut mine = part(sigma, j);
    let mut code = if me < j {
        Code::new().fixed(kd0).fixed(&mine).fixed(&theirs.p)
    } else {
        Code::new().fixed(kd0).fixed(&theirs.p).fixed(&mine)
    };
    let key = key_of(b"pair-key", &code.bytes);
    code.bytes.zeroize();
    mine.zeroize();
    key
}
