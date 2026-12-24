//! Sessions, views, links, slots and facts (specification, sections 6 and 10), and the byte forms of requests and
//! replies between the coordinator and a party.
//!
//! A session names the formatted message M', a kind (nonces or attempts), an adder plan, a list of items and
//! roles (D, E1, E2). V_0 hashes the key's digest, mu and each field but M'. A message from party i to l is
//! encrypted under a pad of F(pair key; V, i, l) and carries a MAC on (V, i, l, ciphertext). Each delivery has six
//! slots, one for each ordered pair of roles, with the hash of that ciphertext or a mark for none, and every party
//! of the session sets V to G'(V, slots) after it. A pair key that a repair can change has a public name, which goes
//! in front of each ciphertext and so into its slot, so that V fixes the key under which a message was opened.
use crate::Abort;
use crate::adder::{COMMIT_GROUPS, COMMIT_SERIAL, NONCE_PAIRS, NONCE_SERIAL, Role};
use crate::code;
use crate::oracle::{Key, View, derive, mac, prf, view};
use crate::params::{LIMIT, MOST_ATTEMPTS, MOST_NONCES, NONCE_LEN, NONCE_SPAN, PARTIES};

/// Bytes of a MAC.
pub const MAC_BYTES: usize = 32;
/// Bytes of the name of a pair key.
pub const NAME_BYTES: usize = 64;
/// The place of a name where a pair key has none, since it never changes, as a dealt one, or is not held.
pub const UNNAMED: View = [0; NAME_BYTES];

/// What a session computes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The roundings g of nonces.
    Nonces,
    /// The commitments of attempts, and then the tests and the release.
    Attempts,
}

/// A session, as the coordinator names it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Session {
    /// The kind.
    pub kind: Kind,
    /// The plan of the adder: 0 for one exchange a digit, 1 for two exchanges before the carry's.
    pub plan: u8,
    /// The parties in the roles D, E1 and E2.
    pub roles: [usize; 3],
    /// The formatted message M' of FIPS 204, from which each party computes mu.
    pub message: Vec<u8>,
    /// The items: (nu, 0) for nonces, (nu, a) for attempts.
    pub items: Vec<(u32, u32)>,
}

/// Appends a string with its length of four bytes.
pub fn put_string(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

/// The next n bytes of bytes from place at, which moves past them, or Malformed if fewer remain. A place never passes
/// the end, since it moves only past bytes that were there.
pub fn read<'b>(bytes: &'b [u8], at: &mut usize, n: usize) -> Result<&'b [u8], Abort> {
    if *at > bytes.len() || n > bytes.len() - *at {
        return Err(Abort::Malformed);
    }
    let out = &bytes[*at..*at + n];
    *at += n;
    Ok(out)
}

/// The next byte.
pub fn read_byte(bytes: &[u8], at: &mut usize) -> Result<u8, Abort> {
    let b = read(bytes, at, 1)?;
    Ok(b[0])
}

/// The next number of four bytes, little endian.
pub fn read_u32(bytes: &[u8], at: &mut usize) -> Result<u32, Abort> {
    let b = read(bytes, at, 4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

/// The next string with its length of four bytes, at most cap bytes long.
pub fn read_string<'b>(bytes: &'b [u8], at: &mut usize, cap: usize) -> Result<&'b [u8], Abort> {
    let n = read_u32(bytes, at)? as usize;
    if n > cap {
        return Err(Abort::Malformed);
    }
    read(bytes, at, n)
}

/// The next field of 32 bytes.
pub fn read_key(bytes: &[u8], at: &mut usize) -> Result<Key, Abort> {
    let mut out = [0u8; 32];
    out.copy_from_slice(read(bytes, at, 32)?);
    Ok(out)
}

/// The next field of 64 bytes.
pub fn read_view(bytes: &[u8], at: &mut usize) -> Result<View, Abort> {
    let mut out = [0u8; 64];
    out.copy_from_slice(read(bytes, at, 64)?);
    Ok(out)
}

/// The longest formatted message that a session takes.
pub const MESSAGE_CAP: usize = 1 << 16;

impl Session {
    /// The session as bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(if self.kind == Kind::Nonces { 0 } else { 1 });
        out.push(self.plan);
        for i in 0..3 {
            out.push(self.roles[i] as u8);
        }
        put_string(&mut out, &self.message);
        out.extend_from_slice(&(self.items.len() as u32).to_le_bytes());
        for i in 0..self.items.len() {
            out.extend_from_slice(&self.items[i].0.to_le_bytes());
            out.extend_from_slice(&self.items[i].1.to_le_bytes());
        }
        out
    }

    /// Reads a session at place at; its rules are checked apart, by [Session::valid].
    pub fn decode(bytes: &[u8], at: &mut usize) -> Result<Session, Abort> {
        let kind = match read_byte(bytes, at)? {
            0 => Kind::Nonces,
            1 => Kind::Attempts,
            _ => return Err(Abort::Malformed),
        };
        let plan = read_byte(bytes, at)?;
        let named = read(bytes, at, 3)?;
        let roles = [named[0] as usize, named[1] as usize, named[2] as usize];
        let message = read_string(bytes, at, MESSAGE_CAP)?.to_vec();
        let count = read_u32(bytes, at)? as usize;
        if count > NONCE_SPAN as usize * MOST_ATTEMPTS {
            return Err(Abort::Malformed);
        }
        let items = items_from(read(bytes, at, 8 * count)?, count);
        Ok(Session { kind, plan, roles, message, items })
    }

    /// The numbers of the adder's plans for the nonce and the commitment (see [crate::adder::plan_of]).
    pub fn plans(&self) -> Option<(usize, usize)> {
        match self.plan {
            0 => Some((NONCE_SERIAL, COMMIT_SERIAL)),
            1 => Some((NONCE_PAIRS, COMMIT_GROUPS)),
            _ => None,
        }
    }

    /// The number of the plan of this session's kind.
    pub fn adder_plan(&self) -> Option<usize> {
        match self.plans() {
            Some((nonce, commit)) => Some(if self.kind == Kind::Nonces { nonce } else { commit }),
            None => None,
        }
    }

    /// The rules of a session (specification, section 6.1): three distinct parties in the roles, a known plan, and
    /// items. For nonces: one to eight nonces in increasing order, each below 1024. For attempts: items in increasing
    /// order, for each listed nonce one interval of at most 16 attempts below 1024, and each nonce below the least
    /// one plus 4.
    pub fn valid(&self) -> bool {
        let r = self.roles;
        let roles = r[0] < PARTIES
            && r[1] < PARTIES
            && r[2] < PARTIES
            && r[0] != r[1]
            && r[0] != r[2]
            && r[1] != r[2];
        if !roles || self.plans().is_none() || self.items.is_empty() {
            return false;
        }
        let mut increasing = true;
        for i in 1..self.items.len() {
            let (p, c) = (self.items[i - 1], self.items[i]);
            increasing = increasing && (p.0 < c.0 || (p.0 == c.0 && p.1 < c.1));
        }
        if !increasing {
            return false;
        }
        if self.kind == Kind::Nonces {
            let mut ok = self.items.len() <= MOST_NONCES;
            for i in 0..self.items.len() {
                ok = ok && self.items[i].0 < LIMIT && self.items[i].1 == 0;
            }
            return ok;
        }
        let least = self.items[0].0;
        let mut ok = true;
        let mut run = 1usize;
        for i in 0..self.items.len() {
            let (nu, a) = self.items[i];
            ok = ok && nu < LIMIT && a < LIMIT && nu < least + NONCE_SPAN;
            if i > 0 && self.items[i - 1].0 == nu {
                ok = ok && self.items[i - 1].1 + 1 == a;
                run += 1;
            } else {
                run = 1;
            }
            ok = ok && run <= MOST_ATTEMPTS;
        }
        ok
    }

    /// The role of a party, if it has one.
    pub fn role_of(&self, party: usize) -> Option<Role> {
        if self.roles[0] == party {
            Some(Role::Dealer)
        } else if self.roles[1] == party {
            Some(Role::First)
        } else if self.roles[2] == party {
            Some(Role::Second)
        } else {
            None
        }
    }

    /// The party outside the session.
    pub fn fourth(&self) -> usize {
        6 - self.roles[0] - self.roles[1] - self.roles[2]
    }

    /// The listed nonces, each once, in order.
    pub fn nonces(&self) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        for i in 0..self.items.len() {
            if out.is_empty() || out[out.len() - 1] != self.items[i].0 {
                out.push(self.items[i].0);
            }
        }
        out
    }

    /// V_0: G' of the key's digest, mu and the session's fields but the message, which mu stands for.
    pub fn first_view(&self, kd: &View, mu: &[u8; 64]) -> View {
        let mut fields = self.clone();
        fields.message = Vec::new();
        let mut input = Vec::new();
        code::fixed(&mut input, kd);
        code::fixed(&mut input, mu);
        code::string(&mut input, &fields.encode());
        view(b"V0", &input)
    }
}

/// The number of four bytes at place at, little endian; packed holds them.
fn number_at(packed: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([packed[at], packed[at + 1], packed[at + 2], packed[at + 3]])
}

/// The count items that packed holds, two numbers each; packed holds 8 count bytes.
fn items_from(packed: &[u8], count: usize) -> Vec<(u32, u32)> {
    let mut items = Vec::with_capacity(count);
    for i in 0..count {
        items.push((number_at(packed, 8 * i), number_at(packed, 8 * i + 4)));
    }
    items
}

/// The place of the slot of a message from role i to role l (0 for D, 1 for E1, 2 for E2).
pub fn slot_place(from: usize, to: usize) -> usize {
    2 * from + if to < from { to } else { to - 1 }
}

/// The six slots of a delivery: the hash of each ciphertext, or none.
pub type Slots = [Option<View>; 6];

/// The hash of a ciphertext in a slot, under the key's digest.
pub fn slot_hash(kd: &View, encrypted: &[u8]) -> View {
    let mut input = Vec::new();
    code::fixed(&mut input, kd);
    code::string(&mut input, encrypted);
    view(b"slot", &input)
}

/// The next view: G'(V, slots).
pub fn next_view(v: &View, slots: &Slots) -> View {
    let mut input = Vec::new();
    code::fixed(&mut input, v);
    for i in 0..6 {
        put_slot(&mut input, &slots[i]);
    }
    view(b"V", &input)
}

/// Appends a slot to the input of the next view: 1 and the hash, or 0 for none.
fn put_slot(input: &mut Vec<u8>, slot: &Option<View>) {
    match slot {
        Some(h) => {
            code::fixed(input, &[1]);
            code::fixed(input, h);
        }
        None => code::fixed(input, &[0]),
    }
}

/// The label of the link from party i to party l under a view: V, i and l.
fn link_label(v: &View, from: usize, to: usize) -> Vec<u8> {
    let mut label = Vec::new();
    code::fixed(&mut label, v);
    code::number(&mut label, from as u32);
    code::number(&mut label, to as u32);
    label
}

/// The MAC of a link on a ciphertext under its label.
fn link_mac(pair: &Key, label: &[u8], encrypted: &[u8]) -> [u8; 32] {
    let mut input = Vec::new();
    code::fixed(&mut input, label);
    code::string(&mut input, encrypted);
    mac(pair, b"link", &input)
}

/// Encrypts a message from party i to party l under the pad of their pair key and the view, and appends the MAC.
pub fn encrypt(pair: &Key, v: &View, from: usize, to: usize, plain: &[u8]) -> Vec<u8> {
    let label = link_label(v, from, to);
    let mut pad = prf(pair, b"pad", &label);
    let mut out = vec![0u8; plain.len()];
    pad.squeeze(&mut out);
    for i in 0..plain.len() {
        out[i] ^= plain[i];
    }
    let tag = link_mac(pair, &label, &out);
    out.extend_from_slice(&tag);
    // A ciphertext and its MAC travel in the clear.
    ct::open_slice(&out);
    out
}

/// Checks the MAC and decrypts, or Link.
pub fn decrypt(pair: &Key, v: &View, from: usize, to: usize, encrypted: &[u8]) -> Result<Vec<u8>, Abort> {
    if encrypted.len() < MAC_BYTES {
        return Err(Abort::Malformed);
    }
    let n = encrypted.len() - MAC_BYTES;
    let label = link_label(v, from, to);
    let tag = link_mac(pair, &label, &encrypted[..n]);
    let mut diff = 0u8;
    for i in 0..MAC_BYTES {
        diff |= tag[i] ^ encrypted[n + i];
    }
    if ct::open(diff != 0) {
        return Err(Abort::Link);
    }
    let mut pad = prf(pair, b"pad", &label);
    let mut out = vec![0u8; n];
    pad.squeeze(&mut out);
    for i in 0..n {
        out[i] ^= encrypted[i];
    }
    Ok(out)
}

/// A message as it travels and enters its slot: the name of the pair key if it has one, then the ciphertext.
pub fn encrypt_named(pair: &Key, name: &View, v: &View, from: usize, to: usize, plain: &[u8]) -> Vec<u8> {
    let encrypted = encrypt(pair, v, from, to, plain);
    if *name == UNNAMED {
        return encrypted;
    }
    let mut out = name.to_vec();
    out.extend_from_slice(&encrypted);
    out
}

/// Opens a message of [encrypt_named], or Link if it does not carry the name of the key that this party holds.
pub fn decrypt_named(
    pair: &Key,
    name: &View,
    v: &View,
    from: usize,
    to: usize,
    message: &[u8],
) -> Result<Vec<u8>, Abort> {
    if *name == UNNAMED {
        return decrypt(pair, v, from, to, message);
    }
    if message.len() < NAME_BYTES || message[..NAME_BYTES] != name[..] {
        return Err(Abort::Link);
    }
    decrypt(pair, v, from, to, &message[NAME_BYTES..])
}

/// What the coordinator delivers to a party after a round: the encrypted message from each role (none from the
/// party's own), and the slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivery {
    /// The encrypted message from each role, or none.
    pub inbox: [Option<Vec<u8>>; 3],
    /// The slots.
    pub slots: Slots,
}

/// The cap on encrypted messages. The longest is D's first deal on 64 attempts, 491,552 bytes plus any name.
pub const ENCRYPTED_CAP: usize = 1 << 19;
/// The longest string of a session in a request. The longest session takes 66,061 bytes.
pub const SESSION_CAP: usize = 1 << 17;

impl Delivery {
    /// As bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        for i in 0..3 {
            match &self.inbox[i] {
                Some(m) => {
                    out.push(1);
                    put_string(out, m);
                }
                None => out.push(0),
            }
        }
        for i in 0..6 {
            match &self.slots[i] {
                Some(h) => {
                    out.push(1);
                    out.extend_from_slice(h);
                }
                None => out.push(0),
            }
        }
    }

    /// Reads a delivery at place at.
    pub fn decode(bytes: &[u8], at: &mut usize) -> Result<Delivery, Abort> {
        let inbox = read_messages(bytes, at)?;
        let mut slots: Slots = [None; 6];
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..6 {
            if ok {
                let step = read_slot(bytes, at, &mut slots, i);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            return Err(why);
        }
        Ok(Delivery { inbox, slots })
    }
}

/// Reads a mark, 0 for none or 1 before a string of at most cap bytes.
fn read_optional(bytes: &[u8], at: &mut usize, cap: usize) -> Result<Option<Vec<u8>>, Abort> {
    match read_byte(bytes, at)? {
        0 => Ok(None),
        1 => Ok(Some(read_string(bytes, at, cap)?.to_vec())),
        _ => Err(Abort::Malformed),
    }
}

/// Reads an encrypted message or none for each of the three roles.
fn read_messages(bytes: &[u8], at: &mut usize) -> Result<[Option<Vec<u8>>; 3], Abort> {
    let dealer = read_optional(bytes, at, ENCRYPTED_CAP)?;
    let first = read_optional(bytes, at, ENCRYPTED_CAP)?;
    let second = read_optional(bytes, at, ENCRYPTED_CAP)?;
    Ok([dealer, first, second])
}

/// Reads slot i: 0 for none, or 1 before the hash.
fn read_slot(bytes: &[u8], at: &mut usize, slots: &mut Slots, i: usize) -> Result<(), Abort> {
    let slot = match read_byte(bytes, at)? {
        0 => None,
        1 => Some(read_view(bytes, at)?),
        _ => return Err(Abort::Malformed),
    };
    slots[i] = slot;
    Ok(())
}

/// A fact that a session establishes (specification, section 10).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fact {
    /// The rounding g of a nonce: 1280 values below 8.
    Rounding(u32, Vec<u8>),
    /// An attempt (nu, a) failed (T1) or (T2), the tests of sign::low_test.
    Low(u32, u32),
    /// A nonce failed: its first passing attempt failed (T3), the test of sign::high_test, or all 1024 attempts
    /// failed (T1) or (T2).
    High(u32),
}

/// Bytes of a packed rounding: 1280 values of 3 bits.
pub const ROUNDING_BYTES: usize = NONCE_LEN * 3 / 8;

impl Fact {
    /// Whether the fact has its form: a rounding holds 1280 values below 8. Facts read from bytes always do; one
    /// that a caller builds may not.
    pub fn well_formed(&self) -> bool {
        match self {
            Fact::Rounding(_, g) => {
                // A mask of the bits above the low three, and a wrong length, in place of a flag that a loop ands.
                let mut bad = (g.len() != NONCE_LEN) as u32;
                for i in 0..g.len() {
                    bad |= (g[i] >> 3) as u32;
                }
                bad == 0
            }
            Fact::Low(_, _) | Fact::High(_) => true,
        }
    }

    /// As bytes: a kind, the nonce, and the attempt or the packed rounding.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Fact::Rounding(nu, g) => {
                out.push(0);
                out.extend_from_slice(&nu.to_le_bytes());
                let mut packed = vec![0u8; ROUNDING_BYTES];
                for i in 0..NONCE_LEN {
                    let bit = 3 * i;
                    let v = (g[i] & 7) as u16;
                    packed[bit / 8] |= (v << (bit % 8)) as u8;
                    if bit % 8 > 5 {
                        packed[bit / 8 + 1] |= (v >> (8 - bit % 8)) as u8;
                    }
                }
                out.extend_from_slice(&packed);
            }
            Fact::Low(nu, a) => {
                out.push(1);
                out.extend_from_slice(&nu.to_le_bytes());
                out.extend_from_slice(&a.to_le_bytes());
            }
            Fact::High(nu) => {
                out.push(2);
                out.extend_from_slice(&nu.to_le_bytes());
            }
        }
        out
    }

    /// Reads a fact at place at.
    pub fn decode(bytes: &[u8], at: &mut usize) -> Result<Fact, Abort> {
        let kind = read_byte(bytes, at)?;
        let nu = read_u32(bytes, at)?;
        match kind {
            0 => Ok(Fact::Rounding(nu, rounding_from(read(bytes, at, ROUNDING_BYTES)?))),
            1 => Ok(Fact::Low(nu, read_u32(bytes, at)?)),
            2 => Ok(Fact::High(nu)),
            _ => Err(Abort::Malformed),
        }
    }
}

/// The 1280 values of 3 bits that a packed rounding holds.
fn rounding_from(packed: &[u8]) -> Vec<u8> {
    let mut g = vec![0u8; NONCE_LEN];
    for i in 0..NONCE_LEN {
        let bit = 3 * i;
        let mut v = (packed[bit / 8] >> (bit % 8)) as u16;
        if bit % 8 > 5 {
            v |= (packed[bit / 8 + 1] as u16) << (8 - bit % 8);
        }
        g[i] = (v & 7) as u8;
    }
    g
}

/// The code of a fact under the key's digest and mu.
fn fact_code(kd: &View, mu: &[u8; 64], fact: &Fact) -> Vec<u8> {
    let mut input = Vec::new();
    code::fixed(&mut input, kd);
    code::fixed(&mut input, mu);
    code::string(&mut input, &fact.encode());
    input
}

/// A cookie: a MAC under the party's own key on (kd, mu, fact).
pub fn cookie(key: &Key, kd: &View, mu: &[u8; 64], fact: &Fact) -> [u8; 32] {
    mac(key, b"cookie", &fact_code(kd, mu, fact))
}

/// A directed MAC from party i to party l on a fact, under their pair key.
pub fn directed(pair: &Key, kd: &View, mu: &[u8; 64], from: usize, to: usize, fact: &Fact) -> [u8; 32] {
    let mut input = fact_code(kd, mu, fact);
    code::number(&mut input, from as u32);
    code::number(&mut input, to as u32);
    mac(pair, b"fact", &input)
}

/// The proof of a fact that a party is given: its own cookie, or the directed MACs of the two other parties of the
/// session, in the order of their roles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// The party's own cookie.
    Cookie([u8; 32]),
    /// MACs from both other parties.
    Pair([u8; 32], [u8; 32]),
}

/// A fact with its proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Given {
    /// The fact.
    pub fact: Fact,
    /// Its proof.
    pub proof: Proof,
}

impl Given {
    /// As bytes.
    pub fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.fact.encode());
        match &self.proof {
            Proof::Cookie(c) => {
                out.push(0);
                out.extend_from_slice(c);
            }
            Proof::Pair(a, b) => {
                out.push(1);
                out.extend_from_slice(a);
                out.extend_from_slice(b);
            }
        }
    }

    /// Reads a given fact at place at.
    pub fn decode(bytes: &[u8], at: &mut usize) -> Result<Given, Abort> {
        let fact = Fact::decode(bytes, at)?;
        let proof = match read_byte(bytes, at)? {
            0 => Proof::Cookie(read_key(bytes, at)?),
            1 => {
                let a = read_key(bytes, at)?;
                Proof::Pair(a, read_key(bytes, at)?)
            }
            _ => return Err(Abort::Malformed),
        };
        Ok(Given { fact, proof })
    }
}

/// A fact that a party reports in a reply, with its cookie and a directed MAC to each party whose pair key it holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reported {
    /// The fact.
    pub fact: Fact,
    /// The party's own cookie.
    pub cookie: [u8; 32],
    /// The MAC to each party (zero for the party itself and where it lacks the pair key).
    pub directed: [[u8; 32]; PARTIES],
}

/// A request of the coordinator to a party.
#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum Request {
    /// The start of a session, with the facts that the party needs.
    Start(Session, Vec<Given>),
    /// The next round of a session whose state the party holds: the view after this delivery, and the delivery.
    Next(View, Delivery),
    /// A whole session so far, for a party that holds no state: its start and every delivery.
    Replay(Session, Vec<Given>, Vec<Delivery>),
}

/// The most facts given in one request. A session needs 5,116 at most: a rounding and 1,023 failed attempts for each
/// of four nonces, and 1,020 failed nonces below them.
pub const FACTS_CAP: usize = 5 * LIMIT as usize;
/// The most facts reported in one reply: one for each of 64 attempts and 4 nonces.
pub const REPORTS_CAP: usize = NONCE_SPAN as usize * (MOST_ATTEMPTS + 1);
/// The most deliveries to one party in a session: E + 7 to E1 in a session for attempts, with E = 5 on plan 0.
pub const ROUNDS_CAP: usize = 12;

/// A session in a string of its own, every byte of which it must use.
fn read_session(bytes: &[u8], at: &mut usize) -> Result<Session, Abort> {
    let inner = read_string(bytes, at, SESSION_CAP)?;
    let mut place = 0;
    let s = Session::decode(inner, &mut place)?;
    if place != inner.len() {
        return Err(Abort::Malformed);
    }
    Ok(s)
}

/// Appends given facts with their count.
fn put_givens(out: &mut Vec<u8>, given: &[Given]) {
    out.extend_from_slice(&(given.len() as u32).to_le_bytes());
    for i in 0..given.len() {
        given[i].encode(out);
    }
}

/// Reads given facts with their count.
fn read_givens(bytes: &[u8], at: &mut usize) -> Result<Vec<Given>, Abort> {
    let n = read_u32(bytes, at)? as usize;
    if n > FACTS_CAP {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..n {
        if ok {
            let step = read_given(bytes, at, &mut out);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(out)
}

/// Reads one given fact and appends it.
fn read_given(bytes: &[u8], at: &mut usize, out: &mut Vec<Given>) -> Result<(), Abort> {
    out.push(Given::decode(bytes, at)?);
    Ok(())
}

/// Reads the deliveries of a replay with their count.
fn read_deliveries(bytes: &[u8], at: &mut usize) -> Result<Vec<Delivery>, Abort> {
    let n = read_u32(bytes, at)? as usize;
    if n > ROUNDS_CAP {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(n);
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..n {
        if ok {
            let step = read_delivery(bytes, at, &mut out);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(out)
}

/// Reads one delivery and appends it.
fn read_delivery(bytes: &[u8], at: &mut usize, out: &mut Vec<Delivery>) -> Result<(), Abort> {
    out.push(Delivery::decode(bytes, at)?);
    Ok(())
}

/// Reads a request at place at: its kind, then its fields.
fn read_request(bytes: &[u8], at: &mut usize) -> Result<Request, Abort> {
    match read_byte(bytes, at)? {
        0 => {
            let s = read_session(bytes, at)?;
            Ok(Request::Start(s, read_givens(bytes, at)?))
        }
        1 => {
            let v = read_view(bytes, at)?;
            Ok(Request::Next(v, Delivery::decode(bytes, at)?))
        }
        2 => {
            let s = read_session(bytes, at)?;
            let given = read_givens(bytes, at)?;
            Ok(Request::Replay(s, given, read_deliveries(bytes, at)?))
        }
        _ => Err(Abort::Malformed),
    }
}

/// A coordinator's copy of the fresh bytes of its caller, in a box, so that no move leaves them on the stack.
pub(crate) fn boxed(fresh: &Key) -> Box<Key> {
    ct::wiped!(1 << 11, { Box::new(*fresh) })
}

/// The stamp of a coordinator's request with this count, under the fresh bytes of its caller. A party's answer names
/// the stamp with the request ([answers]), so an old answer names no later request, and nobody else can ask a party
/// ahead under a later stamp.
pub fn stamp(fresh: &Key, kd: &View, mu: &[u8; 64], count: u64) -> Key {
    ct::wiped!(1 << 13, {
        let mut label = Vec::new();
        code::fixed(&mut label, kd);
        code::fixed(&mut label, mu);
        code::fixed(&mut label, &count.to_le_bytes());
        ct::open(derive(fresh, b"stamp", &label))
    })
}

impl Request {
    /// As bytes, after a stamp.
    pub fn encode(&self, stamp: &Key) -> Vec<u8> {
        let mut out = stamp.to_vec();
        match self {
            Request::Start(s, given) => {
                out.push(0);
                put_string(&mut out, &s.encode());
                put_givens(&mut out, given);
            }
            Request::Next(v, d) => {
                out.push(1);
                out.extend_from_slice(v);
                d.encode(&mut out);
            }
            Request::Replay(s, given, ds) => {
                out.push(2);
                put_string(&mut out, &s.encode());
                put_givens(&mut out, given);
                out.extend_from_slice(&(ds.len() as u32).to_le_bytes());
                for i in 0..ds.len() {
                    ds[i].encode(&mut out);
                }
            }
        }
        out
    }

    /// Reads a request and passes over its stamp, which may hold any bytes; all bytes must be used.
    pub fn decode(bytes: &[u8]) -> Result<Request, Abort> {
        let mut at = 0;
        read_key(bytes, &mut at)?;
        let out = read_request(bytes, &mut at)?;
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        Ok(out)
    }
}

/// A party's reply to a request: an encrypted message to each role (an honest party sends none to itself, which
/// decode does not test), the facts it reports, a signature, and whether it has finished the session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reply {
    /// The digest of the request that this reply answers, with its stamp (see [answers]), so that a late reply is
    /// not taken for a later request.
    pub answers: View,
    /// The encrypted message to each role.
    pub out: [Option<Vec<u8>>; 3],
    /// The reported facts.
    pub report: Vec<Reported>,
    /// The signature, from E1 at the end.
    pub signature: Option<Vec<u8>>,
    /// Whether the party has finished the session.
    pub done: bool,
}

impl Default for Reply {
    fn default() -> Reply {
        Reply { answers: [0; 64], out: [None, None, None], report: Vec::new(), signature: None, done: false }
    }
}

/// A party's refusal of a request, as it goes back over a network: the reason, and the digest of the request that
/// it refuses, with its stamp, so that a late or repeated refusal is not taken for one of a later request. Its byte
/// form is that of [Stop::encode].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    /// Why the party refused.
    pub reason: Abort,
    /// The digest of the refused request (see [answers]).
    pub answers: View,
}

/// Bytes of a refusal.
pub const STOP_BYTES: usize = 65;

impl Stop {
    /// As bytes: the code of the reason, then the digest.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(STOP_BYTES);
        out.push(self.reason as u8);
        out.extend_from_slice(&self.answers);
        out
    }

    /// Reads a refusal; all bytes must be used.
    pub fn decode(bytes: &[u8]) -> Result<Stop, Abort> {
        let mut at = 0;
        let reason = reason_of(read_byte(bytes, &mut at)?)?;
        let answers = read_view(bytes, &mut at)?;
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        Ok(Stop { reason, answers })
    }
}

/// The reason of a code, or Malformed for a code above 10.
fn reason_of(code: u8) -> Result<Abort, Abort> {
    match code {
        0 => Ok(Abort::Malformed),
        1 => Ok(Abort::Order),
        2 => Ok(Abort::Link),
        3 => Ok(Abort::Fact),
        4 => Ok(Abort::Proof),
        5 => Ok(Abort::Tag),
        6 => Ok(Abort::Claim),
        7 => Ok(Abort::Verify),
        8 => Ok(Abort::Cache),
        9 => Ok(Abort::Key),
        10 => Ok(Abort::Unapproved),
        _ => Err(Abort::Malformed),
    }
}

/// The digest of a request with its stamp under the key's digest, which a reply names.
pub fn answers(kd: &View, request: &[u8]) -> View {
    let mut input = Vec::new();
    code::fixed(&mut input, kd);
    code::string(&mut input, request);
    view(b"answers", &input)
}

impl Reply {
    /// As bytes.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.answers);
        for i in 0..3 {
            match &self.out[i] {
                Some(m) => {
                    out.push(1);
                    put_string(&mut out, m);
                }
                None => out.push(0),
            }
        }
        out.extend_from_slice(&(self.report.len() as u32).to_le_bytes());
        for i in 0..self.report.len() {
            out.extend_from_slice(&self.report[i].fact.encode());
            out.extend_from_slice(&self.report[i].cookie);
            for p in 0..PARTIES {
                out.extend_from_slice(&self.report[i].directed[p]);
            }
        }
        match &self.signature {
            Some(s) => {
                out.push(1);
                put_string(&mut out, s);
            }
            None => out.push(0),
        }
        out.push(self.done as u8);
        out
    }

    /// Reads a reply.
    pub fn decode(bytes: &[u8]) -> Result<Reply, Abort> {
        let mut at = 0;
        let answers = read_view(bytes, &mut at)?;
        let out = read_messages(bytes, &mut at)?;
        let report = read_report(bytes, &mut at)?;
        let signature = read_optional(bytes, &mut at, 1 << 16)?;
        let last = read_byte(bytes, &mut at)?;
        if last > 1 || at != bytes.len() {
            return Err(Abort::Malformed);
        }
        Ok(Reply { answers, out, report, signature, done: last == 1 })
    }
}

/// Reads the reported facts of a reply with their count.
fn read_report(bytes: &[u8], at: &mut usize) -> Result<Vec<Reported>, Abort> {
    let n = read_u32(bytes, at)? as usize;
    if n > REPORTS_CAP {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::new();
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..n {
        if ok {
            let step = read_reported(bytes, at, &mut out);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok(out)
}

/// Reads one reported fact, with its cookie and its MAC to each party, and appends it.
fn read_reported(bytes: &[u8], at: &mut usize, out: &mut Vec<Reported>) -> Result<(), Abort> {
    let fact = Fact::decode(bytes, at)?;
    let cookie = read_key(bytes, at)?;
    let directed = macs_from(read(bytes, at, MAC_BYTES * PARTIES)?);
    out.push(Reported { fact, cookie, directed });
    Ok(())
}

/// The MAC to each party, which packed holds one after another.
fn macs_from(packed: &[u8]) -> [[u8; 32]; PARTIES] {
    let mut directed = [[0u8; 32]; PARTIES];
    for p in 0..PARTIES {
        directed[p].copy_from_slice(&packed[MAC_BYTES * p..MAC_BYTES * (p + 1)]);
    }
    directed
}

/// The formatted message M' of ML-DSA for a context and a message: 0, the length of the context, the context and
/// the message (FIPS 204, Algorithm 2). None if the context passes 255 bytes or the whole passes [MESSAGE_CAP].
pub fn formatted(ctx: &[u8], message: &[u8]) -> Option<Vec<u8>> {
    if ctx.len() > 255 || message.len() > MESSAGE_CAP - 2 - ctx.len() {
        return None;
    }
    let mut out = vec![0u8, ctx.len() as u8];
    out.extend_from_slice(ctx);
    out.extend_from_slice(message);
    Some(out)
}

/// Packs values below 2^bits, low bit first, as SimpleBitPack does.
pub fn pack(values: &[u32], bits: u32, out: &mut Vec<u8>) {
    let mut acc = 0u64;
    let mut have = 0u32;
    for i in 0..values.len() {
        acc |= (values[i] as u64) << have;
        have += bits;
        while have >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(acc as u8);
    }
}

/// Bytes of count values of bits each.
pub fn packed_len(count: usize, bits: u32) -> usize {
    (count * bits as usize).div_ceil(8)
}

/// Reads count values of bits each from place at.
pub fn unpack(bytes: &[u8], at: &mut usize, count: usize, bits: u32) -> Result<Vec<u32>, Abort> {
    let packed = read(bytes, at, packed_len(count, bits))?;
    Ok(unpacked(packed, count, bits))
}

/// The count values of bits each that packed holds, as [pack] wrote them; packed holds enough bytes.
fn unpacked(packed: &[u8], count: usize, bits: u32) -> Vec<u32> {
    let mut out = vec![0u32; count];
    let mut acc = 0u64;
    let mut have = 0u32;
    let mut next = 0;
    let mask = (1u64 << bits) - 1;
    for i in 0..count {
        while have < bits {
            acc |= (packed[next] as u64) << have;
            next += 1;
            have += 8;
        }
        out[i] = (acc & mask) as u32;
        acc >>= bits;
        have -= bits;
    }
    out
}

/// Words as bytes, little endian.
pub fn words_bytes(words: &[u64], out: &mut Vec<u8>) {
    for i in 0..words.len() {
        out.extend_from_slice(&words[i].to_le_bytes());
    }
}

/// Reads count words from place at.
pub fn read_words(bytes: &[u8], at: &mut usize, count: usize) -> Result<Vec<u64>, Abort> {
    let packed = read(bytes, at, 8 * count)?;
    Ok(words_from(packed, count))
}

/// The count words that packed holds, little endian; packed holds 8 count bytes.
fn words_from(packed: &[u8], count: usize) -> Vec<u64> {
    let mut out = vec![0u64; count];
    for i in 0..count {
        let mut b = [0u8; 8];
        b.copy_from_slice(&packed[8 * i..8 * i + 8]);
        out[i] = u64::from_le_bytes(b);
    }
    out
}

/// The one-time MAC that D gives an evaluator on its halves of the top masks eta: for blocks x_1 to x_B of 32 bytes
/// and the length L, the sum of x_j Delta^(B + 2 - j), L Delta and beta in GF(2^256). Delta and beta come from a
/// seed that the other evaluator shares with D, under the view of the round of the proofs. A false value passes with
/// chance at most (B + 1) / 2^256.
pub fn eta_mac(key: &Key, v: &View, data: &[u8]) -> [u8; 32] {
    use nunatak::field::{Field, Gf256};
    let mut s = prf(key, b"eta-mac", v);
    let delta = Gf256::draw(&mut s);
    let beta = Gf256::draw(&mut s);
    let mut sum = Gf256::zero();
    let blocks = data.len().div_ceil(32);
    let mut block = [0u8; 32];
    for b in 0..blocks {
        for i in 0..32 {
            block[i] = if 32 * b + i < data.len() { data[32 * b + i] } else { 0 };
        }
        sum = sum.add(Gf256::from_bytes(&block).unwrap_or(Gf256::zero())).mul(delta);
    }
    let mut length = [0u8; 32];
    length[..8].copy_from_slice(&(data.len() as u64).to_le_bytes());
    sum = sum.add(Gf256::from_bytes(&length).unwrap_or(Gf256::zero())).mul(delta).add(beta);
    let mut out = [0u8; 32];
    sum.to_bytes(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn session(kind: Kind, items: Vec<(u32, u32)>) -> Session {
        Session { kind, plan: 1, roles: [2, 0, 3], message: b"m".to_vec(), items }
    }

    #[test]
    fn lists_follow_the_rules() {
        assert!(session(Kind::Nonces, vec![(0, 0), (3, 0)]).valid());
        assert!(!session(Kind::Nonces, vec![(3, 0), (0, 0)]).valid());
        assert!(!session(Kind::Nonces, vec![(0, 0), (0, 0)]).valid());
        assert!(!session(Kind::Nonces, (0..9).map(|i| (i, 0)).collect()).valid());
        assert!(session(Kind::Attempts, vec![(5, 2), (5, 3), (8, 0)]).valid());
        assert!(!session(Kind::Attempts, vec![(5, 2), (5, 4)]).valid());
        assert!(!session(Kind::Attempts, vec![(5, 2), (9, 0)]).valid());
        assert!(!session(Kind::Attempts, (0..17).map(|a| (1, a)).collect()).valid());
        assert!(!session(Kind::Attempts, vec![(1023, 1023), (1024, 0)]).valid());
        assert!(session(Kind::Attempts, vec![(1023, 1022), (1023, 1023)]).valid());
        assert!(!session(Kind::Attempts, vec![(5, 1023), (5, 1024)]).valid());
        assert!(session(Kind::Nonces, vec![(1023, 0)]).valid());
        assert!(!session(Kind::Nonces, vec![(1024, 0)]).valid());
        assert!(!session(Kind::Nonces, vec![(5, 1)]).valid());
        let mut twice = session(Kind::Nonces, vec![(0, 0)]);
        twice.roles = [1, 1, 2];
        assert!(!twice.valid());
    }

    #[test]
    fn the_first_view_reads_each_field_of_the_session_but_the_message() {
        let (kd, mu) = ([1u8; 64], [2u8; 64]);
        let base = session(Kind::Attempts, vec![(5, 0), (6, 0)]);
        let v = base.first_view(&kd, &mu);
        let mut changed = Vec::new();
        changed.push(Session { kind: Kind::Nonces, ..base.clone() });
        changed.push(Session { plan: 0, ..base.clone() });
        // Another party in each role, and the same parties in other roles.
        for roles in [[1, 0, 3], [2, 1, 3], [2, 0, 1], [0, 2, 3], [2, 3, 0]] {
            changed.push(Session { roles, ..base.clone() });
        }
        for items in [vec![(5, 0), (7, 0)], vec![(5, 0), (6, 1)], vec![(4, 0), (6, 0)], vec![(5, 0)]] {
            changed.push(Session { items, ..base.clone() });
        }
        for s in &changed {
            assert_ne!(s.first_view(&kd, &mu), v, "{s:?}");
        }
        assert_ne!(base.first_view(&[3; 64], &mu), v);
        assert_ne!(base.first_view(&kd, &[3; 64]), v);
        // The twin: mu stands for the message, which the view does not read itself.
        assert_eq!(Session { message: b"another".to_vec(), ..base.clone() }.first_view(&kd, &mu), v);
    }

    #[test]
    fn the_next_view_reads_the_view_and_each_slot_in_its_place() {
        let slots: Slots = [Some([4; 64]), None, Some([5; 64]), None, Some([6; 64]), None];
        let v = next_view(&[1; 64], &slots);
        assert_eq!(next_view(&[1; 64], &slots), v);
        assert_ne!(next_view(&[2; 64], &slots), v);
        for i in 0..6 {
            let mut other = slots;
            other[i] = Some([7; 64]);
            assert_ne!(next_view(&[1; 64], &other), v, "slot {i}");
        }
        let moved: Slots = [None, Some([4; 64]), Some([5; 64]), None, Some([6; 64]), None];
        assert_ne!(next_view(&[1; 64], &moved), v);
    }

    #[test]
    fn cookies_and_directed_macs_read_each_of_their_inputs() {
        let (key, kd, mu, fact) = ([1u8; 32], [2u8; 64], [3u8; 64], Fact::Low(4, 5));
        let c = cookie(&key, &kd, &mu, &fact);
        assert_eq!(cookie(&key, &kd, &mu, &fact), c);
        assert_ne!(cookie(&[9; 32], &kd, &mu, &fact), c);
        assert_ne!(cookie(&key, &[9; 64], &mu, &fact), c);
        assert_ne!(cookie(&key, &kd, &[9; 64], &fact), c);
        let d = directed(&key, &kd, &mu, 0, 1, &fact);
        assert_eq!(directed(&key, &kd, &mu, 0, 1, &fact), d);
        assert_ne!(directed(&[9; 32], &kd, &mu, 0, 1, &fact), d);
        assert_ne!(directed(&key, &[9; 64], &mu, 0, 1, &fact), d);
        assert_ne!(directed(&key, &kd, &[9; 64], 0, 1, &fact), d);
        assert_ne!(directed(&key, &kd, &mu, 2, 1, &fact), d);
        assert_ne!(directed(&key, &kd, &mu, 0, 2, &fact), d);
        assert_ne!(directed(&key, &kd, &mu, 1, 0, &fact), d);
        for other in [Fact::Low(4, 6), Fact::Low(5, 5), Fact::High(4)] {
            assert_ne!(cookie(&key, &kd, &mu, &other), c, "{other:?}");
            assert_ne!(directed(&key, &kd, &mu, 0, 1, &other), d, "{other:?}");
        }
    }

    #[test]
    fn slots_are_the_six_ordered_pairs() {
        let mut seen = [false; 6];
        for i in 0..3 {
            for l in 0..3 {
                if i != l {
                    seen[slot_place(i, l)] = true;
                }
            }
        }
        assert_eq!(seen, [true; 6]);
    }

    #[test]
    fn forms_decode_to_what_was_encoded_and_refuse_a_cut() {
        let g = (0..NONCE_LEN).map(|i| (i % 8) as u8).collect();
        let facts = [Fact::Rounding(3, g), Fact::Low(1, 2), Fact::High(7)];
        for f in facts {
            let bytes = f.encode();
            assert_eq!(Fact::decode(&bytes, &mut 0).unwrap(), f);
            assert!(Fact::decode(&bytes[..bytes.len() - 1], &mut 0).is_err());
        }
        let s = session(Kind::Attempts, vec![(5, 2), (5, 3)]);
        let given = vec![Given { fact: Fact::Low(5, 1), proof: Proof::Pair([1; 32], [2; 32]) }];
        let d = Delivery {
            inbox: [None, Some(vec![9; 40]), None],
            slots: [None, Some([3; 64]), None, None, None, None],
        };
        for req in [
            Request::Start(s.clone(), given.clone()),
            Request::Next([4; 64], d.clone()),
            Request::Replay(s, given, vec![d]),
        ] {
            let bytes = req.encode(&[7; 32]);
            assert_eq!(Request::decode(&bytes).unwrap(), req);
            for cut in [1, bytes.len() / 2, bytes.len() - 1] {
                assert!(Request::decode(&bytes[..cut]).is_err());
            }
        }
    }

    #[test]
    fn a_session_with_bytes_after_its_last_item_is_refused() {
        let s = session(Kind::Nonces, vec![(0, 0)]);
        let mut inner = s.encode();
        let good = Request::Start(s.clone(), vec![]).encode(&[7; 32]);
        assert!(Request::decode(&good).is_ok());
        inner.push(0);
        let mut bad = vec![0u8; 33];
        put_string(&mut bad, &inner);
        bad.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(Request::decode(&bad), Err(Abort::Malformed));
    }

    #[test]
    fn an_encrypted_message_opens_under_its_view_alone() {
        let (k, v, w) = ([5u8; 32], [1u8; 64], [2u8; 64]);
        let encrypted = encrypt(&k, &v, 0, 2, b"hello");
        assert_eq!(decrypt(&k, &v, 0, 2, &encrypted).unwrap(), b"hello");
        assert_eq!(decrypt(&k, &w, 0, 2, &encrypted), Err(Abort::Link));
        assert_eq!(decrypt(&k, &v, 2, 0, &encrypted), Err(Abort::Link));
        let mut bad = encrypted.clone();
        bad[1] ^= 1;
        assert_eq!(decrypt(&k, &v, 0, 2, &bad), Err(Abort::Link));
        assert_ne!(encrypt(&k, &w, 0, 2, b"hello")[..5], encrypted[..5]);
    }

    #[test]
    fn the_mac_on_eta_reads_its_key_the_view_each_byte_and_the_length() {
        // With no view, Delta and beta would repeat, and two MACs on known halves would leave few values of Delta.
        let (k, v, data) = ([5u8; 32], [1u8; 64], [3u8; 70]);
        let tag = eta_mac(&k, &v, &data);
        assert_eq!(eta_mac(&k, &v, &data), tag);
        assert_ne!(eta_mac(&[6; 32], &v, &data), tag);
        for at in [0, 63] {
            let mut w = v;
            w[at] ^= 1;
            assert_ne!(eta_mac(&k, &w, &data), tag, "view byte {at}");
        }
        for at in 0..data.len() {
            let mut other = data;
            other[at] ^= 1;
            assert_ne!(eta_mac(&k, &v, &other), tag, "byte {at}");
        }
        // A zero byte more fills the same blocks, and two blocks that change places weigh differently.
        assert_ne!(eta_mac(&k, &v, &[&data[..], &[0]].concat()), tag);
        let (a, b) = ([7u8; 32], [8u8; 32]);
        assert_ne!(eta_mac(&k, &v, &[a, b].concat()), eta_mac(&k, &v, &[b, a].concat()));
    }

    #[test]
    fn the_digests_of_a_request_and_of_a_ciphertext_read_the_key_digest_and_each_byte() {
        let (kd, bytes) = ([1u8; 64], [3u8; 70]);
        let (named, slot) = (answers(&kd, &bytes), slot_hash(&kd, &bytes));
        assert_eq!((answers(&kd, &bytes), slot_hash(&kd, &bytes)), (named, slot));
        assert_ne!(named, slot);
        assert_ne!(answers(&[2; 64], &bytes), named);
        assert_ne!(slot_hash(&[2; 64], &bytes), slot);
        for at in 0..bytes.len() {
            let mut other = bytes;
            other[at] ^= 1;
            assert_ne!(answers(&kd, &other), named, "byte {at}");
            assert_ne!(slot_hash(&kd, &other), slot, "byte {at}");
        }
    }

    #[test]
    fn a_stamp_reads_the_fresh_bytes_the_key_digest_mu_and_the_count() {
        let (fresh, kd, mu) = ([1u8; 32], [2u8; 64], [3u8; 64]);
        let input = [&kd[..], &mu, &[5, 0, 0, 0, 0, 0, 0, 1]].concat();
        assert_eq!(stamp(&fresh, &kd, &mu, (1 << 56) + 5), derive(&fresh, b"stamp", &input));
    }

    #[test]
    fn a_message_opens_under_the_name_of_its_key_alone() {
        let (k, v, name, other) = ([5u8; 32], [1u8; 64], [7u8; 64], [8u8; 64]);
        let sent = encrypt_named(&k, &name, &v, 0, 2, b"hello");
        assert_eq!(decrypt_named(&k, &name, &v, 0, 2, &sent).unwrap(), b"hello");
        assert_eq!(decrypt_named(&k, &other, &v, 0, 2, &sent), Err(Abort::Link));
        assert_eq!(decrypt_named(&k, &UNNAMED, &v, 0, 2, &sent), Err(Abort::Link));
        assert_eq!(decrypt_named(&k, &name, &v, 0, 2, &sent[..NAME_BYTES - 1]), Err(Abort::Link));
        assert_eq!(decrypt_named(&k, &name, &v, 0, 2, &sent[..NAME_BYTES]), Err(Abort::Malformed));
        // One key and one ciphertext under two names fill two slots, and a key with no name sends the bare ciphertext.
        let renamed = encrypt_named(&k, &other, &v, 0, 2, b"hello");
        assert_eq!(sent[NAME_BYTES..], renamed[NAME_BYTES..]);
        assert_ne!(slot_hash(&v, &sent), slot_hash(&v, &renamed));
        let bare = encrypt_named(&k, &UNNAMED, &v, 0, 2, b"hello");
        assert_eq!(bare, encrypt(&k, &v, 0, 2, b"hello"));
        assert_eq!(decrypt_named(&k, &UNNAMED, &v, 0, 2, &bare).unwrap(), b"hello");
        assert_eq!(decrypt_named(&k, &name, &v, 0, 2, &bare), Err(Abort::Link));
    }

    #[test]
    fn a_fault_at_the_first_place_counts_and_two_like_faults_do_not_cancel() {
        let sealed = encrypt(&[1; 32], &[2; 64], 0, 1, b"plain");
        for count in [1, 2] {
            let mut other = sealed.clone();
            other[5..5 + count].iter_mut().for_each(|x| *x ^= 1);
            assert_eq!(decrypt(&[1; 32], &[2; 64], 0, 1, &other), Err(Abort::Link));
        }
        let lists = [(Kind::Nonces, [(1, 0), (0, 0), (2, 0)]), (Kind::Attempts, [(0, 0), (0, 2), (1, 0)])];
        for (kind, items) in lists {
            let items = items.to_vec();
            assert!(!Session { kind, plan: 1, roles: [0, 1, 2], message: Vec::new(), items }.valid());
        }
    }
}
