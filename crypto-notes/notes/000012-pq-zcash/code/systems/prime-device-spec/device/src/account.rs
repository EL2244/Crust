//! Accounts, addresses and owner words, as far as they follow from an export (K1, K2, V5, V7, memo rules 1 and 2).
use crate::kem::{Kem, SecretKey};
use crate::prf::{hash, prf, Hasher};
use aes::cipher::{BlockCipherDecrypt, KeyInit};
use prime_ledger::check::{need, Checked, Refusal};
use prime_ledger::coin::{owner_word, Policy, Scheme as CoinScheme};
use prime_ledger::notes;
use prime_ledger::word::{from_bytes, to_bytes, Word, ZERO};

/// A set of KEM keys: the KEM and the number `g` of keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeySet {
    pub kem: Kem,
    pub g: u8,
}

/// The index `(0, KEM, g, j)` of the shown range.
pub fn shown_index(set: KeySet, j: &[u8; 16]) -> Word {
    let j = u128::from_le_bytes(*j);
    [j as u64, (j >> 64) as u64, set.kem as u64 | (set.g as u64) << 8, 0]
}

/// The index `(1, x)` of the change range. The top bit tells the ranges apart.
pub fn change_index(x: &Word) -> Word {
    [x[0], x[1], x[2], x[3] | 1 << 63]
}

pub fn in_change_range(index: &Word) -> bool {
    index[3] >> 63 == 1
}

/// What an account is called on its device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Who {
    Index(u8),
    Label(Word),
}

/// The viewing side of an account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Account {
    pub avk: Word,
    pub vr: Word,
}

/// The keys of one address.
pub struct Keys {
    pub beta: Word,
    pub ak: Word,
    pub nk: Word,
    pub pk: Word,
}

impl Account {
    pub fn new(alg: u8, t: u8, leaves: &[Word], vr: &Word) -> Account {
        Account { avk: notes::avk(alg, t as u64, &notes::seat_tree(leaves)[4][0], &notes::hv(vr)), vr: *vr }
    }

    pub fn keys(&self, index: &Word) -> Keys {
        let (beta, nk) = notes::address_secrets(&self.vr, index);
        let ak = notes::ak(&self.avk, &beta);
        Keys { beta, ak, nk, pk: notes::pk(&ak, &nk) }
    }

    fn incoming(&self) -> Word {
        prf("vr", &self.vr).int(0).finish()
    }

    pub fn outgoing(&self) -> Word {
        prf("vr", &self.vr).int(1).finish()
    }

    pub fn kem_key(&self, set: KeySet, i: u8) -> SecretKey {
        set.kem.keys(&prf("ik", &self.incoming()).int(1).int(set.kem as u64).int(set.g as u64).int(i as u64).array())
    }

    /// The number of the KEM key of the address `j`.
    pub fn kem_number(&self, set: KeySet, j: &[u8; 16]) -> u8 {
        let key: [u8; 32] = prf("ik", &self.incoming()).int(2).int(set.kem as u64).int(set.g as u64).array();
        let mut block = (*j).into();
        aes::Aes256::new(&key.into()).decrypt_block(&mut block);
        (u128::from_le_bytes(block.into()) % set.g as u128) as u8
    }

    /// The address `j` of the memo standard.
    pub fn address(&self, set: KeySet, j: &[u8; 16]) -> Address {
        let pk = self.keys(&shown_index(set, j)).pk;
        let ek = self.kem_key(set, self.kem_number(set, j)).ek;
        Address { kind: Kind::Note(set.kem), body: [j, &to_bytes(&pk)[..], &ek].concat() }
    }

    /// The address `j` of a suite with opaque memos, which is its `pk` alone.
    pub fn bare_address(&self, set: KeySet, j: &[u8; 16]) -> Address {
        Address { kind: Kind::Bare, body: to_bytes(&self.keys(&shown_index(set, j)).pk).to_vec() }
    }

    pub fn salt(&self, j: &Word) -> Word {
        prf("salt", &self.vr).word(&self.avk).word(j).finish()
    }

    /// V7: the owner word with index `j` under the account's policy for coins.
    pub fn owner(&self, policy: &Policy, j: &Word) -> Word {
        owner_word(&self.salt(j), &policy.word(), &ZERO)
    }
}

/// The policy of an account's coins.
pub fn coin_policy(t: u8, digests: Vec<Word>) -> Policy {
    Policy { scheme: CoinScheme::SlhDsa128f, t, least_height: 0, digests }
}

/// V7: the index of marked change.
pub fn marked_index(first_id: &Word) -> Word {
    hash("marked").word(first_id).finish()
}

/// The kind of an address: a coin, a note with its format, or a bare `pk` for opaque memos.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Coin,
    Note(Kem),
    Bare,
}

impl Kind {
    pub fn number(self) -> u8 {
        match self {
            Kind::Coin => 0,
            Kind::Note(kem) => kem as u8,
            Kind::Bare => 4,
        }
    }

    pub fn from_number(n: u8) -> Checked<Kind> {
        let all = [Kind::Coin, Kind::Bare].into_iter().chain(Kem::ALL.map(Kind::Note));
        all.into_iter().find(|k| k.number() == n).ok_or(Refusal("malformed"))
    }

    pub fn body_len(self) -> usize {
        match self {
            Kind::Note(kem) => 48 + kem.key_len(),
            _ => 32,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Address {
    pub kind: Kind,
    pub body: Vec<u8>,
}

pub const CHECKSUM: usize = 4;

impl Address {
    pub fn coin(owner: &Word) -> Address {
        Address { kind: Kind::Coin, body: to_bytes(owner).to_vec() }
    }

    pub fn fingerprint(&self, network: u32) -> Word {
        hash("fp").int(network as u64).int(self.kind.number() as u64).bytes(&self.body).finish()
    }

    fn checksum(&self, network: u32) -> [u8; CHECKSUM] {
        hash("checksum").int(network as u64).int(self.kind.number() as u64).bytes(&self.body).array()
    }

    /// The kind, the address and its checksum.
    pub fn encode(&self, network: u32) -> Vec<u8> {
        [&[self.kind.number()], &self.body[..], &self.checksum(network)].concat()
    }

    /// What a payer tests: lengths, the checksum and the KEM key.
    pub fn decode(bytes: &[u8], network: u32) -> Checked<Address> {
        let kind = Kind::from_number(*bytes.first().ok_or(Refusal("malformed"))?)?;
        if bytes.len() != 1 + kind.body_len() + CHECKSUM {
            return Err(Refusal("address.length"));
        }
        let (body, checksum) = bytes[1..].split_at(kind.body_len());
        let address = Address { kind, body: body.to_vec() };
        need("address.checksum", address.checksum(network) == checksum)?;
        if let Kind::Note(kem) = kind {
            need("address.key", kem.key_check(address.ek()))?;
        }
        Ok(address)
    }

    /// The `pk` of a note's address, or the owner word of a coin's.
    pub fn key(&self) -> Word {
        let at = if matches!(self.kind, Kind::Note(_)) { 16 } else { 0 };
        from_bytes(self.body[at..at + 32].try_into().unwrap())
    }

    pub fn j(&self) -> [u8; 16] {
        self.body[..16].try_into().unwrap()
    }

    pub fn ek(&self) -> &[u8] {
        &self.body[48..]
    }
}

/// One seat of a members' copy. The fields are byte strings until the device has tested their lengths.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Seat {
    pub number: u8,
    pub key: Vec<u8>,
    pub uw: Vec<u8>,
    pub part: Vec<u8>,
    /// The digest of the member's key for coins, under the annex Keys, and otherwise empty.
    pub coin: Vec<u8>,
}

/// The members' copy of a shared account.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Copy {
    pub label: Word,
    pub t: u8,
    pub seats: Vec<Seat>,
}

impl Copy {
    /// V3: the viewing root of a shared account.
    pub fn viewing_root(&self, network: u32, suite: &str, alg: u8) -> Word {
        let head = hash("shared vr").int(network as u64).bytes(suite.as_bytes()).word(&self.label).int(alg as u64);
        let seat = |h: Hasher, s: &Seat| h.bytes(&s.key).bytes(&s.uw).bytes(&s.part).bytes(&s.coin);
        self.seats.iter().fold(head.int(self.t as u64).int(self.seats.len() as u64), seat).finish()
    }
}

/// What leaves the device on an export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Export {
    pub suite: String,
    pub alg: u8,
    pub who: Who,
    pub account: Account,
    pub t: u8,
    /// The key's digest and the upgrade word at each seat.
    pub leaves: Vec<(Word, Word)>,
    /// The device's public key for coins.
    pub coin_key: Vec<u8>,
    /// The policy of the account's coins, if it can hold any.
    pub policy: Option<Policy>,
}

impl Export {
    pub fn single(&self) -> bool {
        matches!(self.who, Who::Index(_))
    }
}
