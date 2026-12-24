//! Notes, families, invoices and the credit rule (Sections C, F.1 and H).

use crate::field::*;
use crate::oracle::*;
use crate::params::*;
use crate::seed_tree::*;
use crate::signature::SigningKey;
use crate::table::Row;
use crate::wire::bytes;

pub type Tag = [u64; 2];

#[derive(Clone, PartialEq)]
pub struct Invoice {
    pub alpha: [L; 3],
    pub credit_key: Digest,
    /// zero, and unused, outside the seeded variant
    pub nonce: Digest,
}

/// What the ledger posts beside a row.
#[derive(Clone, Copy, Default, PartialEq)]
pub struct Side {
    pub tag: Tag,
    pub nonce: Digest,
}

pub fn x_of(h: &Digest) -> [L; 3] {
    challenge(Type::X, 0, h, 0, 0).unwrap().triple()
}

pub fn tag(credit_key: &Digest, row: &Row) -> Tag {
    expand(Type::Tag, 0, &[bytes(credit_key), bytes(row)]).words()
}

/// The row that pays value to the invoice at chi.
pub fn row_on(alpha: &[L; 3], value: u64, chi: &[L; 3]) -> Row {
    std::array::from_fn(|c| if c < 3 { chi[c] } else { alpha[c - 3] + chi[c - 3] * value })
}

/// The nullifier: the root over the copies, hashed with a public key in the seeded variant.
pub fn nullifier(root: Digest, key: Option<Digest>) -> Digest {
    key.map_or(root, |k| hash(Type::Nullifier, 0, &[bytes(&root), bytes(&k)]))
}

#[derive(Clone)]
pub struct Note {
    pub mu: [L; 3],
    pub h: Digest,
    pub invoice: Invoice,
    /// the tree over the digests l, and the position of each copy in it
    pub copies: Tree,
    pub position: Vec<u8>,
    pub key: Option<SigningKey>,
    /// the index and value of the credited row
    pub credit: Option<(usize, u64)>,
}

impl Note {
    /// The credit rule: the row has the tag and lies on the note's line. The largest value wins.
    pub fn offer(&mut self, index: usize, row: &Row, side: &Side) -> bool {
        if side.tag != tag(&self.invoice.credit_key, row) || row[0] == ZERO {
            return false;
        }
        let v = (row[3] - self.invoice.alpha[0]) * row[0].inv();
        let chi = [row[0], row[1], row[2]];
        let on_line = v.1 == 0 && v.0 >> 52 == 0 && row_on(&self.invoice.alpha, v.0, &chi) == *row;
        if on_line && self.credit.is_none_or(|c| c.1 < v.0) {
            self.credit = Some((index, v.0));
        }
        on_line
    }
}

/// Notes that share k seed trees.
#[derive(Clone)]
pub struct Family {
    /// iv and root of each tree
    pub trees: Vec<(Digest, Digest)>,
    /// the label of each note on each tree
    pub labels: Vec<Vec<u8>>,
    pub notes: Vec<Note>,
    /// the trees before this one are opened
    pub opened: usize,
}

impl Family {
    pub fn new(coins: &mut Answer, size: usize) -> Family {
        assert!(size <= FAMILY);
        Family::from(size, NO_DIGEST, None, &mut |_| crate::oracle::coins(&coins.words()))
    }

    /// A note of the seeded variant, whose random values are G_s(seed, nonce, name).
    pub fn seeded(seed: &Digest, nonce: &Digest) -> Family {
        let key = SigningKey::from_seed(&derive(seed, nonce, 3).words());
        Family::from(1, *nonce, Some(key), &mut |name| derive(seed, nonce, name))
    }

    fn from(size: usize, nonce: Digest, key: Option<SigningKey>, random: &mut dyn FnMut(u32) -> Answer) -> Family {
        let credit_keys: Vec<Digest> = (0..size).map(|_| random(0).words()).collect();
        let mu: Vec<[L; 3]> = (0..size).map(|_| random(1).triple()).collect();
        let mut r = random(2);
        let trees: Vec<(Digest, Digest)> = (0..COPIES).map(|_| (r.words(), r.words())).collect();
        let labels: Vec<Vec<u8>> = (0..COPIES).map(|_| r.order(size)).collect();
        let mut digests = vec![vec![NO_DIGEST; COPIES]; size];
        let positions: Vec<Vec<u8>> = (0..size).map(|_| r.order(COPIES)).collect();
        for (c, &(iv, root)) in trees.iter().enumerate() {
            let tree = SeedTree::from_root(iv, root);
            let hc = tree.hc();
            for n in 0..size {
                let corrections = tree.commit(labels[c][n], &mu[n]).0;
                digests[n][positions[n][c] as usize] = copy_digest(&hc, labels[c][n], &corrections);
            }
        }
        let note = |n: usize| {
            let copies = Tree::new(Name::Note, digests[n].clone());
            let h = nullifier(copies.root(), key.as_ref().map(|k| k.public()));
            let x = x_of(&h);
            let invoice =
                Invoice { alpha: std::array::from_fn(|c| mu[n][c] + x[c]), credit_key: credit_keys[n], nonce };
            Note { mu: mu[n], h, invoice, copies, position: positions[n].clone(), key: key.clone(), credit: None }
        };
        Family { notes: (0..size).map(note).collect(), trees, labels, opened: 0 }
    }
}

fn derive(seed: &Digest, nonce: &Digest, name: u32) -> Answer {
    expand(Type::Seeded, name, &[bytes(seed), bytes(nonce)])
}

/// A wallet's state: its notes, the trees that it has opened and the invoices that it has paid.
pub struct Wallet {
    pub seed: Digest,
    pub coins: Answer,
    pub families: Vec<Family>,
    pub paid: Vec<[L; 3]>,
}

impl Wallet {
    pub fn new(seed: Digest, coins: Answer) -> Wallet {
        Wallet { seed, coins, families: vec![], paid: vec![] }
    }
    /// Makes a family, or one seeded note under a fresh nonce, and returns its number.
    pub fn issue(&mut self, seeded: bool, size: usize) -> usize {
        let family = match seeded {
            true => Family::seeded(&self.seed, &self.coins.words()),
            false => Family::new(&mut self.coins, size),
        };
        self.families.push(family);
        self.families.len() - 1
    }
    /// Offers a new row to every note.
    pub fn receive(&mut self, index: usize, row: &Row, side: &Side) {
        for note in self.families.iter_mut().flat_map(|f| &mut f.notes) {
            note.offer(index, row, side);
        }
    }
    /// A seeded wallet that has kept only its seed tests a row with two calls, and rebuilds the
    /// note if the tag matches. Further rows under the same nonce go to the same note.
    pub fn recover(&mut self, index: usize, row: &Row, side: &Side) {
        if side.tag != tag(&derive(&self.seed, &side.nonce, 0).words(), row) {
            return;
        }
        if let Some(family) = self.families.iter_mut().find(|f| f.notes[0].invoice.nonce == side.nonce) {
            family.notes[0].offer(index, row, side);
            return;
        }
        let mut family = Family::seeded(&self.seed, &side.nonce);
        if family.notes[0].offer(index, row, side) {
            self.families.push(family);
        }
    }
}
