//! An ideal dealer, for tests and measurements of the votes. It knows all secrets and wipes few, so no
//! deployment may use it.
use crate::holding::{Holding, carry, put_elements, put_share};
use crate::lock::value_at;
use crate::setting::{KEY_FIRST, KEY_SECOND, LOCKS, NONCE_FIRST, Setting};
use crate::steer::Steer;
use crate::table::{Table, Terms, extension};
use crate::{Abort, PK_LEN, label};
use mldsa::ring::{add_assign, lifted};
use mldsa::sign::split_public;
use mldsa::{Set, Xof};
use nilas::draw::{self, Weights};
use nilas::hash::g;
use nilas::list::Basis;
use nilas::vector::{K, L, VecK, VecL, add_rotated, add_rotated_bits, dec_vector, enc_vector, image};
use quorum_lock::field::{Elem, ZERO};
use range_keys::hash::g_values;
use range_keys::share::{blend, lagrange};
use zeroize::Zeroizing;

/// The bytes of a holding.
pub type Stored = Zeroizing<Vec<u8>>;

/// The dealer of one session.
pub struct Dealer {
    setting: Setting,
    basis: Basis,
    steer: Steer,
    seed: Zeroizing<[u8; 32]>,
    note: Vec<u8>,
    first: u64,
    span: usize,
    /// The weights from the slots and the first f parties to each party.
    spread: Vec<Vec<u32>>,
    extend: Vec<Vec<u32>>,
}

/// What the dealer makes for one view.
pub struct View {
    /// The entry of the table.
    pub entry: Vec<u8>,
    /// The record of each party.
    pub records: Vec<Vec<u8>>,
}

impl Dealer {
    /// The dealer of the views from first on, with span views for each key. The base is the first T parties.
    pub fn new(
        setting: &Setting,
        domain: &[u8; 32],
        seed: &[u8; 32],
        note: &[u8],
        first: u64,
        span: usize,
    ) -> Dealer {
        let stem = Xof::labelled(b"freshet/ideal").with(seed).with(domain).with(&[setting.n as u8]);
        let seed = stem.with(&first.to_be_bytes()).with(&(span as u64).to_be_bytes()).with(note).digest32();
        let basis = Basis::under(b"freshet/rho", domain);
        let mut points = Vec::new();
        for s in 0..setting.slots {
            points.push(setting.slot(s));
        }
        for i in 0..setting.f {
            points.push(i as u32 + 1);
        }
        let mut spread = Vec::new();
        let mut base = Vec::new();
        for i in 0..setting.n {
            spread.push(lagrange(&points, i as u32 + 1));
            if i < setting.t {
                base.push(i as u32 + 1);
            }
        }
        let extend = extension(setting, &base);
        let (steer, seed, note) = (Steer::new(&basis.a), Zeroizing::new(seed), note.to_vec());
        Dealer { setting: setting.clone(), steer, basis, seed, note, first, span, spread, extend }
    }

    fn input(&self, kind: u8, number: usize, lot: usize) -> Vec<u8> {
        let mut input = self.seed.to_vec();
        input.push(kind);
        input.extend_from_slice(&(number as u32).to_be_bytes());
        input.push(lot as u8);
        input
    }

    /// Adds the first part of a lot to x, and gives its image.
    fn lot(&self, input: &[u8], one: &Weights, two: &Weights, x: &mut VecL) -> VecK {
        let first = draw::length(one, L);
        let bytes = g(b"freshet/ideal-lot", input, first + draw::length(two, K));
        let mut x1 = [[0; 256]; L];
        let mut x2 = [[0; 256]; K];
        draw::vector(&bytes, 0, one, &mut x1, L);
        draw::vector(&bytes, first, two, &mut x2, K);
        for r in 0..L {
            add_assign(&mut x[r], &lifted(&x1[r]));
        }
        image(&self.basis.a, &x1, &x2)
    }

    /// The packed shares of x, for each party.
    fn share(&self, input: &[u8], x: &VecL) -> Vec<Vec<u32>> {
        let s = &self.setting;
        let len = 256 * s.groups;
        let mut rows = vec![vec![0; len]; s.slots];
        for r in 0..L {
            rows[r % s.slots][256 * (r / s.slots)..256 * (r / s.slots + 1)].copy_from_slice(&x[r]);
        }
        let free = g_values(b"freshet/ideal-share", input, 0, len * s.f).1;
        for j in 0..s.f {
            rows.push(free[len * j..len * (j + 1)].to_vec());
        }
        let mut out = Vec::new();
        for i in 0..s.n {
            out.push(blend(&rows, &self.spread[i], 0, len));
        }
        out
    }

    /// Key k and its shares.
    fn key(&self, k: usize) -> (Vec<u8>, Vec<Vec<u32>>) {
        let mut x = [[0; 256]; L];
        let mut t = [[0; 256]; K];
        for lot in 0..self.setting.f + 1 {
            let part = self.lot(&self.input(0, k, lot), &KEY_FIRST, &KEY_SECOND, &mut x);
            add_rotated(&mut t, &part, 0);
        }
        ct::open_slice(&t);
        let mut pk = vec![0; PK_LEN];
        split_public(Set::MlDsa65, &self.basis.rho, &mut t, &mut pk);
        (pk, self.share(&self.input(0, k, 0), &x))
    }

    /// The rows of all parties for one polynomial in two variables.
    fn rows(&self, input: &[u8]) -> Vec<Vec<Elem>> {
        let s = &self.setting;
        let values = g_values(b"freshet/ideal-lock", input, 0, 9 * s.t * (s.f + 1)).1;
        let mut by_power = vec![vec![ZERO; s.t]; s.f + 1];
        let mut rows = vec![vec![ZERO; s.f + 1]; s.n];
        for e in 0..s.f + 1 {
            for b in 0..s.t {
                by_power[e][b].copy_from_slice(&values[9 * (s.t * e + b)..9 * (s.t * e + b + 1)]);
                rows[b][e] = by_power[e][b];
            }
            for j in s.t..s.n {
                rows[j][e] = carry(&by_power[e], &self.extend[j + 1]);
            }
        }
        rows
    }

    /// The view at this place, whose nonce has the same number. shifts is the number of exponents b to try.
    pub fn view(&self, place: usize, shifts: u16) -> View {
        let s = &self.setting;
        let mut x = [[0; 256]; L];
        let mut sum = [[0; 256]; K];
        for lot in 0..s.f + 1 {
            let part = self.lot(&self.input(1, place, lot), &NONCE_FIRST, &s.nonce_second, &mut x);
            add_rotated_bits(&mut sum, &enc_vector(&part, s.bits), 0, s.bits);
        }
        ct::open_slice(&sum);
        let mut entry = Vec::new();
        self.steer.entry(place as u32, &dec_vector(&sum, s.bits), shifts).put(&mut entry);
        let shares = self.share(&self.input(1, place, 0), &x);
        let mut locks = Vec::new();
        for k in 0..LOCKS {
            locks.push(self.rows(&self.input(2, place, k)));
        }
        let mut records = Vec::new();
        for i in 0..s.n {
            let mut record = Vec::with_capacity(s.record_len());
            for k in 0..LOCKS {
                put_elements(&mut record, &locks[k][i]);
            }
            for k in 0..LOCKS {
                for b in 0..s.t {
                    put_elements(&mut record, &[value_at(&locks[k][b], i + 1)]);
                }
            }
            put_share(&mut record, &shares[i]);
            records.push(record);
        }
        View { entry, records }
    }

    /// The table and the holdings of all parties, from the views in their order.
    pub fn close(self, views: &[View]) -> Result<(Vec<u8>, Vec<Stored>), Abort> {
        let (s, first, span) = (&self.setting, self.first, self.span);
        if self.note.len() > 255 {
            return Err(Abort::Malformed);
        }
        let mut keys = Vec::new();
        let mut shares = vec![Vec::new(); s.n];
        for k in 0..Terms::count(s, first, views.len(), span)? {
            let (pk, parts) = self.key(k);
            keys.extend_from_slice(&pk);
            for i in 0..s.n {
                shares[i].extend_from_slice(&parts[i]);
            }
        }
        let terms = Terms { note: self.note.clone(), first, views: views.len(), span, keys };
        let mut base = Vec::new();
        for b in 0..s.t {
            base.push(b as u8 + 1);
        }
        let mut entries = Vec::new();
        for v in 0..views.len() {
            entries.extend_from_slice(&views[v].entry);
        }
        let table = Table::encode(&[0; 64], &terms, &base, &entries);
        let tab = label::table(s.n, &table);
        let mut holdings = Vec::new();
        for i in 0..s.n {
            let seed = Xof::labelled(b"freshet/ideal-seed").with(&self.input(3, i, 0)).digest32();
            let mut holding = Holding::head(i + 1, &tab, &seed, &shares[i]);
            for v in 0..views.len() {
                holding.extend_from_slice(&views[v].records[i]);
            }
            holdings.push(holding);
        }
        Ok((table, holdings))
    }
}
