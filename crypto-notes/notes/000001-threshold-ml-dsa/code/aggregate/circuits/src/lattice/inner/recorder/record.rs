//! What the equations may do with the recorder. The verifier never computes in F_hf: each equation is a row
//! of the arithmetic table, which section 6 checks in the exponent.

use super::*;

impl Rec {
    /// A challenge from its nine squeezed words at offset c of CLEAR: a row of two product cells, ONE times
    /// the low half-words and 2^23 times the high ones.
    pub fn chal(&mut self, c: usize) -> Fv {
        let shift = match self.high_shift {
            Some(r) => r,
            None => self.konst_row(two(|_| 1 << LIMB)),
        };
        self.high_shift = Some(shift);
        let first = self.ncells() as u32;
        for (a, h) in [(0, 0), (shift, 1)] {
            self.product_cell(a, |v| Limb::Half(c + v, h))
        }
        let r = self.close_row(Class::Plain, first);
        self.id(Loc::Row(r))
    }
    /// Makes the row of a constant now, so that no loop makes it in one iteration alone.
    pub(crate) fn konst_first(&mut self, f: F) {
        self.konst_row(lift(f));
    }
    /// A value read from its five words at offset c of CLEAR, or a bit of s. It takes no row.
    pub fn read(&mut self, c: usize) -> Fv {
        self.id(Loc::Clear(c))
    }
    /// A scalar: the limb of the half-word at this bit of the words from offset c of CLEAR on. It takes no
    /// row.
    pub(crate) fn clear_field(&mut self, c: usize, bit: usize) -> Fv {
        assert!(bit.is_multiple_of(32), "a field is the low 23 bits of a half word");
        self.id(Loc::Field(c + bit / 64, (bit % 64) / 32))
    }
    /// A new row that holds the sum of the terms.
    pub fn row(&mut self, t: &[Term]) -> Fv {
        let r = self.record(Class::Plain, t);
        self.id(Loc::Row(r))
    }
    /// a b as a new row.
    pub fn mul(&mut self, a: Fv, b: Fv) -> Fv {
        self.row(&[Term::Prod(a, b)])
    }
    /// A check row: the sum of the terms is zero.
    pub fn check(&mut self, t: &[Term]) {
        self.record(Class::Check, t);
    }
    /// A link row of a kind and index; the link gives its value.
    pub fn link(&mut self, class: u8, index: u32) -> Fv {
        let (key, e) = (self.next_key(), self.ncells() as u32);
        self.rows.push(Row { class: Class::Link, site: None, cells: e..e, link: Some((class, index)), key });
        self.id(Loc::Row(self.rows.len() - 1))
    }
    /// The entry of EH for a key: the weight of the slot that holds its signature, or zero. R7 ties it to the
    /// bitmap.
    pub fn ehat(&mut self, key: usize) -> Fv {
        self.nkeys = self.nkeys.max(key + 1);
        self.id(Loc::Ehat(key))
    }
    /// A named loop of n iterations. The plan places the rows that one step of the body makes side by side.
    pub fn each<R>(
        &mut self,
        site: &'static str,
        n: usize,
        mut f: impl FnMut(&mut Self, usize) -> R,
    ) -> Vec<R> {
        self.sites.push(site);
        let inv = self.inv_n.len() as u32;
        self.inv_n.push(n as u32);
        let outer = self.cur;
        let o = (0..n)
            .map(|i| {
                self.cur = Some((inv, i as u32, 0));
                f(self, i)
            })
            .collect();
        self.cur = outer;
        self.sites.pop();
        o
    }
}
