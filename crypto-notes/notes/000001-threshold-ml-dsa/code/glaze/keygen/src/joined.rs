//! Versions 2 and 4, for rows of the joined form. The modules list and params stand in for those of glaze and
//! serve versions 1, 2 and 4. The numbers of the rows keep version 1 apart.
use crate::class::Class;
use glaze::key;
use glaze::params::Row;
use glaze::ring::Int;
use glaze_joined::keys;
use glaze_joined::rows;
use glaze_joined::wire::prime;

/// The least widths of a key, in thousandths, for which key generation is priced.
const NARROWEST: [i64; 2] = [700, 450];

/// Bits of the grid of a key in the late form.
pub(crate) const GRID: u32 = glaze_joined::grid::BITS;

/// Whether a rest on the grid passes the check at each listed row of this size.
pub(crate) fn passes(class: &Class, size: usize, rest: &[Int]) -> bool {
    let (rest, mut good) = (key::Rest { x: rest.to_vec(), scale: class.scale() << GRID }, true);
    for x in 0..class.rows.len() {
        if class.rows[x].signers == size {
            good = good
                && class.list.whole(class.rows[x].number).is_some_and(|r| keys::design(&r, &rest).is_ok());
        }
    }
    good
}

/// The row of the joined form under this number, if version 2 admits it. It admits no row on groups.
fn whole(number: u8) -> Option<rows::Row> {
    rows::row(number)
        .filter(|r| r.core.widths[0] >= NARROWEST[0] && r.core.widths[1] >= NARROWEST[1] && r.groups[0] == 0)
}

/// Whether a rest that passed the key check is too short for a row of the joined form.
pub(crate) fn thin(row: &Row, rest: &key::Rest) -> bool {
    whole(row.number).is_some_and(|r| keys::thin(&r, rest))
}

/// The centred residue modulo the prime of the responses.
pub(crate) fn centre(x: &mut [Int]) {
    let half = rows::RESPONSE_PRIME / 2;
    for j in 0..x.len() {
        for c in 0..256 {
            x[j][c] = prime::reduce_signed(x[j][c].wrapping_add(half)) as i64 - half;
        }
    }
}

/// The numbers of the key check.
pub(crate) mod params {
    pub use glaze::params::Row;

    pub fn derive(row: &Row) -> glaze::params::Derived {
        match super::whole(row.number) {
            Some(r) => super::rows::follows(&r).check,
            None => glaze::params::derive(row),
        }
    }
}

/// Rows, records and lists.
pub mod list {
    use super::{Row, keys, rows, whole};
    #[cfg(test)]
    pub(crate) use glaze::list::ROWS;
    pub(crate) use glaze::list::{mask, scale};
    use glaze_joined::form::{Form, LATE};

    pub(crate) fn row(number: u8) -> Option<Row> {
        glaze::list::row(number).or(whole(number).map(|r| r.core))
    }

    /// The rows and sets that a key may sign at.
    #[derive(Clone)]
    pub enum List {
        /// Version 1.
        Centred(glaze::list::List),
        /// Versions 2 and 4.
        Joined(keys::List),
    }

    impl List {
        /// CheckList, in the version of the first row.
        pub(crate) fn new(first: &Row, rows: &[u8], sets: &[u32]) -> Option<List> {
            match whole(first.number) {
                Some(_) => keys::List::new(rows, sets).map(List::Joined),
                None => glaze::list::List::new(first, rows, sets).map(List::Centred),
            }
        }

        /// CheckList in version 4. store::formed::read refuses the rows 221 to 225 off the grid. Keys of the
        /// tossed form take version 2.
        pub(crate) fn formed(form: Form, rows: &[u8], sets: &[u32]) -> Option<List> {
            if form.tossed() { None } else { keys::List::formed(form, rows, sets).map(List::Joined) }
        }

        /// A listed row of the joined form, in the form of the list.
        pub(crate) fn whole(&self, number: u8) -> Option<rows::Row> {
            if self.grid() == 0 {
                whole(number)?;
            }
            self.joined()?.row(number)
        }

        /// A row of version 1, listed or not, or else a listed row of the joined form.
        pub(crate) fn row(&self, number: u8) -> Option<Row> {
            glaze::list::row(number).or(self.whole(number).map(|r| r.core))
        }

        /// The record of a listed row. From version 2 on the variance of a rest follows it.
        pub(crate) fn record(&self, row: &Row) -> Vec<u8> {
            match self.whole(row.number) {
                Some(r) => [rows::record(&r), rows::rest_variance(&r).to_le_bytes().to_vec()].concat(),
                None => glaze::list::record(row).to_vec(),
            }
        }

        /// Bits of the grid on which pieces and noises lie.
        pub(crate) fn grid(&self) -> u32 {
            if self.joined().is_some_and(|l| l.form().kind == LATE) { super::GRID } else { 0 }
        }

        /// The numbers of the rows.
        pub fn rows(&self) -> &[u8] {
            match self {
                List::Centred(list) => list.rows(),
                List::Joined(list) => list.rows(),
            }
        }

        /// The listed sets; none stand for all sets of the listed sizes.
        pub fn sets(&self) -> &[u32] {
            match self {
                List::Centred(list) => list.sets(),
                List::Joined(list) => list.sets(),
            }
        }

        pub(crate) fn serves(&self, row: &Row, set: &[usize]) -> bool {
            match self {
                List::Centred(list) => list.serves(row, set),
                List::Joined(list) => self.whole(row.number).is_some_and(|r| list.serves(&r, set)),
            }
        }

        /// The list of a key of version 1.
        pub fn centred(&self) -> Option<&glaze::list::List> {
            match self {
                List::Centred(list) => Some(list),
                List::Joined(_) => None,
            }
        }

        /// The list of a key of version 2 or 4.
        pub fn joined(&self) -> Option<&keys::List> {
            match self {
                List::Centred(_) => None,
                List::Joined(list) => Some(list),
            }
        }
    }
}
