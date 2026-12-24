//! The ring check (aggregate-inner-proof.md, section 5): the numbers of a key's rows and of the link rows,
//! and, in the builds with the feature wide, the clear items and the program of equations that the arithmetic
//! table holds.

use crate::lattice::set::K;
use crate::lattice::set::L;

#[cfg(feature = "wide")]
mod program;
#[cfg(feature = "wide")]
pub use program::*;

/// A key's rows in half 0: R[5 k + a], R[30 + k] and R[36] = tr.
pub const NP: usize = K * L + K + 1;
/// A coefficient's index is u = 64 h + l, with l < LO = 2^HB and h < HI.
pub const HB: usize = 6;
/// The values of l.
pub const LO: usize = 1 << HB;
/// The values of h.
pub const HI: usize = 256 / LO;
/// The key table's columns (c, h) of the 37 rows of half 0.
pub const KCOLS: usize = NP * HI;
/// The segments m of the link rows LS (aggregate-inner-proof.md, section 5): lo_0 to lo_4, c, dg_10, y_0 to
/// y_5, tr and hi_0 to hi_4. SEG_C is c's.
pub const SEG_C: usize = L;
/// The first segment of y.
pub const SEG_Y: usize = L + 2;
/// The segment of tr.
pub const SEG_TR: usize = L + 2 + K;
/// The first segment of hi.
pub(crate) const NSEG: usize = L + 3 + K;
/// The segments of LS. The rows LK follow them in the link block.
pub const SEGMENTS: usize = NSEG + L;
/// The segment of dg_10.
pub const SEG_HC: usize = L + 1;
/// The first segment of hi.
pub const SEG_HI: usize = NSEG;
/// The offset of z's segments: Z = z + ZOFF.
#[cfg(feature = "wide")]
pub(crate) const ZOFF: u32 = crate::lattice::set::Z_OFF;
/// The classes of link rows: LS[m][l] has index l + 64 m, and LK[l][v] index l + 64 v.
pub const CLASS_LS: u8 = 0;
/// The class of the rows LK.
#[cfg(feature = "wide")]
pub(crate) const CLASS_LK: u8 = 1;
/// The class of the rows that hold the keys of unregistered slots (unregistered-keys.md, section 5): LA[a][u]
/// has index u + 256 a.
pub const CLASS_LA: u8 = 2;
