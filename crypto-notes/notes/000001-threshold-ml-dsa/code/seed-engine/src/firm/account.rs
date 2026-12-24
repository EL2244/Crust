//! Accounts: a party proves rows in wires read at its own point. A holder's sheet has the points of all rows less
//! their public terms, and a shadow's sheet has these terms. The prover adds both.
mod course;
mod forms;
mod holder;
mod prover;
mod record;
mod rows;
mod shape;
mod sheet;
mod sides;

pub use holder::Decision;
pub use holder::answer;
pub use holder::decide;
pub use prover::Account;
pub use prover::prove;
pub use prover::rings;
pub use prover::signed;
pub use prover::summarize;
pub use record::Record;
pub use record::Sent;
pub use record::Unread;
pub use sheet::Sheet;

use super::Fault;
use super::certificate::marked;
use super::claims::Roster;
use super::claims::SIGNATURE_BYTES;
use super::claims::Signer;
use super::claims::Tag;
use super::fit;
use super::mirror::Mirror;
use super::mirror::copy;
use super::mirror::zeros;
use super::pads::Class;
use super::probe;
use super::rule::POWER;
use super::rule::SIGNED;
use super::rule::THETA;
use super::rule::TRUE_ROWS;
use super::rule::VEIL;
use super::tally;
use super::tally::lift;
use super::words;
use super::words::Ask;
use crate::Abort;
use crate::Set;
use crate::bundle::firm as loads;
use crate::check::prove::Book;
use crate::check::prove::COUNT;
use crate::check::prove::Grid;
use crate::check::prove::Piles;
use crate::check::prove::RINGS;
use crate::check::prove::Rows;
use crate::check::prove::Star;
use crate::check::prove::Told;
use crate::check::prove::lay;
use crate::fp;
use crate::fp::P;
use crate::fq::F;
use crate::gr;
use crate::gr::Element;
use crate::hash;
use crate::hash::Digest;
use crate::k::K;
use crate::keys::Keys;
use crate::keys::Terms;
use crate::lam::Lam;
use crate::large::Six;
use crate::program::Check;
use crate::program::Dot;
use crate::program::Form;
use crate::program::Line;
use crate::program::Place;
use crate::program::Plan;
use crate::program::Ring;
use crate::program::Step;
use crate::program::View;
use crate::program::Wire;
use crate::program::firm::Carry;
use crate::program::firm::Last;
use crate::program::firm::Load;
use crate::program::firm::Test;
use crate::program::firm::ask;
use crate::program::firm::class;
use crate::program::members;
use crate::relay::Relay;
use crate::rule;
use crate::run::Run;
use crate::run::firm::Phase;
use crate::small::Small;
use crate::store::Data;
use crate::store::Store;
use crate::terms;
use crate::terms::dot;
use crate::wire;
use course::*;
use forms::*;
use mldsa::keccak::Stream;
use record::*;
use rows::*;
use shape::*;
use sides::*;
use zeroize::Zeroize;

/// The most rows and products of a statement, the most bytes of a case and the most digests of a record.
pub const MOST: usize = 1 << 18;
/// See MOST.
pub const MOST_BYTES: usize = 1 << 18;
/// See MOST.
pub const MOST_VIEWS: usize = 1 << 10;
/// Bytes of stack that a call overwrites when it ends.
const STACK: usize = 1 << 19;

/// The names of the attempts of a run or an audit, and its record.
pub type Seen<'a> = (&'a [Digest], &'a Record);

#[cfg(feature = "lab")]
mod lab {
    use super::*;

    /// Changes the first inner value of a list, as a cheating prover does.
    pub fn bend(inner: &mut [Data; 1 + COUNT], lie: Option<usize>) {
        match (lie, lie.filter(|i| *i != 4).and_then(|i| inner.get_mut(if i > 4 { i - 1 } else { i }))) {
            (_, Some(Data::L(x))) if !x.is_empty() => x[0].0[0] ^= 1 << 16,
            (_, Some(Data::Large(x))) if !x.is_empty() => x[0] = x[0].plus(&Six::embed(1)),
            (_, Some(Data::Residues(x))) if !x.is_empty() => x[0] = fp::add(x[0], 1),
            (_, Some(Data::K(x))) if !x.is_empty() => x[0].0[0] ^= 1,
            (_, Some(Data::F(x))) if !x.is_empty() => x[0] = x[0].plus(&F::embed(1)),
            (_, Some(Data::P(x))) if !x.is_empty() => x[0] = x[0].plus(&P::embed(1)),
            _ => {}
        }
    }

    /// With the lie 4, picks x in K so that Delta is zero under the theta that reads no x.
    pub fn fit(out: &mut [u8], from: usize, h: &Digest, shape: &Shape, piles: &Piles, lie: Option<usize>) {
        if lie == Some(4) && !shape.blocks[0].is_empty() {
            let at = |x: K| piles.delta(0, &Data::K(vec![x]), true, &mut coins(&step(h, &[]))).k()[0];
            let (zero, one, mut b) = (at(K::ZERO), at(K::ONE), Vec::new());
            zero.times(&zero.plus(&one).inverse()).encode(&mut b);
            out[from..from + 32].copy_from_slice(&b);
        }
    }
}

/// A cheater's signed tail on its own sheet, with any digests and constants. It gives the rings too.
#[cfg(feature = "lab")]
pub fn forge(
    signer: &mut Signer,
    kid: &Digest,
    case: &[u8],
    sheet: &Sheet,
    seed: u64,
) -> Result<(Vec<u8>, Vec<Ring>), Abort> {
    let (shape, mut s) = (Shape::of(&sheet.book)?, hash::oracle("lab/forge", &[&seed.to_le_bytes()]));
    let (mut out, mut h, mut rings) =
        (shape.head(sheet.j).to_vec(), vec![0; 64 * (shape.levels + 3)], Vec::new());
    s.squeeze(&mut h);
    out.extend_from_slice(&sheet.form());
    out.extend_from_slice(&h);
    for &i in &shape.rings {
        rings.push(RINGS[i]);
        for _ in 0..1 + !shape.blocks[i].is_empty() as usize {
            let one = [
                Data::K(vec![K::draw(&mut s)]),
                Data::F(vec![F::draw(&mut s)]),
                Data::P(vec![P::draw(&mut s)]),
            ];
            put(&mut out, RINGS[i], &one[i]);
        }
    }
    let on = summary(kid, case, &out);
    out.extend_from_slice(&signer.sign(kid, Tag::Summary, &on, &[]));
    Ok((out, rings))
}
