//! A second run for the check of secrets (CT_EXAMPLE=ct-faults bash ct.sh glaze-groups): the refusals that only a failed
//! draw or a fault reaches. It reads the source by path, and stands in for the sampler, the steps on shares and the key
//! check, each of which gives its true value but in the planned calls.
extern crate gauss as sampler;
extern crate glaze_joined as joined;
extern crate self as gauss;
extern crate self as glaze_joined;
#[allow(dead_code)]
#[path = "../src/class.rs"]
mod class;
#[allow(dead_code)]
#[path = "../src/copies.rs"]
mod copies;
#[allow(dead_code)]
#[path = "../src/deal.rs"]
mod deal;
#[allow(dead_code)]
#[path = "../src/rests.rs"]
mod rests;
#[allow(dead_code)]
#[path = "../src/sets.rs"]
mod sets;
#[path = "../src/shamir.rs"]
mod shares;
#[allow(dead_code)]
#[path = "../src/store.rs"]
mod store;

use class::Class;
use deal::Deal;
use joined::{form, install, rows, wire};
use rests::{Fail, Job};
use sampler::{Block, Poly};
use std::cell::Cell;
use store::Refused;

#[derive(Clone, Copy, PartialEq)]
enum Fault {
    Draw,
    Point,
    Degree,
    Range,
    Share,
    Kappa,
    Phi,
    Rest,
}

thread_local! {
    /// The planned fault, and the count of calls of its kind before the last one that it counts.
    static PLAN: Cell<Option<(Fault, usize)>> = const { Cell::new(None) };
}

/// The count of calls that are left after this one, if the fault is planned.
fn left(fault: Fault) -> Option<usize> {
    let later = PLAN.get().filter(|p| p.0 == fault)?.1;
    PLAN.set(later.checked_sub(1).map(|x| (fault, x)));
    Some(later)
}

/// A call under a fault, which must come.
fn under<T>(fault: Fault, later: usize, call: impl FnOnce() -> T) -> T {
    PLAN.set(Some((fault, later)));
    let out = ct::watch_stack((fault as usize, later), call);
    assert!(PLAN.get().is_none());
    out
}

struct Shape(sampler::Shape);

impl Shape {
    fn new(one: (u64, u64), two: (u64, u64), l: usize, k: usize) -> Shape {
        Shape(sampler::Shape::new(one, two, l, k))
    }

    fn blocks(&self) -> usize {
        self.0.blocks()
    }

    fn sample(&self, blocks: &[Block], one: &mut [Poly], two: &mut [Poly]) -> bool {
        self.0.sample(blocks, one, two) & (left(Fault::Draw) != Some(0))
    }
}

mod shamir {
    pub use crate::shares::weight;
    use crate::{Fault, left};

    pub fn scaled(share: &[[u32; 256]], factor: u32, polys: usize) -> Vec<glaze::ring::Int> {
        let mut out = crate::shares::scaled(share, factor, polys);
        out[6][255] ^= (left(Fault::Share) == Some(0)) as i64;
        out
    }

    /// Degree drops one polynomial of the coefficient in each call that it counts.
    pub fn step(acc: &mut [[u32; 256]], i: usize, next: &[[u32; 256]]) {
        crate::shares::step(acc, i, next);
        if left(Fault::Degree).is_some() {
            acc[3] = ct::secret([0; 256]);
        }
        acc[6][255] ^= (left(Fault::Point) == Some(0)) as u32;
        let lift = joined::rows::RESPONSE_PRIME as u32 * (left(Fault::Range) == Some(0)) as u32;
        acc[6][255] = acc[6][255].wrapping_add(lift);
    }
}

mod keys {
    use crate::{Fault, left};
    use glaze::key::{KeyCheck, Rest, Tested};
    pub use joined::keys::*;

    pub fn tested(row: &joined::rows::Row, rest: Rest) -> Result<Box<Tested>, KeyCheck> {
        let mut out = joined::keys::tested(row, rest)?;
        out.kappa[5] ^= (left(Fault::Kappa) == Some(0)) as i64;
        out.phi[200] ^= (left(Fault::Phi) == Some(0)) as i128;
        Ok(out)
    }

    pub fn checked(g: &[u8; 64], list: &List, mut e: Entry) -> Result<Key, Load> {
        let factor = 1 + (left(Fault::Rest) == Some(0)) as i64;
        e.rest.iter_mut().flatten().for_each(|x| *x = x.wrapping_mul(factor));
        joined::keys::checked(g, list, e)
    }
}

const SET: [usize; 7] = [0, 1, 2, 3, 4, 5, 6];

fn main() {
    let class = |sets| Class::of(&keys::List::new(&[148], sets).expect("a list")).expect("a class");
    let (listed, all) = (class(&[127]), class(&[]));
    let fresh = harness::seed::Seeds::Fixed("glaze-groups/ct").get("deal", 0, 0);
    let deal = |class| Deal::new(class, &[5; 64], &fresh);
    // The noise and the copy of a part, a share off the polynomial, and a degree that is too low.
    for (fault, later) in [(Fault::Draw, 0), (Fault::Draw, 3), (Fault::Point, 69), (Fault::Degree, 9)] {
        assert!(under(fault, later, || deal(&listed)).is_none());
    }
    let (walked, made) = (deal(&all).expect("a deal"), deal(&listed).expect("a deal"));
    assert!(under(Fault::Draw, 20, || walked.table(0)).err() == Some(Fail::Draw));
    let table = walked.table(0).expect("a table");
    assert_eq!(under(Fault::Draw, 1, || table.check(Job::From(1 << 6))), Err(Fail::Draw));
    let table = made.table(0).expect("a table");
    assert_eq!(under(Fault::Draw, 0, || table.check(Job::Set(127))), Err(Fail::Draw));
    drop(table);
    let passes = SET.map(|i| made.table(i).and_then(|t| t.check(Job::Set(127))).expect("a pass"));
    // In finish: a draw of a table, of a sum and of a rest, and a store that refuses its share.
    for later in [3, 50, 75] {
        let again = deal(&listed).expect("a deal");
        assert!(under(Fault::Draw, later, || again.finish(&passes)).is_none());
    }
    let lifted = under(Fault::Range, 65, || deal(&listed)).expect("the residues add up");
    assert!(ct::watch_stack((Fault::Range as usize, 0), || lifted.finish(&passes)).is_none());
    let stores = made.finish(&passes).expect("stores");
    for later in [3, 50, 75] {
        assert!(under(Fault::Draw, later, || stores[0].drawn()).err() == Some(Refused::Faulty));
    }
    let drawn = stores[0].drawn().expect("a table");
    let faults = [Fault::Draw, Fault::Share, Fault::Kappa, Fault::Phi, Fault::Rest].map(|x| (x, 0));
    for (fault, later) in faults.into_iter().chain([(Fault::Share, 1)]) {
        assert!(under(fault, later, || drawn.key(148, &SET)).err() == Some(Refused::Faulty));
    }
    assert!(drawn.key(148, &SET).is_ok());
    println!("each refusal came");
}
