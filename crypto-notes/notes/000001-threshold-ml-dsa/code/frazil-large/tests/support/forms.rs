//! Lists by hand on the profile in which all prepare, and on that with absent holders.
#![allow(dead_code)]
use crate::common::World;
use crate::common::hand::{Hand, Items, READ, Run};
use frazil_large::coordinator::{entry, polynomial, xor};
use frazil_large::profile::Profile;
use frazil_large::view::{self, RELEASE};
use harness::seed::Seeds;
use large_engine::base::Wide;
use large_engine::points::{self, Element};

/// The profile and the preparers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// No holder may be absent.
    Base,
    /// With absent holders, all prepare, on two slots.
    All,
    /// With absent holders, the first five prepare, on one slot.
    Five,
}

pub const FORMS: [Form; 3] = [Form::Base, Form::All, Form::Five];
pub const ABSENT: [Form; 2] = [Form::All, Form::Five];

impl Form {
    /// As Hand::on. The profile of the world is then that of all holders on the slots of the batches.
    pub fn on(self, p: &Profile, rules: u64, seed: u64, size: usize) -> Hand {
        if self == Form::Base {
            return Hand::on(p, rules, seed, size);
        }
        let kept = if rules & READ == 0 { rules } else { 0 };
        let mut w = World::ideal(&p.with_absent(), Seeds::Run(seed), (kept | 1 << 63, 0)).small(size, size);
        w.seat(&(0..if self == Form::Five { 5 } else { p.terms.n }).collect::<Vec<_>>());
        let mut h = Hand::of(w, rules);
        h.w.p = h.w.p.on(h.w.here.terms.slots);
        h
    }

    /// As Hand::new.
    pub fn hand(self, rules: u64, seed: u64) -> Hand {
        self.on(&Profile::row(5, 7, 2).unwrap(), rules, seed, 24)
    }
}

/// The points of the first three signers on the polynomial that meets the one through x at the signers with the ranks
/// in fixed, and whose trace in slot 0 is higher by some amount.
pub fn moved(p: &Profile, signers: &[usize], x: &[Element], fixed: [usize; 2], by: u64) -> Vec<Element> {
    let mut nodes = view::nodes::<Wide>(p, &fixed.map(|i| signers[i]));
    nodes.push([0; 8]);
    let step = points::mul::<Wide>(&view::readers()[4], &points::constant(by));
    let weights = points::lagrange::<Wide>(&nodes, &view::nodes::<Wide>(p, &signers[..3]));
    (0..3).map(|j| view::combine(&[points::constant(1), weights[3 * j + 2]], &[x[j], step])).collect()
}

/// As Hand::release. With absent holders each signer is shown the sum of the terms for its key and the polynomial
/// through the three points, whose trace stands for the number.
pub fn release(
    h: &mut Hand,
    x: &Items,
    run: &mut Run,
    told: u64,
    shown: [Element; 3],
) -> Option<Vec<Vec<u8>>> {
    if !h.w.p.absent {
        return h.release(x, run, told, shown);
    }
    let (keys, values) = (xor(&run.sent, 0, 160), polynomial(&h.w.p, &run.signers, &shown));
    let each = |i: usize| entry(RELEASE, &x.names[0], &[&keys[32 * i..][..32], &values]);
    let answers = h.send(&run.signers, &each).ok()?;
    run.d = view::release(&run.d, 1, &values);
    run.split.iter_mut().flatten().for_each(|d| *d = view::release(d, 1, &values));
    Some(answers)
}

/// As Hand::play.
pub fn play(
    h: &mut Hand,
    x: &Items,
    signers: &[usize],
    message: &[u8],
) -> Option<(Run, u64, Option<Vec<u32>>)> {
    let mut run = h.list(x, signers, &[message]).ok()?;
    let coin = run.coin.clone();
    let told = h.number(x, &mut run, &[&coin]).ok()?;
    let shown = [run.points[0], run.points[1], run.points[2]];
    let answers = release(h, x, &mut run, told, shown)?;
    let z = h.unlock(x, &run, &answers, None);
    Some((run, told, z))
}
