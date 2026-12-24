//! The public programs of key generation in Frazil for large groups, calls at several holders, and the test of a key.
#![allow(dead_code)]
use frazil::tables::{self, Gates, Table};
use frazil_large::Abort;
use frazil_large::batch::Builder;
use frazil_large::key::Group;
use frazil_large::profile::Profile;
use large_engine::base::Ring;
use large_engine::program::{Form, Plan, Program, Shape, Star, To};

const S1: usize = 1280;
const BOTH: usize = 2816;

/// One call at each of these holders, side by side.
pub fn at<T: Send>(
    all: &mut [T],
    who: &[usize],
    call: impl Fn(usize, &mut T) -> Result<Vec<u8>, Abort> + Sync,
) -> Result<Vec<(usize, Vec<u8>)>, Abort> {
    std::thread::scope(|s| {
        let start = |(j, x)| {
            let call = &call;
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, move || Ok((j, call(j, x)?)))
                .unwrap()
        };
        let runs: Vec<_> = all.iter_mut().enumerate().filter(|x| who.contains(&x.0)).map(start).collect();
        runs.into_iter().map(|x| x.join().unwrap()).collect()
    })
}

/// Whether this s_1 signs a new message under the stock verifiers.
pub fn signs(group: &Group, s: &[i64]) -> bool {
    let t = seed_engine::wire::take_residues(&group.encode()[165..], 1536).unwrap();
    let s: Vec<_> = s.iter().map(|&x| mldsa::ring::reduce_signed(x)).collect();
    attacks_frazil::forges(group.pk(), t.as_chunks().0.try_into().unwrap(), &s)
}

/// The program of the first batch of key generation, with all holders preparing.
pub fn first(p: &Profile) -> Plan {
    let (a, b) = (855_175_710_492, 977_343_669_134);
    let cells = [[(a, 7); 3], [(a, 8); 3], [(a, 7), (b, 8), (0, 8)]].concat();
    let nine = Table { bits: 40, cells: cells.into_iter().chain((0..7).map(|i| (0, i))).collect() };
    let (mut c, count, mut products) =
        (Builder(Program::new(&p.terms)), 2816usize.div_ceil(p.values()), Vec::new());
    let (fair, linear) = (c.bits(44, count), |w| Form { linear: Some(w), ..Form::default() });
    let sums = tables::alias(&mut c, &nine, &tables::digits(4), &fair[..4], &fair[4..]);
    c.lift((Ring::Wide, 0, count), sums, None, &mut products);
    let packed = c.0.keep(Form { products, ..Form::default() });
    let all = c.0.keep_values(linear(packed), To::Equal);
    let equal = c.0.part(all, 0, 2816);
    let s = c.0.sum(&[(equal, 1)], 4u64.wrapping_neg());
    let (s1, s2) = (c.0.part(s, 0, 1280), c.0.part(s, 1280, 1536));
    let twelve = c.0.sum(&[(s2, 12)], 0);
    let star = Some(Star { x: c.0.join(&[s1, twelve]), s, period: 256, runs: 11 });
    let whole = c.0.keep_values(Form { star, ..Form::default() }, To::Same(Shape::Equal));
    let held = c.0.part(whole, 0, 128);
    let products = (1..128).map(|i| c.0.part(whole, i, 1)).map(|x| (x, x)).collect();
    c.0.keep_values(linear(held), To::Same(Shape::OnePlain));
    c.0.keep_values(Form { products, ..Form::default() }, To::Same(Shape::OnePlain));
    let mut bit = |i: usize| {
        let lift = c.0.lift(Ring::Wide, 64 - i, None, 1);
        c.weighed(lift, 1 << i)
    };
    let products = (0..64).map(&mut bit).collect();
    c.0.keep_values(Form { products, ..Form::default() }, To::Slots);
    for (ring, runs) in [(Ring::Wide, 1), (Ring::Q, 4)] {
        for _ in 0..runs {
            c.0.chosen(ring, Shape::Lanes, count, 1);
        }
        c.0.chosen(ring, Shape::Equal, 12, 1);
    }
    c.0.source(Ring::Bit, Shape::OneWhole, 32);
    c.0.finish().unwrap()
}

/// The packed wires that hold the key in key generation.
pub fn wires(p: &Profile) -> usize {
    BOTH.div_ceil(p.values()).next_multiple_of(if p.absent { 4 } else { 1 })
}

/// The program of the second batch of key generation.
pub fn second(p: &Profile) -> Plan {
    let (mut c, wires) = (Builder(Program::new(&p.terms)), wires(p));
    let (gap, picks) =
        (c.0.given(Ring::Q, Shape::Lanes, 4 * wires), c.0.given(Ring::Q, Shape::Lanes, p.turns()));
    let (x, y) = (c.0.given(Ring::Bit, Shape::Lanes, 128), c.0.given(Ring::Bit, Shape::Lanes, 128));
    let key = c.0.keep_values(Form { linear: Some(gap), ..Form::default() }, To::Equal);
    if p.absent {
        let first = c.0.part(key, 0, S1);
        c.0.keep_values(Form { linear: Some(first), ..Form::default() }, To::Same(Shape::OnePlain));
    } else {
        c.turns(p, picks, key);
    }
    let other = c.sum(&[x], true);
    let (mut under, mut same, mut half) = (c.keep(vec![(y, other)], None), c.sum(&[x, y], true), 64);
    while half > 1 {
        let (low, high, equal) =
            (c.0.part(under, 0, half), c.0.part(under, half, half), c.0.part(same, half, half));
        under = c.keep(vec![(equal, low)], Some(high));
        if half > 2 {
            let low = c.0.part(same, 0, half);
            same = c.keep(vec![(equal, low)], None);
        }
        half /= 2;
    }
    c.0.finish().unwrap()
}
