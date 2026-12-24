use std::cell::Cell;
use std::rc::Rc;

use super::*;
use crate::field::Fq;

type Points = Secret<Vec<Fq>>;

fn reduce(x: u64) -> Fq {
    Fq::reduce(x)
}

/// A value that counts how often it is wiped.
struct Probe(Rc<Cell<u32>>);

impl Wipe for Probe {
    fn wipe(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

#[test]
fn a_secret_is_wiped_when_it_is_dropped_or_replaced() {
    let wiped = Rc::new(Cell::new(0));
    let mut held = Secret::new(Probe(wiped.clone()));
    assert_eq!(wiped.get(), 0);
    let old = core::mem::replace(&mut held, Secret::new(Probe(wiped.clone())));
    drop(old);
    assert_eq!(wiped.get(), 1);
    drop(held);
    assert_eq!(wiped.get(), 2);
    // Control: a probe that no Secret holds is dropped unwiped.
    drop(Probe(wiped.clone()));
    assert_eq!(wiped.get(), 2);
}

#[test]
fn wiping_sets_points_to_zero() {
    let mut points = Secret::new([reduce(1_234_567); 4]);
    assert!(points.iter().all(|&x| x != Fq::ZERO));
    points.zeroize();
    assert!(points.iter().all(|&x| x == Fq::ZERO));
}

#[test]
fn debug_shows_no_value() {
    let values = vec![reduce(1_234_567)];
    // Control: the plain vector prints its value.
    assert!(format!("{values:?}").contains("1234567"));
    assert!(!format!("{:?}", Points::new(values)).contains("1234567"));
}

#[test]
fn a_growing_vector_keeps_its_values() {
    let mut points = Points::default();
    (0..100).for_each(|x| points.push(reduce(x)));
    points.extend((100..200).flat_map(|x| vec![reduce(x)]));
    points.extend_from_slice(&[reduce(200)]);
    assert!(points.iter().map(|x| x.value()).eq(0..=200));
}

#[test]
fn collecting_fills_one_buffer() {
    let odd = |x: &u64| x % 2 == 1;
    let points: Points = (0..1_000).filter(odd).map(reduce).collect();
    assert_eq!((points.len(), points.capacity()), (500, 1_000));
    // Control: a plain vector starts small on the same iterator and grows to another capacity.
    let plain: Vec<Fq> = (0..1_000).filter(odd).map(reduce).collect();
    assert_ne!(plain.capacity(), 1_000);
}
