//! The record of spent tokens over tables with a limit that a test can reach, and which refuse one string.
extern crate alloc;
use sylvanite_tokens::error::{self, Error};

mod table {
    pub use sylvanite_tokens::table::*;
    pub const MAX_ITEMS: usize = 3;

    pub fn push(t: &mut Table, x: &[u8; 32]) -> bool {
        *x != [9; 32] && sylvanite_tokens::table::push(t, x)
    }
}

#[allow(dead_code)]
#[path = "../src/spent.rs"]
mod spent;

/// Counts the records written.
struct Counts(usize);

impl spent::Disk for Counts {
    fn append(&mut self, _: u64, _: &[u8; 32]) -> bool {
        self.0 += 1;
        true
    }
    fn remove(&mut self, _: u64) -> bool {
        true
    }
    fn mark(&mut self, _: u64) -> bool {
        true
    }
    fn unmark(&mut self, _: u64) -> bool {
        true
    }
}

#[test]
fn a_log_fills_up_to_the_limit() {
    let (mut s, mut disk) = (spent::new([1; 32]), Counts(0));
    let got = [0, 1, 2, 3].map(|i| spent::insert(&mut s, &mut disk, &[i; 32], 9, 0));
    assert_eq!((got, disk.0), ([Ok(()), Ok(()), Ok(()), Err(Error::Store)], 3));
    assert_eq!(spent::insert(&mut s, &mut disk, &[3; 32], 10, 0), Ok(()));
}

#[test]
fn a_refusal_of_the_table_is_reported() {
    let mut s = spent::new([1; 32]);
    assert_eq!(spent::insert(&mut s, &mut Counts(0), &[9; 32], 9, 0), Err(Error::Store));
    assert!(spent::load_log(&mut s, 10, &[[8; 32], [1; 32]].concat()) && !spent::load_log(&mut s, 11, &[[9; 32], [1; 32]].concat()));
}
