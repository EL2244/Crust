//! A watch on the blocks that hold the state of a party. Empty places and padding take along old bytes of the stack,
//! so each call runs on a painted stack, up to its first wipe. A block of state also shows by size and addresses.
use super::keep::{freed, words};
use std::hint::black_box;

const PAINT: u8 = 0xa5;
/// The padding of small values, which stays.
const MOST: usize = 8;

/// The sizes of blocks of state: those that hold a digest beside addresses, and those that hold none.
pub struct Sizes(pub Vec<usize>, pub Vec<usize>);

impl Sizes {
    /// Runs a call, and gives the sizes of the blocks that it frees with paint or with state.
    fn left<T>(&self, call: impl FnOnce() -> T) -> (T, Vec<usize>) {
        #[inline(never)]
        fn paint() {
            black_box(&mut [PAINT; 1 << 18]);
        }
        #[inline(never)]
        fn below<T>(call: impl FnOnce() -> T) -> T {
            call()
        }
        let mut out = None;
        let blocks = freed(|| {
            paint();
            out = Some(below(call));
        });
        let state = |b: &Vec<u8>| {
            let all = Vec::from_iter(b.as_chunks().0.iter().map(|w| u64::from_ne_bytes(*w)));
            let digest = all.windows(4).any(|x| x.iter().all(|w| w >> 48 != 0));
            let address = words(std::slice::from_ref(b)).len() < b.len().div_ceil(size_of::<usize>());
            address && (self.0.contains(&b.len()) && digest || self.1.contains(&b.len()))
        };
        let painted = |b: &[u8]| b.split(|&x| x != PAINT).any(|run| run.len() > MOST);
        let left = blocks.iter().filter(|b| state(b) || painted(b));
        (out.expect("a result"), left.map(Vec::len).collect())
    }

    /// Runs a call that may leave no such block.
    #[track_caller]
    pub fn clean<T>(&self, call: impl FnOnce() -> T) -> T {
        let (out, left) = self.left(call);
        assert!(left.is_empty(), "{left:?}");
        out
    }
}

#[test]
fn the_watch_sees_plain_boxes_and_lists() {
    let empty = || {
        let mut place: Option<[u8; 256]> = None;
        black_box(&mut place);
        drop(black_box(Box::new(place)));
    };
    let (sizes, boxed) = (Sizes(vec![56], vec![32]), |x: u8| drop(black_box(Box::new((vec![1u8], [x; 32])))));
    assert_eq!(
        [sizes.left(empty).1, sizes.left(|| boxed(1)).1, sizes.left(|| boxed(0)).1],
        [vec![257], vec![56], vec![]]
    );
    assert_eq!(sizes.left(|| drop(black_box(Box::new((vec![1u8], 1u64))))).1, [32]);
    assert_eq!(sizes.left(|| drop(black_box(Box::new([1u8; 32])))).1, []);
}
