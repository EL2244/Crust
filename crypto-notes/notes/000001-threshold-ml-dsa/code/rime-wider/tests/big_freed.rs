//! What a big deal leaves in the blocks that it frees.
use rime_wider::big::{Spec, deal, finish, partial};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// Each draw and each sum has at least the size of one piece: 11 polynomials of 256 words.
const PIECE: usize = 11 * 256 * 4;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static SEEN: Cell<[usize; 2]> = const { Cell::new([0; 2]) };
    /// Bytes that this thread seeks, and the count of its freed blocks of any size that held them.
    static MARK: Cell<([u8; 32], usize)> = const { Cell::new(([0; 32], 0)) };
}

/// The list of the two shapes of noise, which holds public tables.
const SHAPES: usize = 2 * size_of::<gauss::Shape>();

/// Counts the other freed blocks of a piece's size or more, on a thread that asks for it: those of zeros, and the rest.
/// It also counts the freed blocks that hold the bytes which a thread seeks.
struct Counts;
#[allow(unsafe_code)]
// SAFETY: calls pass their layout to System. Blocks start as zeros.
// The search also reads padding, which lies outside the language's rules.
unsafe impl GlobalAlloc for Counts {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        if layout.size() >= PIECE && layout.size() != SHAPES && ON.try_with(Cell::get) == Ok(true) {
            let bytes = unsafe { std::slice::from_raw_parts(block, layout.size()) };
            let mut seen = SEEN.get();
            seen[usize::from(bytes.iter().any(|&b| b != 0))] += 1;
            SEEN.set(seen);
        }
        if let Ok((mark, count)) = MARK.try_with(Cell::get)
            && mark != [0; 32]
            && unsafe { std::slice::from_raw_parts(block, layout.size()) }.windows(32).any(|w| *w == mark)
        {
            MARK.set((mark, count + 1));
        }
        unsafe { System.dealloc(block, layout) }
    }
}
#[global_allocator]
static COUNTS: Counts = Counts;

/// Runs a call, and gives its result with the counts of wiped and of other blocks.
fn watched<T>(call: impl FnOnce() -> T) -> (T, [usize; 2]) {
    SEEN.set([0; 2]);
    ON.set(true);
    let result = call();
    ON.set(false);
    (result, SEEN.get())
}

fn spec(set: u8, recentre: Option<(u64, u64)>) -> Spec {
    let rho2 = if set == 87 { [(1, 1), (439_569, 1_000_000)] } else { [(5184, 100), (2_175_625, 1_000_000)] };
    Spec { set, t: 5, n: 7, rho2, alpha: (40, 10), noise: vec![(1400, 100), (800, 100)], recentre }
}
const ASKED: [(u16, u64); 2] = [(1, 0b11111), (2, 0b1111111)];

#[test]
fn a_deal_frees_no_draw_and_no_sum() {
    for (set, recentre) in [(65, None), (65, Some((100, 1))), (87, Some((100, 1)))] {
        let (dealt, seen) = watched(|| deal(&spec(set, recentre), &[9; 64], &ASKED).unwrap());
        // Ten sums, two blocks of room for draws and the key modulo q, beside the sampler's own blocks.
        assert!(seen[0] >= 13 && seen[1] == 0, "{set} {recentre:?} {seen:?}");
        // The watch sees the plain values that the caller gets: two shares, two rests, t1 and t0, and u_0.
        assert_eq!(watched(|| drop(dealt)).1, [0, 6 + usize::from(recentre.is_some())]);
    }
}

#[test]
fn a_share_of_the_work_is_wiped_when_it_is_dropped_or_refused() {
    let spec = spec(65, Some((100, 1)));
    let part = |from| partial(&spec, &[9; 64], &ASKED, from, 2).unwrap();
    let (one, two) = (part(0), vec![part(0), part(0)]);
    assert_eq!(watched(|| drop(one)).1, [5, 0]);
    let (refused, seen) = watched(|| finish(&spec, &[9; 64], &ASKED, two).is_err());
    assert!(refused && seen == [15, 0], "{seen:?}");
    assert!(finish(&spec, &[9; 64], &ASKED, vec![part(0), part(1)]).is_ok());
}

#[test]
fn a_share_of_the_work_leaves_no_tag() {
    let spec = spec(65, None);
    let h = |label: &str, parts: &[&[u8]]| {
        mldsa::Xof::labelled(format!("rime-wider/{label}").as_bytes()).with(&parts.concat()).digest64()
    };
    let numbers = [&spec.rho2[..], &[spec.alpha], &spec.noise, &[(0, 0)]].concat();
    let numbers: Vec<u8> = numbers.iter().flat_map(|x| [x.0, x.1]).flat_map(u64::to_le_bytes).collect();
    let key = h("big-streams", &[&[9; 64], &h("big-spec", &[&[65, 5, 0, 7, 0], &numbers])]);
    let asked: Vec<u8> =
        ASKED.iter().flat_map(|x| [&x.0.to_le_bytes()[..], &x.1.to_le_bytes()].concat()).collect();
    let tag = h("big-share", &[&key, &asked]);
    let part = |from| Box::new(partial(&spec, &[9; 64], &ASKED, from, 2).unwrap());
    MARK.set((tag[..32].try_into().unwrap(), 0));
    drop(part(0));
    assert!(finish(&spec, &[9; 64], &ASKED, vec![*part(0), *part(1)]).is_ok());
    assert_eq!(MARK.get().1, 0);
    drop(tag.to_vec());
    assert_eq!(MARK.replace(([0; 32], 0)).1, 1);
}

#[test]
fn a_deal_frees_no_copy_of_the_image() {
    for set in [65, 87] {
        let spec = spec(set, None);
        let first = deal(&spec, &[9; 64], &ASKED).unwrap();
        // The image t = 2^13 t1 + t0, in the words of the working copy.
        let image: Vec<[u32; 256]> = (0..first.t1.len())
            .map(|r| std::array::from_fn(|c| ((first.t1[r][c] << 13) + first.t0[r][c]) as u32))
            .collect();
        for r in [0, image.len() - 1] {
            MARK.set((std::array::from_fn(|i| image[r][i / 4].to_ne_bytes()[i % 4]), 0));
            let second = deal(&spec, &[9; 64], &ASKED).unwrap();
            assert_eq!(MARK.get().1, 0, "{set} {r}");
            // The allocator sees such a block, and the second deal formed the same image.
            drop(image.clone());
            assert_eq!(MARK.get().1, 1);
            MARK.set(([0; 32], 0));
            assert!(second.t1 == first.t1 && second.t0 == first.t0);
        }
    }
}
