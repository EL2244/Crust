use super::*;

#[test]
fn bytes_eq_semantics() {
    assert!(bytes_eq(b"", b"").declassify());
    assert!(bytes_eq(b"abc", b"abc").declassify());
    assert!(!bytes_eq(b"abc", b"abd").declassify());
    assert!(!bytes_eq(b"abc", b"bbc").declassify());
    assert!(!bytes_eq(b"abc", b"ab").declassify());
    assert!(!bytes_eq(b"ab", b"abc").declassify());
    assert!(!bytes_eq(b"", b"a").declassify());

    let base = [0x5au8; 32];
    for i in 0..32 {
        for bit in 0..8 {
            let mut other = base;
            other[i] ^= 1 << bit;
            assert!(!bytes_eq(&base, &other).declassify(), "byte {i} bit {bit}");
            assert!(!bytes_eq(&other, &base).declassify(), "byte {i} bit {bit}");
        }
    }
    // Differences that cancel under XOR-of-all-bytes but not under OR.
    let a = [0x01u8, 0x01];
    let b = [0x00u8, 0x00];
    assert!(!bytes_eq(&a, &b).declassify());
}

/// Each result is a whole mask, so that a later operation reads it correctly.
#[test]
fn choices_follow_the_truth_tables() {
    let is = |c: Choice, expected: bool| assert_eq!(c.0, if expected { u64::MAX } else { 0 });
    for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
        let (x, y) = (Choice::from_bool(a), Choice::from_bool(b));
        is(!x, !a);
        is(x & y, a & b);
        is(x | y, a | b);
        is(x ^ y, a ^ b);
        let (mut and, mut or, mut xor) = (x, x, x);
        and &= y;
        or |= y;
        xor ^= y;
        is(and, a & b);
        is(or, a | b);
        is(xor, a ^ b);
    }
    is(is_zero_u64(0), true);
    (0..64).for_each(|i| is(is_zero_u64(1 << i), false));
}

/// Without the barrier, an optimized build gives both functions the same code.
#[test]
fn the_compiler_does_not_see_through_the_barrier() {
    extern "C" fn through(x: u64) -> u64 {
        value_barrier_u64(x) ^ x
    }
    extern "C" fn zero(_: u64) -> u64 {
        0
    }
    // SAFETY: eight bytes of the text section, from the start of a function.
    let code = |f: extern "C" fn(u64) -> u64| unsafe { (f as *const [u8; 8]).read_unaligned() };
    assert_ne!(code(through), code(zero));
    assert_eq!(through(5), zero(5));
}

#[test]
#[cfg(target_arch = "x86_64")]
fn the_fenced_barrier_fences() {
    use crate::testkit::step::{Op, trace};
    assert_eq!(trace(|| fenced_u64(5)), (5, std::vec![Op::Lfence]));
    assert_eq!(trace(|| is_zero_u64(0).declassify()), (true, std::vec![Op::Lfence]));
}

const BYTES_EQ_ENV_VAR: &str = "FASTFRODO_TEST_BYTES_EQ";

/// Fails if `bytes_eq` of 0xff bytes, as either argument, and zeros leaves the first or the last
/// 0xff unread, at one of six lengths. Not shown: that the bytes between are read, that time and
/// branches are independent of the bytes, or what another build or another caller's inlined copy
/// does.
#[cfg_attr(miri, ignore = "starts child processes")]
#[test]
fn bytes_eq_reads_both_ends_of_differing_strings() {
    use crate::testkit::child::{assert_child_panicked, run_child};

    let child = concat!(module_path!(), "::bytes_eq_child");
    for argument in ["a", "b"] {
        for end in ["first", "last"] {
            // Shorter than a 16-byte vector, whole vectors, and vectors with a rest.
            for len in [2, 16, 32, 48, 64, 300] {
                let call = std::format!("{argument} {end} {len}");
                let run = run_child(child, &[(BYTES_EQ_ENV_VAR, &call)]);
                assert_child_panicked(&run, &call);
            }
        }
    }
}

/// Compares, takes all access from a page that holds one byte of the 0xff string, its first or its
/// last, and compares again, where a read of that byte ends this process.
#[test]
#[ignore = "run by bytes_eq_reads_both_ends_of_differing_strings in a child process"]
fn bytes_eq_child() {
    use crate::testkit::guarded::{GuardedRegion, PROT_NONE, leave_no_core_file, mprotect};
    let page = crate::testkit::guarded::page();

    let Ok(call) = std::env::var(BYTES_EQ_ENV_VAR) else {
        return;
    };
    let mut words = call.split(' ');
    let (argument, end) = (words.next().unwrap(), words.next().unwrap());
    let len: usize = words.next().unwrap().parse().unwrap();
    let mut region = GuardedRegion::with_capacity(2 * page);
    let pages = region.after_guard(2 * page);
    // Each difference saturates `bytes_eq`'s `acc`, so that a stop at a saturated `acc` shows too.
    pages.fill(0xff);
    let zeros = std::vec![0; len];
    let (start, alone_in) = match end {
        "first" => (page - 1, 0),
        _ => (page + 1 - len, page),
    };
    let equal = |pages: &[u8]| {
        let ones = &pages[start..][..len];
        match argument {
            "a" => bytes_eq(ones, &zeros),
            _ => bytes_eq(&zeros, ones),
        }
    };
    assert!(!equal(pages).declassify());
    leave_no_core_file();
    // SAFETY: a page of the mapping. From here on only the second call of `equal` reads it, and
    // that read ends this process.
    let status = unsafe { mprotect(pages[alone_in..].as_mut_ptr().cast(), page, PROT_NONE) };
    assert_eq!(status, 0);
    // Shows the parent that this child has reached the second call of `equal`.
    std::eprintln!("{call}");
    std::eprintln!("not killed: {}", equal(pages).declassify());
}
