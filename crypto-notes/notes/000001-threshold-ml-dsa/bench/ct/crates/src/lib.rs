//! A tools/ct adapter for calls of the crates on secrets. The name of an input gives the range of its values, which
//! classes.py reads: X_below7 holds values from 0 to 6, X_pm7 from -7 to 7, X_word any 64-bit words, and X_seed bytes
//! that the call hashes first. Other inputs are plain bytes.
#[path = "../../../../../../tools/ct/ct.rs"]
mod ct;
mod designs;
mod shared;

use std::cell::RefCell;
use std::ffi::{CStr, CString};
use std::hint::black_box;
use std::sync::OnceLock;

/// The bytes of the inputs, read in order.
pub struct Source<'a>(&'a [u8]);

impl Source<'_> {
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let (first, rest) = self.0.split_first_chunk().expect("the list of inputs is too short");
        self.0 = rest;
        *first
    }
    pub fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.bytes())
    }
    pub fn i32(&mut self) -> i32 {
        i32::from_le_bytes(self.bytes())
    }
    pub fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.bytes())
    }
    pub fn i64(&mut self) -> i64 {
        i64::from_le_bytes(self.bytes())
    }
    pub fn i128(&mut self) -> i128 {
        i128::from_le_bytes(self.bytes())
    }
    pub fn array<T, const N: usize>(&mut self, value: impl Fn(&mut Self) -> T) -> [T; N] {
        core::array::from_fn(|_| value(self))
    }
    pub fn list<T>(&mut self, n: usize, value: impl Fn(&mut Self) -> T) -> Vec<T> {
        (0..n).map(|_| value(self)).collect()
    }
}

type Call = Box<dyn Fn(&[u8])>;

pub struct Ops(Vec<ct::Op>);

impl Ops {
    /// make forms the arguments from the inputs and is not timed; call is. Arguments and result are dropped at the
    /// start of the next run, or for the taint tools at the end of this one.
    pub fn add<I: 'static, O: 'static>(
        &mut self,
        name: &str,
        inputs: &str,
        make: impl Fn(&mut Source) -> I + 'static,
        call: impl Fn(&mut I) -> O + 'static,
    ) {
        #[cfg(not(feature = "taint"))]
        let kept = RefCell::new(Box::new((None, None)));
        let run: Call = Box::new(move |bytes| {
            #[cfg(feature = "taint")]
            let kept = RefCell::new(Box::new((None, None::<O>)));
            let (input, output) = &mut **kept.borrow_mut();
            (*input, *output) = (None, None);
            let mut source = Source(bytes);
            let input = input.insert(make(&mut source));
            assert!(source.0.is_empty(), "the list of inputs is too long");
            // SAFETY: the tools provide this function.
            unsafe { ct::ct_mark() };
            let result = call(black_box(input));
            black_box(&result);
            if core::mem::needs_drop::<O>() {
                *output = Some(result);
            }
        });
        let text = |x: &str| -> &'static CStr { Box::leak(CString::new(x).unwrap().into_boxed_c_str()) };
        let (set, name) = name.split_once(' ').unwrap();
        let size = |x: &str| x.split_once([':', '=']).unwrap().1.parse().unwrap_or(1);
        let mut op = ct::Op::new(text(set), text(name), text(inputs), OUT, run_op).len(inputs.split(',').map(size).sum());
        op.arg = Box::into_raw(Box::new(run)).cast();
        self.0.push(op);
    }

    /// The time of the last call may follow public values.
    pub fn varies(&mut self) {
        let op = self.0.pop().unwrap();
        self.0.push(op.varies());
    }
}

/// The taint tools ask for an output that a secret reaches; the results have many types, so they get a byte of input.
const OUT: usize = cfg!(feature = "taint") as usize;

unsafe extern "C" fn run_op(op: &ct::Op, out: *mut u8, work: *const u8) -> i32 {
    // SAFETY: add sets arg and len, work holds the inputs and out has OUT bytes.
    unsafe {
        (*op.arg.cast::<Call>())(core::slice::from_raw_parts(work, op.len));
        out.copy_from(work, OUT);
    }
    0
}

/// Two planted leaks, which run.sh requires to be found, and loops that show what the processor adds by itself.
fn controls(ops: &mut Ops) {
    ops.add("planted early_exit", "X:64", |s| s.bytes::<64>(), |x| x.iter().all(|&byte| black_box(byte) == 0));
    ops.add("planted branches", "X_pm9:1024", |s| -> [i32; 256] { s.array(Source::i32) }, |x| {
        x.iter().fold(0u64, |sum, &value| if value < 0 { black_box(sum + 1) } else { sum })
    });
    ops.add("plain copy", "X_word:32768", |s| s.list(4096, Source::u64), |x| x.clone());
    ops.add("plain logic", "X_word:2048", |s| s.list(256, Source::u64), |x| {
        let mut y = x.clone();
        for turn in 1..33 {
            for i in 0..256 {
                y[i] = (y[i] & x[(i + turn) % 256]) ^ x[i];
            }
        }
        y
    });
    ops.add("plain products", "X_below8380417:1024", |s| s.list(256, Source::u32), |x| {
        let mut y = x.clone();
        for turn in 1..33 {
            for i in 0..256 {
                y[i] = ((y[i] as u64 * x[(i + turn) % 256] as u64) >> 16) as u32 ^ x[i];
            }
        }
        y
    });
}

#[unsafe(no_mangle)]
pub extern "C" fn ct_open(_: *const u8) -> &'static ct::Lib {
    static LIB: OnceLock<&ct::Lib> = OnceLock::new();
    LIB.get_or_init(|| {
        let mut ops = Ops(Vec::new());
        controls(&mut ops);
        shared::all(&mut ops);
        designs::all(&mut ops);
        let name = if cfg!(target_feature = "avx2") { c"crates-v3" } else { c"crates" };
        Box::leak(Box::new(ct::Lib::new(name, ops.0.leak())))
    })
}
