//! Cases for the dynamic constant-time checks. src/cases holds a module per subject.
//! src/main.rs runs them for Memcheck, and bench/ct for the shared tools.

use std::any::Any;
use std::cell::RefCell;
use std::hint::black_box;
use sylvanite_core::params::{FP_WORDS, HW};
use sylvanite_core::params_ctx::{Ctx, F};
use sylvanite_core::xof::{Stream, Xof};
use sylvanite_ct::check::{SECRET, mark};

pub mod cases;

pub struct Case {
    pub name: &'static str,
    pub run: fn(&mut Env),
    /// False if public decisions (restarts) make the time vary, so that the timing test does not apply.
    pub timed: bool,
}

/// Secret bytes from a tool, which also takes the results.
pub struct Tape {
    pub bytes: &'static [u8],
    pub show: fn(&[u8]),
    /// Called before and after the code under test, and after a call from within it.
    pub around: [fn(); 3],
}

/// Inputs for one run of a case. Secret inputs come from the tape, or else follow the seed; seed 0 makes them all zero.
pub struct Env {
    case: &'static str,
    seed: u64,
    secret: Stream,
    public: Stream,
    marked: bool,
    tape: Option<Tape>,
    /// If present, gets the kind and the length in bytes of each secret input (bench/ct/classes.py).
    pub asked: Option<Vec<(&'static str, usize)>>,
    /// Bytes of results so far.
    pub seen: usize,
}

impl Env {
    pub fn new(case: &'static str, seed: u64, tape: Option<Tape>) -> Env {
        Env { case, seed, secret: Stream::new(1, &[seed; HW], 0), public: Stream::new(2, &[0; HW], 0), marked: false, tape, asked: None, seen: 0 }
    }
    /// Marks a value as secret for Memcheck. A tool with a tape does not see this.
    pub fn secret<T: ?Sized>(&mut self, x: &T) {
        self.marked = true;
        mark::<SECRET, _>(x)
    }
    fn read(&mut self, kind: &'static str, n: usize) -> Option<&'static [u8]> {
        self.asked.iter_mut().for_each(|a| a.push((kind, n)));
        self.tape.as_mut().map(|t| t.bytes.split_off(..n).unwrap())
    }
    /// Makes a value secret that the case built itself, such as a valid key. The tape is added to its bytes.
    pub fn valid<T: Copy>(&mut self, x: &mut [T]) {
        // SAFETY: the cases pass integers, arrays of them and field elements, which have no padding and take any bytes.
        let x = unsafe { std::slice::from_raw_parts_mut(x.as_mut_ptr().cast::<u8>(), size_of_val(x)) };
        if let Some(change) = self.read("change", x.len()) {
            x.iter_mut().zip(change).for_each(|(a, b)| *a ^= b);
        }
        self.secret(x)
    }
    /// `n` secret values `f(random word)`. On the tape, a value of one byte takes a byte and any other a word.
    pub fn kind<T>(&mut self, kind: &'static str, n: usize, f: impl Fn(u64) -> T) -> Vec<T> {
        let size = if size_of::<T>() == 1 { 1 } else { 8 };
        let keep = black_box(((self.seed | self.seed.wrapping_neg()) as i64 >> 63) as u64);
        let v: Vec<T> = match self.read(kind, n * size) {
            Some(b) if size == 1 => b.iter().map(|&x| f(x as u64)).collect(),
            Some(b) => b.as_chunks().0.iter().map(|&x| f(u64::from_le_bytes(x))).collect(),
            None => (0..n).map(|_| f(self.secret.word() & keep)).collect(),
        };
        self.secret(&v[..]);
        v
    }
    pub fn secrets<T>(&mut self, n: usize, f: impl Fn(u64) -> T) -> Vec<T> {
        self.kind(if size_of::<T>() == 1 { "bytes" } else { "words" }, n, f)
    }
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        self.secrets(N, |x| x as u8).try_into().unwrap()
    }
    pub fn words<const N: usize>(&mut self) -> [u64; N] {
        self.secrets(N, |x| x).try_into().unwrap()
    }
    /// Values modulo q.
    pub fn values(&mut self, cx: &Ctx, n: usize) -> Vec<u64> {
        self.kind(if cx.rg.zq.small { "q31" } else { "q48" }, n, |x| cx.rg.zq.reduce(x))
    }
    /// Signed values of 17 or 48 bits.
    pub fn signed(&mut self, n: usize, bits: u32) -> Vec<i64> {
        self.kind(if bits == 17 { "s17" } else { "s48" }, n, |x| (x as i64) << (64 - bits) >> (64 - bits))
    }
    /// Elements of F_p.
    pub fn field(&mut self, cx: &Ctx, n: usize) -> Vec<F> {
        self.kind("field", n * FP_WORDS, |x| x).chunks(FP_WORDS).map(|w| cx.fc.from_wide(w)).collect()
    }
    /// A wrong value for `right`: at seed 0 in the last byte only, else from the first byte on.
    pub fn near(&mut self, right: &[u8]) -> Vec<u8> {
        let d = self.kind("near", right.len(), |x| (x as u8) << 1 | (x != 0) as u8);
        let mut v: Vec<u8> = right.iter().zip(&d).map(|(a, b)| a ^ b).collect();
        v[right.len() - 1] = right[right.len() - 1] ^ (d[0] | 1);
        v
    }
    /// `n` public values, the same in every run.
    pub fn publics<T>(&mut self, n: usize, f: impl Fn(u64) -> T) -> Vec<T> {
        (0..n).map(|_| f(self.public.word())).collect()
    }
    pub fn around(&self) -> [fn(); 3] {
        self.tape.as_ref().map_or([(|| ()) as fn(); 3], |t| t.around)
    }
    /// Runs the code under test.
    #[inline(never)]
    pub fn run<R>(&mut self, f: impl FnOnce() -> R) -> R {
        assert!(self.marked, "the case has no secret");
        let [before, after, _] = self.around();
        // As the library's interface does.
        sylvanite_ct::guard::drain();
        before();
        let r = apart(black_box(f));
        after();
        black_box(r)
    }
    /// Passes a result on, so that a tool sees the secrets arrive.
    pub fn show<T: Copy>(&mut self, x: &[T]) {
        // SAFETY: the cases pass integers, booleans, arrays of them and field elements, which have no padding.
        let x = unsafe { std::slice::from_raw_parts(black_box(x).as_ptr().cast::<u8>(), size_of_val(x)) };
        self.seen += x.len();
        self.tape.iter().for_each(|t| (t.show)(x))
    }
    /// Runs the code under test and shows its result.
    pub fn shown<T: Copy, R: AsRef<[T]>>(&mut self, f: impl FnOnce() -> R) {
        let r = self.run(f);
        self.show(r.as_ref())
    }
    /// A value that the first run of the case makes and later runs reuse, leaving more of the time for the code under test.
    pub fn kept<T: 'static>(&mut self, name: &'static str, make: impl FnOnce(&mut Env) -> T) -> &'static T {
        thread_local!(static ALL: RefCell<Vec<([&'static str; 2], &'static dyn Any)>> = const { RefCell::new(Vec::new()) });
        let name = [self.case, name];
        let x = ALL.with_borrow(|all| all.iter().find(|x| x.0 == name).map(|x| x.1)).unwrap_or_else(|| {
            let x: &'static dyn Any = Box::leak(Box::new(make(self)));
            ALL.with_borrow_mut(|all| all.push((name, x)));
            x
        });
        x.downcast_ref().unwrap()
    }
}

/// For the tools that follow secrets, the frames of a call lie below those of the case.
#[cfg_attr(sylvanite_ct_check, inline(never))]
#[cfg_attr(not(sylvanite_ct_check), inline(always))]
pub fn apart<R>(f: impl FnOnce() -> R) -> R {
    let r = f();
    if cfg!(sylvanite_ct_check) { black_box(r) } else { r }
}
