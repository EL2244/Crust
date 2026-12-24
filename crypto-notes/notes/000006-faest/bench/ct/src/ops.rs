//! Operations of ct.h as closures.

use crate::ct::{self, Lib, Op};
use crate::system::FROM_MALLOC;
use std::arch::asm;
use std::ffi::{CStr, CString, c_char};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::slice::{from_raw_parts, from_raw_parts_mut};

/// What `prepare` builds for `run`.
#[derive(Default)]
pub struct Work {
    bytes: Vec<u8>,
    secret: Vec<u8>,
}

impl Work {
    pub fn secret(mut self, bytes: &[u8]) -> Self {
        self.bytes.extend(bytes);
        self.secret.resize(self.bytes.len(), 1);
        self
    }
    pub fn public(mut self, bytes: &[u8]) -> Self {
        self.bytes.extend(bytes);
        self.secret.resize(self.bytes.len(), 0);
        self
    }
    /// Secret bytes after their length, for [`Bytes::section`].
    pub fn section(self, bytes: &[u8]) -> Self {
        self.public(&(bytes.len() as u64).to_le_bytes()).secret(bytes)
    }
}

/// Reads inputs or work from the front.
pub struct Bytes<'a>(pub &'a [u8]);

impl<'a> Bytes<'a> {
    pub fn slice(&mut self, length: usize) -> &'a [u8] {
        self.0.split_off(..length).unwrap()
    }
    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        self.slice(N).try_into().unwrap()
    }
    pub fn section(&mut self) -> &'a [u8] {
        let length = u64::from_le_bytes(self.array());
        self.slice(length as usize)
    }
}

/// Where an operation puts its result, so that the tools see the secrets arrive. What does not fit is dropped.
pub struct Out<'a>(&'a mut [u8]);

impl Out<'_> {
    pub fn put<T: Copy>(&mut self, values: &[T]) {
        let values = std::hint::black_box(values);
        let length = size_of_val(values).min(self.0.len());
        let target = self.0.split_off_mut(..length).unwrap().as_mut_ptr();
        // SAFETY: both sides have this length. The copy passes through no register.
        unsafe { asm!("rep movsb", inout("rdi") target => _, inout("rsi") values.as_ptr() => _, inout("rcx") length => _) };
    }
}

/// The lowest address of the adapter's own frames.
static FRAME: AtomicUsize = AtomicUsize::new(0);

/// Zeroes the stack from `start` up to the stack pointer, which has nothing below it in use.
#[inline(always)]
fn clear_from(start: impl FnOnce(usize) -> usize) -> usize {
    let top: usize;
    unsafe { asm!("mov {}, rsp", out(reg) top) };
    let start = start(top);
    unsafe { asm!("rep stosb", inout("rdi") start => _, inout("rcx") top - start => _, in("al") 0u8) };
    top
}

/// The timed interval begins here. For the tools that look for leftovers, the stack below is cleared.
#[inline(always)]
pub fn mark() {
    if FROM_MALLOC.load(Relaxed) {
        FRAME.store(clear_from(|top| top - (256 << 10)), Relaxed);
    }
    unsafe { ct::ct_mark() }
}

/// These values may be known from here on.
pub fn declassify<T>(values: &[T]) {
    if !tf_core::RECORDING.load(Relaxed) {
        unsafe { ct::ct_public(values.as_ptr().cast_mut().cast(), size_of_val(values)) }
    }
}

type Prepare = Box<dyn Fn(Bytes) -> Work>;
type Run = Box<dyn Fn(Bytes, &mut Out) -> bool>;

/// The lengths of the inputs and of the work, and the two functions.
struct Entry(usize, usize, Option<Prepare>, Run);

unsafe extern "C" fn prepare(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    let Entry(length, _, prepare, _) = unsafe { &*op.arg.cast() };
    let made = prepare.as_ref().unwrap()(Bytes(unsafe { from_raw_parts(inputs, *length) }));
    assert!(made.bytes.len() <= op.work_len);
    unsafe { work.copy_from(made.bytes.as_ptr(), made.bytes.len()) };
    unsafe { secret.copy_from(made.secret.as_ptr(), made.bytes.len()) };
}

unsafe extern "C" fn run(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    let Entry(_, length, _, run) = unsafe { &*op.arg.cast() };
    FRAME.store(usize::MAX, Relaxed);
    let done = unsafe { run(Bytes(from_raw_parts(work, *length)), &mut Out(from_raw_parts_mut(out, op.out_len))) };
    clear_from(|top| top.min(FRAME.load(Relaxed)));
    !done as i32
}

fn text(text: &str) -> &'static CStr {
    Box::leak(CString::new(text).unwrap().into_boxed_c_str())
}

#[derive(Default)]
pub struct Ops(Vec<Op>);

impl Ops {
    fn add(&mut self, [set, name, inputs]: [&str; 3], prepare: Option<Prepare>, spare: usize, run: Run) {
        let size = |input: &str| input.split([':', '=']).nth(1).unwrap().parse().unwrap_or(1);
        let length = inputs.split(',').map(size).sum();
        let mut op = Op::new(text(&set.replace("-", "_")), text(name), text(inputs), 64, self::run);
        let mut work = length;
        if let Some(prepare) = &prepare {
            work = prepare(Bytes(&vec![0; length])).bytes.len();
            work += work * spare / 100;
            op = op.prepared(work, self::prepare);
        }
        op.arg = Box::into_raw(Box::new(Entry(length, work, prepare, run))).cast();
        self.0.push(op);
    }

    /// An operation on the inputs as they are, which always succeeds.
    pub fn plain(&mut self, names: [&str; 3], run: impl Fn(Bytes, &mut Out) + 'static) {
        let run = move |work: Bytes, out: &mut Out| {
            run(work, out);
            true
        };
        self.add(names, None, 0, Box::new(run));
    }

    /// An operation on what `prepare` makes of the inputs. It returns whether it ended as expected.
    pub fn prepared(
        &mut self,
        names: [&str; 3],
        prepare: impl Fn(Bytes) -> Work + 'static,
        run: impl Fn(Bytes, &mut Out) -> bool + 'static,
    ) {
        self.add(names, Some(Box::new(prepare)), 0, Box::new(run));
    }

    /// The same if the length of the work and the time follow public values that differ among the inputs.
    pub fn varying(
        &mut self,
        names: [&str; 3],
        prepare: impl Fn(Bytes) -> Work + 'static,
        run: impl Fn(Bytes, &mut Out) -> bool + 'static,
    ) {
        self.add(names, Some(Box::new(prepare)), 25, Box::new(run));
        let last = self.0.pop().unwrap().varies();
        self.0.push(last);
    }

    pub fn library(self, name: &'static CStr) -> &'static Lib {
        Box::leak(Box::new(Lib::new(name, self.0.leak())))
    }
}

/// The argument of `ct_open`: a group of operations, and `,malloc` for [`crate::system::FROM_MALLOC`].
pub unsafe fn group<'a>(argument: *const c_char) -> &'a str {
    let argument = unsafe { CStr::from_ptr(argument) }.to_str().unwrap();
    let group = argument.strip_suffix(",malloc");
    crate::system::FROM_MALLOC.store(group.is_some(), std::sync::atomic::Ordering::Relaxed);
    group.unwrap_or(argument)
}
