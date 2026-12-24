// Reads arguments from, and writes results to, lists of numbers. Signed integers are their two's-complement bits.
use alloc::vec::Vec;
pub type In<'a> = core::slice::Iter<'a, u128>;
pub trait Arg { fn take(i: &mut In) -> Self; }
pub trait Out { fn put(&self, o: &mut Vec<u128>); }
macro_rules! ints { ($($t:ty, $u:ty;)*) => { $(
    impl Arg for $t { fn take(i: &mut In) -> Self { *i.next().unwrap() as $t } }
    impl Out for $t { fn put(&self, o: &mut Vec<u128>) { o.push(*self as $u as u128) } })* } }
ints!(u8, u8; u16, u16; u32, u32; u64, u64; u128, u128; usize, usize; i8, u8; i16, u16; i32, u32; i64, u64; i128, u128; isize, usize;);
impl Arg for bool { fn take(i: &mut In) -> Self { *i.next().unwrap() == 1 } }
impl<T: Arg> Arg for Vec<T> { fn take(i: &mut In) -> Self { (0..*i.next().unwrap()).map(|_| T::take(i)).collect() } }
impl<T: Arg, const N: usize> Arg for [T; N] { fn take(i: &mut In) -> Self { core::array::from_fn(|_| T::take(i)) } }
impl<T: Arg> Arg for Option<T> { fn take(i: &mut In) -> Self { if bool::take(i) { Some(T::take(i)) } else { None } } }
impl<T: Arg, E: Arg> Arg for Result<T, E> { fn take(i: &mut In) -> Self { if bool::take(i) { Ok(T::take(i)) } else { Err(E::take(i)) } } }
impl Arg for () { fn take(_: &mut In) {} }
impl<A: Arg, B: Arg> Arg for (A, B) { fn take(i: &mut In) -> Self { (A::take(i), B::take(i)) } }
impl Out for bool { fn put(&self, o: &mut Vec<u128>) { o.push(*self as u128) } }
impl Out for () { fn put(&self, _: &mut Vec<u128>) {} }
impl<T: Out + ?Sized> Out for &T { fn put(&self, o: &mut Vec<u128>) { (**self).put(o) } }
impl<T: Out> Out for [T] { fn put(&self, o: &mut Vec<u128>) { o.push(self.len() as u128); for x in self { x.put(o) } } }
impl<T: Out> Out for Vec<T> { fn put(&self, o: &mut Vec<u128>) { self[..].put(o) } }
impl<T: Out, const N: usize> Out for [T; N] { fn put(&self, o: &mut Vec<u128>) { self[..].put(o) } }
impl<T: Out> Out for Option<T> { fn put(&self, o: &mut Vec<u128>) { match self { Some(x) => { o.push(1); x.put(o) } None => o.push(0) } } }
impl<T: Out, E: Out> Out for Result<T, E> { fn put(&self, o: &mut Vec<u128>) { match self { Ok(x) => { o.push(1); x.put(o) } Err(e) => { o.push(0); e.put(o) } } } }
impl<A: Out, B: Out> Out for (A, B) { fn put(&self, o: &mut Vec<u128>) { self.0.put(o); self.1.put(o) } }
impl<A: Out, B: Out, C: Out> Out for (A, B, C) { fn put(&self, o: &mut Vec<u128>) { self.0.put(o); self.1.put(o); self.2.put(o) } }

#[cfg(not(target_arch = "wasm32"))]
pub fn main() {
    extern crate std;
    use std::{fmt::Write, io::Write as _, string::String};
    std::panic::set_hook(std::boxed::Box::new(|_| {}));
    let mut w = std::io::BufWriter::new(std::io::stdout().lock());
    for l in std::io::stdin().lines() {
        let (l, mut s) = (l.unwrap(), String::new());
        let mut v: Vec<u128> = l.split(' ').map(|w| w.parse().unwrap_or(0)).collect();
        // A star for the first argument stands for each of its 256 values.
        for a in if l.contains('*') { 0..256 } else { 0..1 } {
            if l.contains('*') { v[1] = a }
            match std::panic::catch_unwind(|| { let mut o = Vec::new(); crate::run(v[0] as usize, &mut v[1..].iter(), &mut o); o }) {
                Ok(o) => for x in o { write!(s, "{x} ").unwrap() },
                Err(_) => s.push_str("panic "),
            }
            s.push(';');
        }
        writeln!(w, "{s}").unwrap();
    }
}

#[cfg(target_arch = "wasm32")]
mod wasm {
    use super::*;
    use core::alloc::{GlobalAlloc, Layout};
    static mut HEAP: [u128; 1 << 16] = [0; 1 << 16];
    static mut USED: usize = 0;
    static mut IO: [u128; 4096] = [0; 4096];
    struct Bump;
    unsafe impl GlobalAlloc for Bump {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 { unsafe { let p = (&raw mut HEAP as *mut u128).add(USED); USED += l.size().div_ceil(16); p as *mut u8 } }
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }
    #[global_allocator]
    static A: Bump = Bump;
    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! { core::arch::wasm32::unreachable() }
    #[unsafe(no_mangle)]
    pub extern "C" fn io() -> *mut u128 { &raw mut IO as *mut u128 }
    /// Runs probe k on the first n numbers of IO, and leaves the result there; returns its length.
    #[unsafe(no_mangle)]
    pub extern "C" fn call(k: usize, n: usize) -> usize {
        unsafe {
            USED = 0;
            let mut o = Vec::new();
            crate::run(k, &mut core::slice::from_raw_parts(io(), n).to_vec().iter(), &mut o);
            core::ptr::copy_nonoverlapping(o.as_ptr(), io(), o.len());
            o.len()
        }
    }
}
