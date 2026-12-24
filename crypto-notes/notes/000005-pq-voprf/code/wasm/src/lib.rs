//! WebAssembly bindings, used through js/src/engine.ts.
//!
//! The host writes each argument to a buffer that `arg` returns, calls an operation, reads the results with
//! `results`, `result` and `result_len`, then calls `clear`. Numbers are 8 bytes, little-endian.
//!
//! The table of objects that the host names by number, and the OPRF
//! operations are in code/bridge. Each operation's comment lists `arguments -> results`; `..` marks a list at the end.
#![cfg(target_arch = "wasm32")]

mod client;
mod holder;

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;
use sylvanite::rand_core::{TryCryptoRng, TryRng};
use sylvanite::{Wiping, guarded};
use sylvanite::scheme::Entropy;
use sylvanite::tokens::{Error, TokenType};
use sylvanite_bridge::ops::{self, Fail, Object, Objects, Reply};
use sylvanite_bridge::{codec, handles::Table};

#[cfg(not(feature = "server"))]
type Schemes = sylvanite_core::scheme::Plain;
/// Server keys need the latch and the check value.
#[cfg(feature = "server")]
type Schemes = sylvanite::scheme::Dispatch;
type Other = Rc<dyn Any>;

#[global_allocator]
static ALLOCATOR: Wiping<std::alloc::System> = Wiping(std::alloc::System);

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    /// Fills the buffer from crypto.getRandomValues, or throws.
    fn random(at: *mut u8, len: usize);
}

struct Host;

impl TryRng for Host {
    type Error = std::fmt::Error;
    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        Err(std::fmt::Error)
    }
    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        Err(std::fmt::Error)
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Self::Error> {
        // SAFETY: the host writes len bytes at the address and nothing else.
        unsafe { random(out.as_mut_ptr(), out.len()) };
        Ok(())
    }
}

impl TryCryptoRng for Host {}

impl sylvanite_core::error::Rand for Host {
    fn draw(&mut self, n: usize) -> Option<Vec<u8>> {
        let mut out = vec![0; n];
        self.fill(&mut out).ok().map(|()| out)
    }
}

thread_local! {
    static INPUT: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static OUTPUT: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static OBJECTS: RefCell<Objects<Schemes, Other>> = RefCell::new(Table::new());
}

/// A buffer for the next argument.
#[unsafe(no_mangle)]
extern "C" fn arg(len: usize) -> *mut u8 {
    let mut b = vec![0; len];
    let at = b.as_mut_ptr();
    INPUT.with_borrow_mut(|v| v.push(b));
    at
}

#[unsafe(no_mangle)]
extern "C" fn results() -> usize {
    OUTPUT.with_borrow(|v| v.len())
}

#[unsafe(no_mangle)]
extern "C" fn result(i: usize) -> *const u8 {
    OUTPUT.with_borrow(|v| v[i].as_ptr())
}

#[unsafe(no_mangle)]
extern "C" fn result_len(i: usize) -> usize {
    OUTPUT.with_borrow(|v| v[i].len())
}

/// Frees all buffers; the allocator erases them.
#[unsafe(no_mangle)]
extern "C" fn clear() {
    INPUT.take();
    OUTPUT.take();
}

unsafe extern "C" {
    static __stack_low: u8;
    static __stack_high: u8;
}

/// The bounds of the stack, which the host erases between calls.
#[unsafe(no_mangle)]
extern "C" fn stack_low() -> *const u8 {
    &raw const __stack_low
}

#[unsafe(no_mangle)]
extern "C" fn stack_high() -> *const u8 {
    &raw const __stack_high
}

struct Args<'a>(&'a [Vec<u8>]);

impl<'a> Args<'a> {
    fn bytes(&mut self) -> Result<&'a [u8], Error> {
        let (arg, rest) = self.0.split_first().ok_or(Error::Malformed)?;
        self.0 = rest;
        Ok(arg)
    }

    fn number(&mut self) -> Result<u64, Error> {
        codec::number(self.bytes()?).ok_or(Error::Malformed)
    }

    fn text(&mut self) -> Result<&'a str, Error> {
        str::from_utf8(self.bytes()?).map_err(|_| Error::Malformed)
    }

    fn rest(&mut self) -> Result<Vec<&'a [u8]>, Error> {
        Ok(std::mem::take(&mut self.0).iter().map(|x| &x[..]).collect())
    }

    fn token_type(&mut self) -> Result<TokenType, Error> {
        TokenType::from_name(self.text()?)
    }

    /// Runs f on a stored object.
    fn with<T: 'static, R>(&mut self, f: impl FnOnce(&T, &mut Self) -> Result<R, Error>) -> Result<R, Error> {
        let h = self.number()?;
        let object = OBJECTS.with_borrow(|o| match o.get(h) {
            Some(Object::Other(x)) => Ok(x.clone()),
            _ => Err(Error::Malformed),
        })?;
        f(object.downcast_ref().ok_or(Error::Malformed)?, self)
    }
}

fn put(b: &[u8]) {
    OUTPUT.with_borrow_mut(|o| o.push(b.to_vec()))
}

fn put_number(x: u64) {
    put(&codec::bytes(x))
}

/// Stores x and puts its number.
fn put_object(x: impl Any) -> Result<(), Error> {
    OBJECTS.with_borrow_mut(|o| o.add(Object::Other(Rc::new(x)))).map(put_number).ok_or(Error::Malformed)
}

/// Returns 0, or 1 with the error's name and message as results.
fn run(op: fn(&mut Args) -> Result<(), Error>) -> u32 {
    let (input, _) = (INPUT.take(), OUTPUT.take());
    let Err(e) = op(&mut Args(&input)) else { return 0 };
    OUTPUT.take();
    put(match e {
        Error::Oprf(e) => format!("{e:?}"),
        e => format!("{e:?}"),
    }
    .as_bytes());
    put(e.to_string().as_bytes());
    1
}

macro_rules! operations {
    ($($(#[$doc:meta])* fn $name:ident($a:ident) $body:block)*) => {$(
        $(#[$doc])*
        #[unsafe(no_mangle)]
        extern "C" fn $name() -> u32 {
            fn op($a: &mut $crate::Args) -> Result<(), Error> {
                $body
                Ok(())
            }
            $crate::run(op)
        }
    )*};
}
use operations;

/// Runs an operation of code/bridge on the whole argument list.
fn whole(a: &Args, op: impl FnOnce(&mut Objects<Schemes, Other>, &[Vec<u8>]) -> Reply) -> Result<(), Error> {
    OUTPUT.set(guarded(|| OBJECTS.with_borrow_mut(|o| op(o, a.0))).map_err(|e| match e {
        Fail::Malformed | Fail::Full => Error::Malformed,
        Fail::Unsupported => Error::Unsupported,
        Fail::Oprf(e) => Error::Oprf(e),
    })?);
    Ok(())
}

operations! {
    fn free(a) { whole(a, ops::free)? }
    fn shape(a) { whole(a, |_, x| ops::shape(x))? }
}

/// After a fault the key is dropped, so it answers nothing more.
#[cfg(feature = "server")]
fn answer(o: &mut Objects<Schemes, Other>, x: &[Vec<u8>]) -> Reply {
    let r = ops::blind_evaluate::<Schemes, _>(o, x);
    if let Err(Fail::Oprf(sylvanite::Error::Fault)) = r {
        ops::free(o, &x[..1])?;
    }
    r
}

// For the tests: the steps without the limit on failures, and the server.
#[cfg(feature = "server")]
operations! {
    fn oprf_validate(a) { whole(a, ops::validate::<Schemes, _>)? }
    fn oprf_blind(a) { whole(a, |o, x| ops::blind::<Schemes, _, _>(o, &mut Host, x))? }
    fn oprf_finalize(a) { whole(a, ops::finalize::<Schemes, _>)? }
    fn oprf_generate(a) { whole(a, |_, x| ops::generate::<Schemes, _>(&mut Host, x))? }
    fn oprf_server(a) { whole(a, ops::server::<Schemes, _>)? }
    fn oprf_blind_evaluate(a) { whole(a, answer)? }
    fn oprf_evaluator(a) { whole(a, ops::evaluator::<Schemes, _>)? }
    fn oprf_evaluate(a) { whole(a, |o, x| ops::evaluate::<Schemes, _>(o, x))? }
}
