//! Kani harness for `draw`, whose contract Verus assumes.

use super::*;
use crate::cpu::Features;

static mut CALLS: u8 = 0;
static mut READ: bool = false;
static mut LEFT: [u8; DRAW_LEN] = [0; DRAW_LEN];

/// Finds zeros, leaves any bytes and reports any outcome.
fn source(dest: &mut [u8]) -> Result<(), OpaqueError> {
    let dest: &mut [u8; DRAW_LEN] = dest.try_into().unwrap();
    let at: usize = kani::any_where(|&i| i < DRAW_LEN);
    assert!(dest[at] == 0);
    let (read, left) = kani::any();
    *dest = left;
    // SAFETY: a harness has one thread.
    unsafe { (CALLS, READ, LEFT) = (CALLS + 1, read, left) };
    if read { Ok(()) } else { Err(OpaqueError) }
}

fn features() -> Features {
    Features::from_words(kani::any())
}

/// Under an installed source, `draw` calls it once, returns the bytes that it left, and succeeds
/// exactly as `Draw::accepted` says.
#[kani::proof]
#[kani::unwind(113)]
#[kani::stub(crate::cpu::x86_64::features, features)]
fn draw_meets_its_contract() {
    crate::rng::install_entropy_source(source).unwrap();
    let mut out: [u8; DRAW_LEN] = kani::any();
    let r = draw(&mut out);
    // SAFETY: a harness has one thread.
    let (calls, read, left) = unsafe { (CALLS, READ, LEFT) };
    let (mut accepted, mut part) = (read, 0);
    while part < 7 {
        let bytes: [u8; 16] = left[16 * part..16 * part + 16].try_into().unwrap();
        accepted &= u128::from_le_bytes(bytes) != 0;
        part += 1;
    }
    let at: usize = kani::any_where(|&i| i < DRAW_LEN);
    assert!(calls == 1 && out[at] == left[at] && r.is_ok() == accepted);
    kani::cover!(accepted);
    kani::cover!(read && !accepted);
    kani::cover!(!read);
}
