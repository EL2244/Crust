//! Guards against a single transient fault in a party's machine. Each guard reads values that the party holds
//! and can only end the run. A guard that finds a fault sets a flag, and once it is set no further message
//! leaves and no stored share is written. The flag belongs to the thread, and `Steps::run` reads and clears
//! it after the steps that it ran. The guards are a best effort. The translation to Lean reads `hold` as an
//! assertion, keeps the second forming of `anew`, and forms the value of `twice` once.
use core::cell::Cell;
use core::hint::black_box;

use zeroize::DefaultIsZeroes;

use crate::End;
use crate::secret::Secret;

thread_local! {
    /// Whether a guard has found a fault in the step that this thread runs.
    static FOUND: Cell<bool> = const { Cell::new(false) };
}

/// Sets the fault flag unless `holds` is true.
pub fn hold(holds: bool) {
    if !opened!(black_box(holds)) {
        FOUND.set(true);
    }
}

/// Ends the run with `End::Source` if the fault flag is set, and clears the flag.
pub fn clear() -> Result<(), End> {
    if FOUND.take() { Err(End::Source) } else { Ok(()) }
}

/// Forms a value a second time, for the comparison in `twice`.
pub fn anew<T>(form: impl FnOnce() -> T) -> T {
    form()
}

/// Forms a vector of values twice and sets the fault flag if the two differ. Each share or padded value that
/// a party computes after the commit point and sends goes through this, since one lost term would give the
/// coordinator and f parties the value under it. Both formings read the same inputs, so a fault there passes.
pub fn twice<T: DefaultIsZeroes + PartialEq>(form: impl Fn() -> Secret<Vec<T>>) -> Secret<Vec<T>> {
    let first = form();
    hold(alike(&first, &anew(black_box(&form))));
    first
}

/// Whether two lists of secret values are equal. It reads both to the end, and only the verdict is public.
pub fn alike<T: PartialEq>(a: &[T], b: &[T]) -> bool {
    opened!(black_box(a.iter().zip(b).fold(a.len() == b.len(), |all, (x, y)| all & (x == y))))
}
