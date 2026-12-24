//! Macros for four calls that run a closure, for tables that are formed at their first use, and for the marks
//! of `ct.sh`. Each macro expands to the call that it names.
//!
//! The translation to Lean reads each macro as its argument alone (`clearing!(e)` as `e`), and `table!(T,
//! form)` as a table that `form()` makes at each use. So `twice!` forms its value once, and `anew!` stays a
//! second forming. No `?` and no `return` may stand in an argument: there they would leave the closure, not the
//! function. It reads `opened_slice!` as no step and `alike!` as `==`.

/// Runs `e` through `secret::clearing`, in frames of its own, on stack that is overwritten before and after.
macro_rules! clearing {
    ($e:expr) => {
        $crate::secret::clearing(|| $e)
    };
}

/// Runs `e` through `secret::clearing_near`, for a step that returns nothing.
macro_rules! clearing_near {
    ($e:expr) => {
        $crate::secret::clearing_near(|| $e)
    };
}

/// Forms a value a second time through `guard::anew`, for a guard or a test to compare with the first.
macro_rules! anew {
    ($e:expr) => {
        $crate::guard::anew(|| $e)
    };
}

/// Forms the value twice through `guard::twice`, and the guard requires the two results to be equal.
macro_rules! twice {
    ($e:expr) => {
        $crate::guard::twice(|| $e)
    };
}

/// Gives a reference to the table in the static `T`, which `form` makes at its first use. The expansion only
/// dereferences `T`. The argument `form` is there for the translation to Lean.
macro_rules! table {
    ($t:path, $form:path) => {
        &*$t
    };
}

/// Declares a value public for `ct.sh`: a verdict, or a bit by which a draw refuses a word.
#[collapse_debuginfo(yes)]
macro_rules! opened {
    ($e:expr) => {
        ct::open($e)
    };
}

/// Declares the values of a slice public for `ct.sh`, as when the party sends them.
#[collapse_debuginfo(yes)]
macro_rules! opened_slice {
    ($e:expr) => {
        ct::open_slice($e)
    };
}

/// Whether two vectors of secret values are equal, through `guard::alike`, which has no early exit.
macro_rules! alike {
    ($a:expr, $b:expr) => {
        $crate::guard::alike(&$a, &$b)
    };
}
