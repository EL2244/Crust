//! A call that takes a closure, the read of a table, a mark for ct.sh and room in a list, as macros. Under the flag
//! lean, which the translation sets, each call is its argument alone, each table is formed where it is read, and a list
//! grows with no wipe. No ? and no return may stand in an argument, since the two forms would read them apart.

/// Runs a step that gives nothing in frames of its own, and overwrites 4 KiB of stack after it alone.
#[cfg(not(lean))]
#[macro_export]
macro_rules! clearing_near {
    ($e:expr) => {
        $crate::secret::clearing_near(|| $e)
    };
}

/// The table in a static, formed at its first use.
#[cfg(not(lean))]
#[macro_export]
macro_rules! table {
    ($t:path, $form:path) => {
        &*$t
    };
}

/// Declares e public for ct.sh. It serves verdicts, and the bits by which a draw refuses a word.
#[cfg(not(lean))]
#[collapse_debuginfo(yes)]
#[macro_export]
macro_rules! opened {
    ($e:expr) => {
        $crate::ct::open($e)
    };
}

/// Room for more values in a list, whose old buffer is wiped if it moves.
#[cfg(not(lean))]
macro_rules! room {
    ($list:expr, $more:expr) => {
        $crate::secret::reserve($list, $more)
    };
}

/// The same room, with no wipe.
#[cfg(lean)]
macro_rules! room {
    ($list:expr, $more:expr) => {
        $list.reserve($more)
    };
}

/// e alone.
#[cfg(lean)]
#[macro_export]
macro_rules! opened {
    ($e:expr) => {
        $e
    };
}

/// e alone.
#[cfg(lean)]
#[macro_export]
macro_rules! clearing_near {
    ($e:expr) => {
        $e
    };
}

/// The table, formed here.
#[cfg(lean)]
#[macro_export]
macro_rules! table {
    ($t:path, $form:path) => {
        &$form()
    };
}
