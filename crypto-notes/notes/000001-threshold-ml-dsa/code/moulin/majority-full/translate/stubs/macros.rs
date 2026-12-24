//! The translation to Lean reads this file in place of src/macros.rs. Each macro is its argument alone, table! is the
//! table as its function forms it, alike! is ==, and opened_slice! is nothing.

macro_rules! clearing {
    ($e:expr) => {
        $e
    };
}

macro_rules! clearing_near {
    ($e:expr) => {
        $e
    };
}

macro_rules! anew {
    ($e:expr) => {
        $e
    };
}

macro_rules! twice {
    ($e:expr) => {{
        let formed: $crate::secret::Secret<Vec<_>> = $e;
        formed
    }};
}

macro_rules! table {
    ($t:path, $form:path) => {
        &$form()
    };
}

macro_rules! opened {
    ($e:expr) => {
        $e
    };
}

macro_rules! opened_slice {
    ($e:expr) => {};
}

macro_rules! alike {
    ($a:expr, $b:expr) => {
        $a == $b
    };
}
