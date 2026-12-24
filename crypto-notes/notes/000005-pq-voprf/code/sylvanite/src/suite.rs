//! The suites as types, and the lengths of their messages.

use sylvanite_core::params::{self, MODE_PLAIN};
use sylvanite_core::params::SK_BYTES;
use sylvanite_core::{sizes, suites};

mod sealed {
    pub trait Sealed {}
}

/// A parameter set and mode. A key serves one suite.
pub trait Suite: sealed::Sealed + 'static {
    const NAME: &'static str;
    #[doc(hidden)]
    const PARAMS: &'static params::Suite;
    const ID: u8 = Self::PARAMS.id;
    /// Inputs that one request evaluates.
    const OUTPUTS: usize = Self::PARAMS.n_main;
    /// Whether requests carry a public tag (`info`). If not, `info` must be empty.
    const TAGGED: bool = Self::PARAMS.tau == 2;
    /// Whether the client detects a server that answers with anything but the published key.
    const VERIFIABLE: bool = Self::PARAMS.mode != MODE_PLAIN;
    const MIN_PUBLIC_KEY_LEN: usize = sizes::min_public_key(Self::PARAMS);
    const MAX_PUBLIC_KEY_LEN: usize = sizes::max_public_key(Self::PARAMS);
    const SHORT_KEY_LEN: usize = sizes::short_key(Self::PARAMS);
    const SECRET_KEY_LEN: usize = SK_BYTES;
    const EVALUATION_KEY_LEN: usize = sizes::evaluation_key(Self::PARAMS);
    const MIN_REQUEST_LEN: usize = sizes::min_request(Self::PARAMS);
    const MAX_REQUEST_LEN: usize = sizes::max_request(Self::PARAMS);
    const RESPONSE_LEN: usize = sizes::response(Self::PARAMS);
}

/// Suites with one input per request.
pub trait Single: Suite {}

macro_rules! suite {
    ($name:ident, $doc:literal $(, $single:ident)?) => {
        #[doc = $doc]
        #[derive(Clone, Copy, Debug)]
        pub struct $name;
        impl sealed::Sealed for $name {}
        impl Suite for $name {
            const NAME: &'static str = stringify!($name);
            const PARAMS: &'static params::Suite = &suites::$name;
        }
        $(impl $single for $name {}
        const _: () = assert!(<$name as Suite>::OUTPUTS == 1);)?
    };
}

suite!(P192T, "OPRF with a public tag. Not verifiable: do not use it for tokens.", Single);
suite!(V192, "Verifiable OPRF.", Single);
suite!(V192T, "Verifiable OPRF with a public tag.", Single);
suite!(B192, "Verifiable OPRF on 31 inputs per request.");
