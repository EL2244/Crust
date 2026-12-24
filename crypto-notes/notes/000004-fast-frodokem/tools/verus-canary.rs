//! One item for each thing that `verus_trusted.py` refuses or lists, each marked with the first
//! words of its findings or with its lines, and `proves`, `takes_a_ghost`, `Derived`'s `eq` and
//! `Known`'s `fmt`, which it passes and does not list.
use vstd::prelude::*;

macro_rules! suppose {
    ($fact:expr) => {
        proof! { assume($fact); } // refused: `assume`/`admit`
    };
}
verus! {
fn assumes(x: u8) -> (r: u8) ensures r == 0 { proof { assume(x == 0); } x } // refused: `assume`/`admit`

proof fn admits() ensures false { use vstd::prelude::admit as other; other(); } // refused: `assume`/`admit`

fn proves(x: u8) -> (r: u8) ensures r == x { x }

fn adds(x: u8) -> u8 { x.wrapping_add(1) } // listed: library core::num::impl::wrapping_add

axiom fn declared() ensures false; // refused: axiom

#[verifier::external_body]
proof fn unread() ensures false {} // refused: axiom

pub assume_specification[u8::reverse_bits](x: u8) -> (r: u8) ensures r == 0; // refused: assumed

#[verifier::external_fn_specification]
pub fn reverses(x: u16) -> (r: u16) ensures r == 0 { x.reverse_bits() } // refused: assumed

fn spins() { let _quote = "\"\\"; #[verifier::assume_termination] loop {} } // refused: assumed

#[verifier::assume_termination]
fn spins_too() { loop {} } // refused: assumed `#[verifier::assume_termination]`

#[verifier::external_body]
fn trusted() -> (r: u8) ensures r == 0 { 0 } // listed: contract canary::trusted 7580174a

uninterp spec fn opaque() -> bool; // listed: uninterpreted canary::opaque

pub trait Law { proof fn holds() ensures false; }
pub struct Known;

impl Known {
    #[verifier::external_body]
    fn trusted() {} // listed: contract canary::{impl Known}::trusted a97e6574
}

#[verifier::external_body]
pub struct Hidden; // listed: type canary::Hidden

impl Hidden {
    #[verifier::type_invariant]
    spec fn holds(&self) -> bool { false } // listed: invariant canary::Hidden
}

mod shown {
    use vstd::prelude::*;
    pub struct Shown(());
    impl Shown {
        #[verifier::type_invariant]
        spec fn holds(&self) -> bool { false } // listed: invariant canary::shown::Shown
    }
}

#[verifier::external_type_specification]
pub struct ExSpecified(Specified); // listed: type canary::Specified

#[verifier::external_trait_specification]
#[verifier::external_trait_extension(WriteSpec via WriteSpecImpl)] // listed: claim canary: canary::WriteSpec
pub trait ExWrite {
    type ExternalTraitSpecificationFor: core::fmt::Write;
    spec fn written(&self) -> bool;
    fn write_str(&mut self, text: &str) -> core::fmt::Result; // listed: trait core::fmt::Write::write_str
}

impl WriteSpecImpl for Known { // listed: claim canary: canary::WriteSpec
    open spec fn written(&self) -> bool { true }
}

#[verifier::exec_allows_no_decreases_clause]
fn runs() { loop {} } // listed: unbounded canary::runs

#[verifier::external]
impl Default for Known { fn default() -> Self { Self } } // listed: unread canary: core::default::Default::default

#[derive(PartialEq, Structural)] // listed: claim canary::_: verus_builtin::Structural
pub struct Derived;

impl vstd::std_specs::cmp::PartialEqSpecImpl for Known { // listed: claim canary: vstd::std_specs::cmp::PartialEqSpec
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Known) -> bool { false }
}
}
pub struct Specified;
impl PartialEq for Known { fn eq(&self, _: &Self) -> bool { true } } // listed: unread canary: core::cmp::PartialEq::eq
impl core::fmt::Write for Known { fn write_str(&mut self, _: &str) -> core::fmt::Result { Ok(()) } } // listed: unread canary: core::fmt::Write::write_str
impl core::fmt::Debug for Known { fn fmt(&self, _: &mut core::fmt::Formatter) -> core::fmt::Result { Ok(()) } }
impl Drop for Unknown { fn drop(&mut self) {} } // listed: unread canary: drop
// listed: unread canary: canary::Law::holds
// listed: unread canary: vstd::view::View::view
pub struct Unknown;
impl Law for Known { fn holds() {} } // refused: axiom
impl Law for Unknown { fn holds() {} } // refused: axiom
// listed: unread canary: holds
impl Known { pub fn inherent() {} } // listed: unread canary: inherent
pub fn free() {} // listed: unread canary: free
pub mod silent { pub fn free() {} } // listed: module canary::silent
impl View for Known { type V = u8; fn view(&self) -> u8 { 0 } } // refused: axiom

#[verus_verify]
#[verus_spec(r => ensures r == 0)]
fn assumes_in_a_macro(x: u8) -> u8 {
    suppose!(x == 0);
    x
}

#[verus_verify]
#[verus_spec(with Ghost(x): Ghost<u8> ensures x == x)]
fn takes_a_ghost() {}
