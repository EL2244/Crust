//! One signer's proof per payment, on the recursive design's steps.
pub mod device;
pub mod host;
pub mod ideal;
pub mod merge;
pub mod registry;
pub mod statement;
pub mod validator;
pub mod witness;
pub mod world;

use key_proof::{format::*, hash::Chain};
use ledger::net::Net;

/// The network and the format of its key proofs.
pub struct Setting {
    pub net: Net,
    pub fmt: Format,
}
impl Setting {
    pub fn test() -> Setting {
        let net = Net::test();
        let fmt = Format::new(Chain { net: net.net, id: net.chid }, Shape::STANDARD);
        Setting { net, fmt }
    }
}
