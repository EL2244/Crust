//! The choice of MPC protocol.

use std::str::FromStr;
use tf_core::guard::guarded_deep;
use tf_mpc::{Abb, Security};
use tf_net::Net;
use tf_shamir::{Randomness, Shamir, Tuning};

/// The names of the security levels.
#[cfg(not(feature = "comparisons"))]
pub const SECURITY_LEVELS: [(&str, Security); 1] = [("malicious-128", Security::Malicious128)];
/// The names of the security levels.
#[cfg(feature = "comparisons")]
pub const SECURITY_LEVELS: [(&str, Security); 2] =
    [("malicious-128", Security::Malicious128), ("semi-honest", Security::SemiHonest)];

/// An MPC protocol for an honest majority. `usage.txt` lists the names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Three parties, one corrupt.
    Rep3,
    /// Three or more parties, fewer than half corrupt. By default their number decides the randomness.
    Shamir(Option<Randomness>),
}

impl Backend {
    /// The default for a committee of `members`.
    pub fn for_committee(members: usize) -> Self {
        if members == 3 { Self::Rep3 } else { Self::Shamir(None) }
    }

    /// Sets up a black box for one session, with fresh keys.
    pub fn start(self, net: Net, security: Security) -> tf_net::Result<Box<dyn Abb>> {
        guarded_deep(|| self.start_inner(net, security))
    }

    fn start_inner(self, net: Net, security: Security) -> tf_net::Result<Box<dyn Abb>> {
        Ok(match self {
            Self::Rep3 => Box::new(tf_rep3::Rep3::new(net, security)?),
            Self::Shamir(randomness) => {
                let mut tuning = Tuning::new(net.parties());
                tuning.randomness = randomness.unwrap_or(tuning.randomness);
                Box::new(Shamir::with_tuning(net, security, tuning)?)
            }
        })
    }
}

impl FromStr for Backend {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "rep3" => Ok(Self::Rep3),
            "shamir" => Ok(Self::Shamir(None)),
            "shamir:seeded" => Ok(Self::Shamir(Some(Randomness::Seeded))),
            "shamir:dealt" => Ok(Self::Shamir(Some(Randomness::Dealt))),
            _ => Err("unknown backend"),
        }
    }
}
