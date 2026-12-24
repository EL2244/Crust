//! Prints transcripts for `lean/Test/Replay/Rep3.lean`.

mod calls;

use tf_mpc::Security;
use tf_rep3::{DEFAULT_TRANSCRIPT_LIMIT, Rep3};

fn main() {
    calls::print(3, &[vec![0], vec![1], vec![2]], |net, limit| {
        let mut abb = Rep3::new(net, Security::Malicious128)?;
        abb.set_transcript_limit(limit.unwrap_or(DEFAULT_TRANSCRIPT_LIMIT));
        Ok(abb)
    });
}
