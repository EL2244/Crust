//! `tfaest serve`, except that it damages its answers in `--round` 1 or 2. For `tools/service.py`.

use tf_cli::options::Options;
use tf_cli::service::{party::Party, wire::Call};

fn main() -> tf_cli::Result<()> {
    let mut options = Options::from_arguments(std::env::args().skip(1))?;
    let round: u8 = options.required("round")?;
    let party = Party::open(options)?;
    party.listen(|call| {
        let mut answer = party.answer(call)?;
        if matches!((round, call), (1, Call::Round1 { .. }) | (2, Call::Round2 { .. })) {
            answer[0] ^= 1;
        }
        Ok(answer)
    })
}
