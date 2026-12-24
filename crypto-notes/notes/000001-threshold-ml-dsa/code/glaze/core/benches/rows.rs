//! Benchmark rows: bytes, rounds and processor time of signing through the coordinator, each signature checked by the
//! stock verifiers. Coins are dealt here, and the benchmark signing of glaze-engine runs the same cells on the engine's
//! coins. Keys are dealt at T of T, and come from rime-wider's big deal at T of N, checked on all signer sets.
//! cargo bench -p glaze --bench rows [-- quick | T-of-N ...]
//!
//! A run uses up one pool of blocks= blocks (by default twice the number in signatures=), with stock= blocks (4 by
//! default) committed before each message. A Commit for which a message waits counts as online, and rounds-commit
//! counts the others. A message that outlasts the pool goes on with a spare one, whose used blocks count at the price
//! of the first. The rows on a first signature come from firsts= runs on small pools for each key.
//! The rows at 13 of 19 and 17 of 25 run only when named (13-of-19, 17-of-25), in both formats unless format=65 or
//! format=87 is named, with T and with all N signing. There a key is checked on the sets that sign, or with check=all on
//! all sets (and repeats=0 leaves out the signing), which at 17 of 25 takes 21 GB and 20 to 60 core-hours a key, by
//! estimate. If both sizes run, the smaller counts only seeds that passed at N. The words signers=, keys= (41
//! at most) and repeats= narrow or lengthen a run, and threads= (8 by default) share dealing and check.
mod cells;
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

fn main() {
    cells::run(&cells::measure::DEALT);
}
