//! accumulate ours|liboqs COUNT [SET]: per set, a hash of the transcripts on COUNT fixed inputs, which cycle
//! through the five targets, and the counts of inputs that end with the encapsulated secret, with another
//! secret, with a key and with a refusal.

use fastfrodo_fuzz::{Kem, SETS, TARGETS, ours::Ours, transcript};
use sha3::digest::{ExtendableOutput, Update, XofReader};

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let kem: &dyn Kem = match &*args[1] {
        "ours" => &Ours,
        #[cfg(feature = "liboqs")]
        "liboqs" => &fastfrodo_fuzz::liboqs::Liboqs,
        _ => panic!("ours or liboqs"),
    };
    let count: usize = args[2].parse().unwrap();
    for (i, set) in SETS.iter().enumerate().filter(|(_, set)| args.get(3).is_none_or(|name| name == set.name())) {
        #[cfg(feature = "liboqs")]
        if args[1] == "liboqs" && !fastfrodo_fuzz::liboqs::has(*set) {
            continue;
        }
        let mut inputs = sha3::Shake128::default().chain(set.name()).finalize_xof();
        let (mut hash, mut ends) = (sha3::Shake128::default(), [0; 4]);
        for case in 0..count {
            let mut input = [0; 10 + 6 * 3];
            inputs.read(&mut input);
            input[0] = i as u8;
            let edits = [0, 1, 1, 3][usize::from(input[1] >> 6)];
            let out = transcript(kem, TARGETS[(case + 4) % 5], &input[..10 + 6 * edits]);
            for part in &out {
                hash.update(&part.as_ref().map_or(u32::MAX, |part| part.len() as u32).to_le_bytes());
                hash.update(part.as_deref().unwrap_or_default());
            }
            match &out[..] {
                [] => (),
                [.., None] => ends[3] += 1,
                [_, _, sent, found] => ends[usize::from(sent != found)] += 1,
                _ => ends[2] += 1,
            }
        }
        let hash: String = hash.finalize_boxed(16).iter().map(|byte| format!("{byte:02x}")).collect();
        println!("{} {count} {hash} {ends:?}", set.name());
    }
}
