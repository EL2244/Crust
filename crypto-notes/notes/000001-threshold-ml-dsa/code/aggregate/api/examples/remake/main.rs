//! Makes the tables, the pins and the vectors again, and writes them where they lie in the tree. In the cases it writes
//! the values that are fitted to a proof, and keeps the rest. These values, and the aggregates with a false step or
//! with nonces at the edge of their test, need the feature cheat. With the argument pins or objects it does that part
//! alone, and words after objects choose the files whose paths hold one of them. After new pins, build again before
//! the objects.
#[path = "../../tests/common/mod.rs"]
mod common;
mod pins;

use aggregate_vectors::{FORMS, folder};
use common::objects::{forged_list, make};

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    let (part, verify) =
        (words.first().map_or("", |x| x), std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../verify"));
    if part != "objects" {
        pins::write(&verify, &folder())
    }
    if part != "pins" {
        let wanted = |path: &str| words.len() < 2 || words[1..].iter().any(|w| path.contains(w));
        for form in FORMS {
            make(form, &|file| wanted(&format!("{form}/{file}")), &mut |file, bytes| {
                std::fs::write(folder().join(form).join(file), bytes).unwrap();
                println!("{form}/{file}")
            })
        }
        if wanted("forged-28.trc") {
            std::fs::write(verify.join("vectors/forged-28.trc"), forged_list()).unwrap();
            println!("forged-28.trc")
        }
        if !cfg!(feature = "cheat") {
            println!("not made: the files that need the feature cheat")
        }
    }
}
