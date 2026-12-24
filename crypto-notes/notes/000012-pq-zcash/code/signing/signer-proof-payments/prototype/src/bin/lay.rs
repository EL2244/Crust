//! lay SRC DIR: reads the parts SRC/p.ID that Lean exports, and writes to DIR the parts with the text of Chk, the circuit c.ID,
//! the advice a.ID, t.ID and f.ID for the check in Lean, the plan w.ID by which the prover fills the parts, and the key.
//! lay SRC DIR RULE: the same without a rule of the link, or without Chk's test of columns, for controls.
use key_proof::text::Check;
use signer_proof::{registry::*, witness::MERGER_SLOTS, Setting};

fn main() {
    let (a, s) = (&std::env::args().collect::<Vec<_>>(), &Setting::test());
    let columns = || (0..MERGER_SLOTS).map(|i| Rule::Chk(Check::Columns(i))).collect();
    let off = &a.get(3).map_or(vec![], |r| r.parse().map_or_else(|_| columns(), |n| vec![Rule::Link(n)]));
    std::fs::create_dir_all(&a[2]).unwrap();
    std::fs::copy(format!("{}/n.11", a[1]), format!("{}/n.11", a[2])).unwrap();
    let one = |id: u64| {
        let sizes = lay(s, &a[1], &a[2], id as usize, off);
        if off.is_empty() {
            println!("{sizes}");
        }
    };
    std::thread::scope(|t| fifteen().iter().map(|x| x.id).for_each(|id| _ = t.spawn(move || one(id))));
    std::fs::write(format!("{}/k", a[2]), prover::hash::bytes_of(&prover::registry::block_file())).unwrap();
    std::fs::write(format!("{}/key", a[2]), ledger::bytes(&[system(s, &a[2]).proofs.key])).unwrap();
}
