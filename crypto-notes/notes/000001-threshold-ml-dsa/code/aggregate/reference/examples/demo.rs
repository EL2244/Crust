//! Verifies an aggregate of 171 signatures under a list of 256 keys, and checks an inner proof as an aggregator would.
#[path = "../tests/common/mod.rs"]
mod common;
use aggregate_reference::aggregate::{Need, verify};
use aggregate_reference::inner::check_inner;
use aggregate_reference::tables::load;
use common::{file, header, inner_tables, signed, term_list};

fn main() {
    // A verifier holds the list's header, opened under its identifier, and tables that are tied to the printed keys.
    let (list, tables) = (header("256"), [load(&term_list(16)).expect("the list gives a key")]);
    let (message, aggregate) = (signed(), file("aggregate", "16"));
    let signers = verify(&list, &tables, &message, &aggregate, Need::Above(2, 3)).expect("it verifies");
    println!("{} bytes show that {} of {} keys signed", aggregate.len(), signers.len(), list.keys());

    let refusal = verify(&list, &tables, b"\0\0another message", &aggregate, Need::Above(2, 3)).unwrap_err();
    println!("on another message the aggregate is refused: {refusal:?}");

    let (list, proof) = (header("253"), file("inner", "253"));
    let pairs: Vec<(usize, &[u8])> = (0..list.keys()).map(|i| (i, &message[..])).collect();
    let covered = check_inner(&list, &pairs, &proof, &inner_tables(8, 16)).expect("it checks");
    println!("an inner proof of {} bytes covers {} keys", proof.len(), covered.len());
}
