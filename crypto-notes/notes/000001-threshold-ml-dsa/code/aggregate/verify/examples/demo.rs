//! Opens a header, loads its systems and checks a stored aggregate, on its message and on another.
use aggregate_vectors::{Text, cases, file};
use aggregate_verify::two_layer::{load_for, open, verify};
use aggregate_verify::{Id, Message, Need};

fn main() {
    let all = cases("two-layer");
    let named = |c: &&aggregate_vectors::Json| c.get("aggregate").text() == "16";
    let Text { ctx, body, .. } = Text::of_case(all.get("cases").list().iter().find(named).unwrap());

    // The verifier holds the identifier of the list, and no key.
    let id = Id::trusted(&file("two-layer", "id", "256")).unwrap();
    let header = open(&file("two-layer", "header", "256"), &id).unwrap();
    let systems = load_for(&header);
    let aggregate = file("two-layer", "aggregate", "16");
    let check = |body: &[u8]| {
        verify(&systems, &header, &Message::new(&ctx, body).unwrap(), &aggregate, Need::MoreThan(1, 2))
    };
    let signers = check(&body).unwrap();
    println!("{} bytes show {} signers of 256", aggregate.len(), signers.indices().count());
    println!("on another message: {:?}", check(b"another message").unwrap_err());
}
