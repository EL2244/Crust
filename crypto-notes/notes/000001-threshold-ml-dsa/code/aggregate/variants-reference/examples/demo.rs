//! Checks a stored aggregate of each form, and the first case of the form that a proof refuses.
#[path = "../tests/common/mod.rs"]
mod common;
use aggregate_vectors::cases;
use shared::Checks;

fn main() {
    common::lists();
    for form in common::FORMS {
        let all = cases(form);
        let first =
            |verdict| all.get("cases").list().iter().find(|c| c.get("verdict").text() == verdict).unwrap();
        let start = std::time::Instant::now();
        common::run(form, first("accept"), &mut Checks::default()).expect("it verifies");
        let (took, refused) = (start.elapsed(), first("Proof"));
        let refusal = common::run(form, refused, &mut Checks::default()).unwrap_err();
        let name = |c: &aggregate_vectors::Json| c.get("case").text().to_string();
        println!("{form}: {} passes in {took:.0?}; {}: {refusal:?}", name(first("accept")), name(refused));
    }
}
