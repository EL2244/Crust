mod circuit;
mod expr;
mod field;
mod hash;
mod mmask;
mod multi;
mod ntt;
mod tests;
mod umask;
mod uni;
mod whir;
fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("u-cost") => tests::u_cost(),
        Some("u-couple") => tests::u_couple(),
        Some("u-keys") => tests::u_keys(),
        Some("m-cost") => tests::m_cost(),
        Some("m-couple") => tests::m_couple(),
        Some("m-keys") => tests::m_keys(),
        _ => {
            eprintln!("usage: u-cost | u-couple | u-keys | m-cost | m-couple | m-keys");
            std::process::exit(2)
        }
    }
}
