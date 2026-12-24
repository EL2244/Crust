//! Runs every lie, with all checks and with its own deleted, and lists the checks that the runs reach but no lie aims at.
use prime_device::lies::*;
use prime_ledger::check::{reached, Refusal};

fn main() {
    let scenes = [Scene::new(false), Scene::new(true)];
    let (all, mut wrong, mut seen) = (lies(), 0, std::collections::BTreeSet::new());
    for lie in &all {
        let ((with, without), checks) = reached(|| run(lie, &scenes[lie.folded as usize]));
        seen.extend(checks);
        let good = match lie.rule {
            "" => with.as_ref().is_ok_and(|r| r.starts_with("not mined")),
            rule => with == Err(Refusal(rule)) && without.is_ok(),
        };
        let show = |r: Result<String, Refusal>| r.unwrap_or_else(|e| format!("refused by {e}"));
        let deleted = [&[lie.rule], lie.also].concat().join(", ");
        match lie.rule {
            "" => println!("{}: approved, {}", lie.what, show(with)),
            _ => println!("{}: {}; without {deleted}: {}", lie.what, show(with), show(without)),
        }
        if !good {
            println!("  UNEXPECTED");
            wrong += 1;
        }
    }
    let ours = |c: &&str| ["V", "M", "K", "J", "a", "1", "4", "7"].iter().any(|p| c.starts_with(p));
    let tried = |c: &&str| all.iter().any(|l| l.rule == *c || l.also.contains(c));
    let (checks, untried): (Vec<_>, Vec<_>) = seen.into_iter().filter(ours).partition(tried);
    println!("{} lies on {} checks, {wrong} unexpected; no lie for {}", all.len(), checks.len(), untried.join(", "));
    std::process::exit(wrong);
}
