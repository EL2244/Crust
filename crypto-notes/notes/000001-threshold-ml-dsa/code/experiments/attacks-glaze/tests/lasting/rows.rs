//! Two sets of keys on rows give the share.
use crate::seats::{key, role, true_key};
use attacks_glaze::lasting::{Cast, Run, VICTIM, agree};
use attacks_glaze::report;
use real::columns::Verifier;
use real::member::Member;
use real::params::{COLUMNS, Form, WIDTH};
use real::store::Loaded;
use real::zq::{Zq, lagrange};

/// The columns with two digits.
fn moved(a: &Verifier, b: &Verifier) -> Vec<usize> {
    (0..COLUMNS).filter(|&c| a.held.digits[c] != b.held.digits[c]).collect()
}

/// A key is the digit times the value less a tag, so each column with two digits shows its values. Twelve columns fix
/// a row.
fn share(a: &Verifier, b: &Verifier, count: usize) -> Vec<Zq> {
    let moved = moved(a, b);
    let (used, rows) = (&moved[..WIDTH], a.keys.rows);
    let points = Vec::from_iter(used.iter().map(|c| WIDTH + c));
    let over = |c: usize| Zq::from_i64(a.held.digits[c] as i64 - b.held.digits[c] as i64).inverse();
    let weight = |x| Vec::from_iter((0..WIDTH).map(|l| lagrange(&points, l, x) * over(used[l])));
    let weights = Vec::from_iter((1..=WIDTH as i64).map(weight));
    let value = |x: usize| {
        let at = |l: usize| used[l] * rows + x / WIDTH;
        let term = |l| weights[x % WIDTH][l] * (a.keys.data[at(l)] - b.keys.data[at(l)]);
        (0..WIDTH).fold(Zq::ZERO, |sum, l| sum + term(l))
    };
    (0..count).map(value).collect()
}

/// The play and its controls at T = 2, N = 4. The refusals are those of the two controls on the replay. On a small form
/// the cheater takes both roles, and two more controls run.
pub fn plays(name: &str, cast: &Cast, member: &dyn Fn(usize) -> Member, count: usize, refusals: &str) {
    let small = count < Form::LATE.keyed();
    let load = |run: &Run, i| Loaded::settled(&member(i), &run.of(i)[0], &run.of(i)[1]).expect("it loads");
    let held = |run: &Run, i| load(run, i).store().share()[..count].to_vec();
    let first = cast.first();
    for cheater in 1..2 + small as usize {
        let honest = [3 - cheater, 3];
        let truth = true_key(honest, [&held(&first, honest[0]), &held(&first, honest[1])]);
        let read = |run: &Run| {
            let (old, new) = (load(&first, cheater), load(run, cheater));
            let found = share(old.facing(VICTIM).1, new.facing(VICTIM).1, count);
            let whole = key([VICTIM, cheater], [&found, &held(&first, cheater)]);
            let (old, new) = (agree(&found, &held(&first, VICTIM)), agree(&found, &held(run, VICTIM)));
            format!("share of the first run {old}, of this run {new}, engine key {}", agree(&whole, &truth))
        };
        let again = cast.replay(&first, cheater, 0, 0).expect("the replay passes");
        let stored = if again.name == first.name { "the old name" } else { "a new name" };
        let play = format!("{name}, beside {}", role(cheater));
        let each = |x| {
            format!(
                "share of the first run {x} of {count}, of this run {x} of {count}, engine key {x} of {count}"
            )
        };
        report(
            &format!("{play}: bytes and count repeat"),
            &format!("party 0 stores under {stored}; {}", read(&again)),
            &format!("party 0 stores under the old name; {}", each(count)),
        );
        report(&format!("{play}: control, the replay"), &cast.refusals(&first, cheater), refusals);
        if small && cheater == 1 {
            let (old, new) = (load(&first, cheater), load(&cast.unchanged(&first, cheater), cheater));
            let two = moved(old.facing(VICTIM).1, new.facing(VICTIM).1).len();
            let found = format!("{two} columns with two digits");
            report(&format!("{play}: control, the root stays"), &found, "0 columns with two digits");
            report(&format!("{play}: control, a new set-up"), &read(&cast.second(cheater)), &each(0));
        }
    }
}
