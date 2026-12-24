//! demo [T N f] [rounds=2|3] [seed=S] [batches=B] [false=NATS] [save=FILE]: one run, with its report and its sums. The
//! file takes the sums after each batch. demo T N f [rounds=2|3] sum=FILE: the report on all sums in a file.
use frazil::profile::{Form, Profile};
use frazil_opened::{play::play, report::report, tally::Tally};

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    let word = |name: &str| words.iter().find_map(|a| a.strip_prefix(name)?.strip_prefix('='));
    let number = |name: &str, or: f64| word(name).map_or(or, |x| x.parse().expect("a number"));
    let cell: Vec<usize> = words.iter().filter_map(|a| a.parse().ok()).collect();
    let [t, n, f] = if cell.is_empty() { [5, 7, 2] } else { cell.try_into().expect("T, N and f") };
    let form = if number("rounds", 3.0) == 3.0 { Form::Three } else { Form::Two };
    let p = Profile::row(form, t, n, f).expect("a row");
    let mut tally = Tally::default();
    if let Some(file) = word("sum") {
        tally.read(&std::fs::read_to_string(file).expect("a file"));
        return print!("{}", report(&p, &tally));
    }
    let mut save =
        |t: &Tally| word("save").into_iter().for_each(|x| std::fs::write(x, t.lines()).expect("a write"));
    let (seed, batches) = (number("seed", 1000.0) as u64, number("batches", 4.0) as usize);
    tally = play(&p, seed, batches, number("false", 0.0), &mut save);
    print!("{}{}", report(&p, &tally), tally.lines());
}
