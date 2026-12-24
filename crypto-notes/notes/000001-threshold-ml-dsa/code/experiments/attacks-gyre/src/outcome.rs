//! Runs a play beside its control, and holds both outcomes against a line of a file in outcomes.
use crate::switch::Switch;
use std::sync::Mutex;

/// Runs the call on a thread of its own, with these switches on.
pub fn under<T: Send>(switches: &[(Switch, usize)], call: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, || {
            switches.iter().for_each(|switch| switch.0.set(switch.1));
            call()
        });
        thread.unwrap().join().unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// The call for each number below count, on four threads under the switches of this one.
pub fn spread<T: Send>(count: u64, call: impl Fn(u64) -> T + Sync) -> Vec<T> {
    Switch::spread(count, call)
}

/// One move with these rules dropped, and the same move under all rules. The first outcome must begin with the gain,
/// and the second must not.
pub fn dropped(file: &str, name: &str, rules: &[Switch], gain: &str, play: impl Fn() -> String + Sync) {
    let on: Vec<_> = rules.iter().map(|&rule| (rule, 1)).collect();
    let (first, second) = both(|| under(&on, &play), || under(&[], &play));
    stored(file, name, gain, ("dropped", &first), ("kept", &second));
}

/// The same on hosts for which these switches are on in both runs.
pub fn dropped_on(
    file: &str,
    name: &str,
    on: &[Switch],
    rules: &[Switch],
    gain: &str,
    play: impl Fn() -> String + Sync,
) {
    let set = |list: &[Switch]| list.iter().map(|&switch| (switch, 1)).collect::<Vec<_>>();
    let (first, second) = both(|| under(&set(&[on, rules].concat()), &play), || under(&set(on), &play));
    stored(file, name, gain, ("dropped", &first), ("kept", &second));
}

/// One move beside an event that the model excludes or a limit names, such as a copy, a fault or a read, and the same
/// move without it. The play is told which of the two it is. The switches are on in both runs.
pub fn event(
    file: &str,
    name: &str,
    on: &[(Switch, usize)],
    gain: &str,
    play: impl Fn(bool) -> String + Sync,
) {
    let (first, second) = both(|| under(on, || play(true)), || under(on, || play(false)));
    stored(file, name, gain, ("with", &first), ("without", &second));
}

fn both<T: Send>(a: impl FnOnce() -> T + Send, b: impl FnOnce() -> T + Send) -> (T, T) {
    std::thread::scope(|scope| {
        let first = scope.spawn(a);
        let second = b();
        (first.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)), second)
    })
}

fn stored(file: &str, name: &str, gain: &str, play: (&str, &str), control: (&str, &str)) {
    line(file, name, &format!("{}: {} | {}: {}", play.0, play.1, control.0, control.1));
    assert!(play.1.starts_with(gain), "{name}: the play does not give {gain}");
    assert!(!control.1.starts_with(gain), "{name}: the control gives {gain}");
}

/// Holds a text against the line of this name. With WRITE_VECTORS=1 it writes the line.
pub fn line(file: &str, name: &str, text: &str) {
    static FILES: Mutex<()> = Mutex::new(());
    let _alone = FILES.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    println!("{name} = {text}");
    let path = format!("{}/outcomes/{file}.txt", env!("CARGO_MANIFEST_DIR"));
    let (old, head) = (std::fs::read_to_string(&path).unwrap_or_default(), format!("{name} = "));
    if std::env::var("WRITE_VECTORS").is_ok_and(|v| v == "1") {
        let mut lines: Vec<_> = old.lines().filter(|l| !l.starts_with(&head)).map(String::from).collect();
        lines.push(head + text);
        lines.sort();
        std::fs::write(&path, lines.join("\n") + "\n").unwrap();
    } else {
        let found = old.lines().find_map(|l| l.strip_prefix(&head));
        assert_eq!(found, Some(text), "the outcome of {name} differs from {path}");
    }
}
