//! Campaigns with planted faults, each behind several bytes that no fixed list of changes holds. The driver must find
//! all of them and nothing in the sound run.
use harness::hostile::{Report, Watch, campaign};
use harness::{Meter, To};

#[global_allocator]
static WATCH: Watch = Watch;

/// True if three bytes from this place on have a form that no single change gives. Each is a branch of its own.
fn trapped(message: &[u8], at: usize) -> bool {
    let byte = |i: usize| std::hint::black_box(message.get(at + i).copied().unwrap_or(3));
    byte(0) == 1 && byte(1) > 200 && byte(2) == 0
}

/// Three parties run two rounds. A party refuses a changed message in the second round, after the trap.
fn play(trap: impl Fn(&[u8]) -> bool + Sync) -> Report {
    let run = |meter: &mut Meter, _| {
        meter.round(&[0, 1, 2], &mut [(); 3], To::All(&[1; 8]), |_, _, _| Ok::<_, ()>(vec![2; 8]));
        let honest = [3; 40];
        let step = |_, _: &mut (), m: &[u8]| if trap(m) || m == honest { Ok(m.to_vec()) } else { Err(()) };
        harness::meter::all(meter.round(&[0, 1, 2], &mut [(); 3], To::All(&honest), step))
    };
    campaign(|| Meter::new(3), run)
}

#[test]
fn sound() {
    play(|_| false).assert_clean();
}

#[test]
fn a_panic() {
    play(|m| trapped(m, 0) && panic!("planted")).assert_clean();
}

#[test]
fn a_panic_at_the_end_of_a_message() {
    play(|m| m.len() > 2 && trapped(m, m.len() - 3) && panic!("planted")).assert_clean();
}

#[test]
fn a_large_request() {
    play(|m| trapped(m, 4) && std::hint::black_box(vec![1u8; 1 << 24]).is_empty()).assert_clean();
}

#[test]
fn a_run_that_does_not_end() {
    play(|m| trapped(m, 0) && loop {}).assert_clean();
}

/// The test itself checks the report.
#[test]
fn a_change_that_is_borne() {
    let report = play(|m| trapped(m, 0));
    assert!(report.borne.iter().all(|line| !line.contains("step: 1") || line.contains("from_party: true")));
}

/// The fault shows only if all three parties get the same changed message.
#[test]
fn a_change_for_all_parties() {
    let run = |meter: &mut Meter, _| {
        let echo = |_, _: &mut (), m: &[u8]| Ok::<_, ()>(m.to_vec());
        let heard = meter.deliver(&[0, 1, 2], &mut [(); 3], To::All(&[3; 40]), echo);
        let heard = harness::meter::all(heard).map_err(drop)?;
        assert!(!heard.iter().all(|m| trapped(m, 0)), "planted");
        if heard.iter().all(|m| *m == [3; 40]) { Ok(()) } else { Err(()) }
    };
    campaign(|| Meter::new(3), run).assert_clean();
}

/// Once the party refuses, its next step shows the fault.
#[test]
fn a_panic_after_a_refusal() {
    let run = |meter: &mut Meter, _| {
        let mut stained = [false; 3];
        let step = |_, stain: &mut bool, m: &[u8]| {
            *stain = trapped(m, 0);
            if m == [3; 40] { Ok(Vec::new()) } else { Err(()) }
        };
        let first = meter.round(&[0, 1, 2], &mut stained, To::All(&[3; 40]), step);
        meter.local(&[0, 1, 2], &mut stained, |_, stain| assert!(!*stain, "planted"));
        harness::meter::all(first)
    };
    campaign(|| Meter::new(3), run).assert_clean();
}
