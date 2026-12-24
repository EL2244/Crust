//! The campaign sees each kind of fault that is planted in a toy protocol, and none in its sound form.
use harness::hostile::{Report, Watch, altered, campaign, campaign_for};
use harness::meter::all;
use harness::{Meter, To};
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant};

#[global_allocator]
static WATCH: Watch = Watch;

#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Plant {
    Nothing,
    IndexInParty,
    LengthInCoordinator,
    Allocation,
    Blocks,
}

/// The coordinator sends an index and a count, and each party answers with that many copies of a table entry.
fn toy(plant: Plant) -> Report {
    let party = move |_, table: &mut [u8; 4], message: &[u8]| {
        let [index, count @ ..] = <[u8; 5]>::try_from(message).map_err(|_| "length")?;
        let count = u32::from_le_bytes(count) as usize;
        if (index >= 4 && plant != Plant::IndexInParty) || (count > 8 && plant < Plant::Allocation) {
            return Err("range");
        }
        if plant == Plant::Blocks {
            black_box(Vec::from_iter((0..count.min(1 << 14)).map(|_| Box::new([1u8; 4096]))));
            return Ok(vec![table[index as usize]; count.min(8)]);
        }
        let mut reply = Vec::with_capacity(count.min(1 << 30));
        reply.resize(count.min(8), table[index as usize]);
        Ok(reply)
    };
    campaign(
        || Meter::new(2),
        |meter, seeds| {
            let mut parties = [seeds.get("table", 0, 0), seeds.get("table", 1, 0)];
            let replies = meter.round(&[0, 1], &mut parties, To::All(&[1, 3, 0, 0, 0]), party);
            let replies = all(replies).map_err(|e| format!("{e:?}"))?;
            let short = replies.iter().any(|reply| reply.len() != 3);
            if short && plant != Plant::LengthInCoordinator {
                return Err("length".to_string());
            }
            Ok(replies[0][2] ^ replies[1][2])
        },
    )
}

#[test]
fn the_sound_protocol_is_clean() {
    let report = toy(Plant::Nothing);
    report.assert_clean();
    assert_eq!((report.messages, report.untouched, report.cases.0), (4, 0, report.cases.1));
    assert!(report.refused > 20 && report.borne.len() > 5);
}

#[test]
fn a_panic_in_a_party_is_seen() {
    let faults = toy(Plant::IndexInParty).faults;
    assert!(
        !faults.is_empty()
            && faults.iter().all(|f| f.contains("from_party: false") && f.contains("index out"))
    );
}

#[test]
fn a_panic_in_the_coordinator_is_seen() {
    assert!(toy(Plant::LengthInCoordinator).faults.iter().any(|f| f.contains("from_party: true")));
}

#[test]
fn a_large_allocation_is_seen() {
    let faults = toy(Plant::Allocation).faults;
    assert!(!faults.is_empty() && faults.iter().all(|f| f.contains("asked for")));
}

#[test]
fn many_small_allocations_are_seen() {
    let faults = toy(Plant::Blocks).faults;
    assert!(!faults.is_empty() && faults.iter().all(|f| f.contains("held")));
    // Each block counts whole, and so does its place in the list.
    let held = |f: &String| f.split(' ').nth_back(1).unwrap().parse::<usize>().unwrap();
    assert!(faults.iter().map(held).max().unwrap() >= (4096 + size_of::<usize>()) << 14);
}

#[test]
fn the_bound_on_a_request_lies_one_mebibyte_above_a_small_run() {
    let faults = |size: usize| {
        let run = move |meter: &mut Meter, _| {
            meter.deliver(&[0], &mut [()], To::All(&[7]), |_, _, _| Ok::<_, ()>(()));
            black_box(Vec::<u8>::with_capacity(if altered().is_some() { size } else { 0 }));
            Ok::<_, ()>(())
        };
        campaign(|| Meter::new(1), run).faults
    };
    assert!(faults(1 << 20).is_empty());
    let above = faults(3 << 19);
    assert!(!above.is_empty() && above.iter().all(|f| f.contains("asked for")));
}

/// The messages that take the place of the last one, by their numbers.
fn swaps(steps: &[Vec<Vec<u8>>]) -> Vec<usize> {
    let run = |meter: &mut Meter, _| {
        for step in steps {
            let ids = Vec::from_iter(0..step.len());
            meter.deliver(&ids, &mut [(); 7], To::Each(step), |_, _, _| Ok::<_, ()>(()));
        }
        Ok::<_, ()>(())
    };
    let place = format!("step: {}, party: {},", steps.len() - 1, steps[steps.len() - 1].len() - 1);
    let borne = campaign_for(0, || Meter::new(7), run).borne;
    let number = |line: &String| line.split_once("Swap(")?.1.trim_end_matches(')').parse().ok();
    let mut all = Vec::from_iter(borne.iter().filter(|line| line.contains(&place)).filter_map(number));
    all.sort();
    all
}

#[test]
fn swaps_take_near_parties_and_earlier_messages_of_equal_length() {
    if ["HOSTILE_SECONDS", "HOSTILE_CASE"].iter().any(|name| std::env::var_os(name).is_some()) {
        return;
    }
    assert_eq!(swaps(&[Vec::from_iter((0..7).map(|i| vec![i; 3]))]), [0, 1, 2, 4, 5]);
    let lengths = [4, 3, 4, 4, 3];
    assert_eq!(swaps(&Vec::from_iter((0..5).map(|i| vec![vec![i + 1; lengths[i as usize]]]))), [1, 2, 3]);
}

/// The test runs itself in a further process, which ends after 20 seconds.
#[test]
fn a_replay_that_does_not_end_is_named() {
    if std::env::var_os("HOSTILE_STALL").is_some() {
        let stalls = |meter: &mut Meter, _| {
            meter.deliver(&[0], &mut [()], To::All(&[7]), |_, _, _| Ok::<_, ()>(()));
            std::thread::sleep(Duration::from_secs(if altered().is_some() { 40 } else { 0 }));
            Ok::<_, ()>(())
        };
        return drop(campaign(|| Meter::new(1), stalls));
    }
    let mut child = std::process::Command::new(std::env::current_exe().unwrap());
    child.arg("a_replay_that").env("HOSTILE_STALL", "1").env("HOSTILE_CASE", "2").env_remove("HOSTILE_FROM");
    let end = child.output().unwrap();
    let text = String::from_utf8_lossy(&end.stderr);
    assert!(!end.status.success() && text.contains("case 2: ") && text.contains("still running"));
}

#[test]
fn a_campaign_ends_at_the_time_of_its_test() {
    if std::env::var_os("HOSTILE_SECONDS").is_some() {
        return;
    }
    let start = Instant::now();
    let slow = |meter: &mut Meter, _| {
        std::thread::sleep(Duration::from_millis(50));
        let echo = |_, _: &mut (), message: &[u8]| Ok::<_, ()>(message.to_vec());
        (0..40).try_for_each(|_| all(meter.round(&[0, 1], &mut [(); 2], To::All(&[7; 16]), echo)).map(drop))
    };
    let (all, run) = campaign_for(1, || Meter::new(2), slow).cases;
    assert!(run < all && start.elapsed() < Duration::from_secs(12));
}

/// The threads begin at other times, and so end at other times. On one thread this test shows nothing.
#[test]
fn a_timed_campaign_leaves_out_no_case_below_its_count() {
    if ["HOSTILE_SECONDS", "HOSTILE_FROM", "HOSTILE_CASE"].iter().any(|name| std::env::var_os(name).is_some())
    {
        return;
    }
    let honest = AtomicU64::new(0);
    let bears_all = |meter: &mut Meter, _| {
        // Three honest runs come first, and then one on each thread.
        let late =
            if altered().is_none() { honest.fetch_add(1, Relaxed).saturating_sub(3).min(4) } else { 0 };
        std::thread::sleep(Duration::from_millis(40 + 100 * late));
        let echo = |_, _: &mut (), message: &[u8]| Ok::<_, ()>(message.to_vec());
        (0..200).for_each(|_| drop(meter.round(&[0, 1], &mut [(); 2], To::All(&[7; 16]), echo)));
        Ok::<_, ()>(())
    };
    let report = campaign_for(1, || Meter::new(2), bears_all);
    let number = |line: &String| line[5..line.find(':').unwrap()].parse::<usize>().unwrap();
    let last = report.borne.iter().map(number).max().unwrap();
    assert!(report.cases.1 < report.cases.0);
    assert_eq!((report.borne.len(), last + 1), (report.cases.1, report.cases.1));
}

#[test]
#[should_panic(expected = "caused faults")]
fn a_report_with_a_fault_fails() {
    toy(Plant::IndexInParty).assert_clean();
}
