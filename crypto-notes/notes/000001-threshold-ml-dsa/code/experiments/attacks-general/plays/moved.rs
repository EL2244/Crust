//! In place of a campaign: a boundary moves between the replies of two neighbours in a round. One byte passes from
//! either reply to the other, at their ends or where the next messages show parts of both side by side, or the second
//! reply passes whole to the first. A move is unseen if all later messages are those of the honest run and the run
//! does not end in an error, while the cut alone, and the same move with a changed bit, each change a message or the
//! end. This points to replies that the crate or the host of its tests joins with no test of their lengths.
//! HOSTILE_MOVES bounds the moves of a campaign.
use super::*;
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

const WINDOW: usize = 12;

/// The ends (e, h) at which a later message holds a[..e] directly before b[h..], on bytes that vary.
fn seams(a: &[u8], b: &[u8], later: &[&[u8]]) -> BTreeSet<(usize, usize)> {
    let varied = |w: &[u8]| w.iter().collect::<BTreeSet<_>>().len() > 8;
    let places = |x: &'_ [u8]| -> HashMap<[u8; WINDOW], usize> {
        x.windows(WINDOW)
            .enumerate()
            .filter(|w| varied(w.1))
            .map(|(i, w)| (w.try_into().unwrap(), i))
            .collect()
    };
    let mut found = BTreeSet::from([(a.len(), 0)]);
    if a.len().max(b.len()) < 1 << 21 {
        let (ends, starts) = (places(a), places(b));
        for pair in later.iter().flat_map(|m| m.windows(2 * WINDOW)) {
            if let Some(e) = ends.get(&pair[..WINDOW])
                && let Some(h) = starts.get(&pair[WINDOW..])
                && !ends.contains_key(&pair[WINDOW..])
                && !starts.contains_key(&pair[..WINDOW])
                && !ends.contains_key(&pair[1..WINDOW + 1])
                && found.len() < 4
            {
                found.insert((e + WINDOW, *h));
            }
        }
    }
    found
}

/// How a run ends whose messages are else those of the honest run. Some tests panic if a changed run succeeds, and
/// others if it fails, so a panic counts only where messages follow the round of the move.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Success,
    Panic,
}

pub fn moved<T, E>(
    log: Log,
    meter: &(impl Fn() -> Meter + Sync),
    run: &(impl Fn(&mut Meter, Seeds) -> Result<T, E> + Sync),
) -> Report {
    let log = Arc::new(log);
    let same = |changed: Vec<(usize, Vec<u8>)>| {
        let (log, all, count) = (log.clone(), log.len(), Rc::new(Cell::new(0)));
        let (mut meter, seen) = (meter().on_this_thread(), count.clone());
        CASE.set(Some(0));
        ALTERED.set(changed.first().map(|c| log[c.0].0));
        let followed = changed.first().is_some_and(|c| log[c.0..].iter().any(|m| !m.0.from_party));
        meter.tamper(move |hop, message| {
            let k = seen.replace(usize::MAX);
            assert!(log.get(k).is_some_and(|entry| entry.0 == hop && entry.1 == message));
            seen.set(k + 1);
            Some(changed.iter().find(|c| c.0 == k).map_or(message, |c| c.1.clone()))
        });
        let end = catch_unwind(AssertUnwindSafe(|| run(&mut meter, Seeds::Fixed("hostile/first")).is_ok()));
        CASE.set(None);
        ALTERED.set(None);
        match end {
            Ok(true) if count.get() == all => Some(End::Success),
            Err(_) if count.get() == all && followed => Some(End::Panic),
            _ => None,
        }
    };
    // A move takes the bytes of a range from one message, and puts them at a place of another.
    let (mut moves, mut shapes, mut k) = (Vec::new(), BTreeSet::new(), 0);
    while k < log.len() {
        let hop = log[k].0;
        let end =
            (k..log.len()).find(|&j| (Hop { party: hop.party, ..log[j].0 }) != hop).unwrap_or(log.len());
        let sizes = Vec::from_iter((k..end).map(|j| (log[j].0.party, log[j].1.len())));
        if hop.from_party && end - k > 1 && shapes.insert((hop.phase as u8, hop.step, sizes)) {
            let later = Vec::from_iter(log[end..].iter().take_while(|m| !m.0.from_party).map(|m| &m.1[..]));
            for (rank, j) in BTreeSet::from([k, end - 2]).into_iter().enumerate() {
                let (a, b) = (log[j].1.len(), log[j + 1].1.len());
                for (e, h) in seams(&log[j].1, &log[j + 1].1, &later) {
                    moves.extend((h < b).then_some((rank, j + 1, h..h + 1, j, e)));
                    moves.extend((e > 0).then(|| (rank + 2, j, e - 1..e, j + 1, h)));
                }
                moves.extend((b > 1).then_some((rank + 2, j + 1, 0..b, j, a)));
            }
        }
        k = end;
    }
    moves.sort_by_key(|m| (m.0, m.1.reverse_bits()));
    let most = moves.len().min(number("HOSTILE_MOVES").unwrap_or(usize::MAX));
    let (next, tried) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let (found, borne) = (Mutex::new(BTreeSet::new()), Mutex::new(Vec::new()));
    let work = |thread| {
        assert!(thread > 0 || same(Vec::new()) == Some(End::Success), "the honest run does not repeat");
        while let Some((_, from, range, to, at)) = moves[..most].get(next.fetch_add(1, Relaxed)).cloned() {
            let (mut short, mut long) = (log[from].1.clone(), log[to].1.clone());
            let kind = if range.len() > 1 { "whole" } else { "byte" };
            long.splice(at..at, short.drain(range));
            if let Some(end) = same(vec![(to, long.clone()), (from, short.clone())]) {
                let (hop, panic) = (log[from].0, if end == End::Panic { " with a panic" } else { "" });
                let place = format!("{:?} {} {kind}{panic}", hop.phase, hop.step);
                long[at] ^= 1;
                let differs = |changed| same(changed) != Some(end);
                if differs(vec![(from, short.clone())]) && differs(vec![(to, long), (from, short)]) {
                    found.lock().unwrap().insert(place.clone());
                }
                borne.lock().unwrap().push(place);
            }
            tried.fetch_add(1, Relaxed);
        }
    };
    let (work, threads) = (&work, if meter().has_threaded_parties() { 1 } else { 4 });
    std::thread::scope(|scope| {
        let all = Vec::from_iter((0..threads).map(|i| on_thread(scope, move || work(i)).unwrap()));
        all.into_iter().for_each(|thread| thread.join().unwrap());
    });
    let (borne, tried) = (borne.into_inner().unwrap(), tried.into_inner());
    let steps = Vec::from_iter(found.into_inner().unwrap()).join(", ");
    let name = std::thread::current().name().unwrap_or("").to_string();
    println!(
        "play: {name}: {tried} of {} moves on {} shapes of rounds; unseen at steps: [{steps}]",
        moves.len(),
        shapes.len()
    );
    Report {
        messages: log.len(),
        cases: (moves.len(), tried),
        refused: tried - borne.len(),
        borne,
        ..Report::default()
    }
}
