//! An entry, a coin or an opening that has not left is in no freed block and in no dead frame.
mod common;
#[path = "support/watch.rs"]
mod watch;

use harness::seed::Seeds;
use rime_earned::Row;
use watch::*;

const SEEDS: Seeds = Seeds::Run(5);

/// Each 16 bytes of a string, but for those with many equal bytes, such as the end of a signature.
fn parts(name: &'static str, b: &[u8]) -> Secrets {
    let varied = |x: &&[u8; 16]| (0..x.len()).filter(|&a| !x[..a].contains(&x[a])).count() > 10;
    b.as_chunks::<16>().0.iter().filter(varied).map(|x| (name, x.to_vec())).collect()
}
/// The first values of each polynomial of an opening, as words in memory.
fn values(opening: &[u8]) -> Secrets {
    let words =
        |l| mldsa::encode::unpack(opening, 736 * l, 23)[..8].iter().flat_map(|v| v.to_le_bytes()).collect();
    (0..opening.len() / 736).map(|l| ("values of the opening", words(l))).collect()
}
/// Asks that none is found, and that the search finds each in a block that is dropped.
fn none_in(left: &[u8], secrets: &Secrets, what: &str) {
    let search = Search::new(secrets);
    assert!(!secrets.is_empty() && !left.is_empty(), "{what}");
    assert_eq!(search.within(left).next(), None, "{what}");
    for x in secrets {
        let dropped = watched(|| drop(std::hint::black_box(x.1.clone()))).2;
        assert!(search.within(&dropped).any(|name| name == x.0), "{what}");
    }
}

#[test]
fn on_pieces_an_entry_is_wiped_unless_it_is_released() {
    use common::pieces::{holders, sample, start, step};
    use rime_earned::pieces::Next;
    on_a_deep_stack(|| {
        for (number, i) in [(203, 0), (204, 1)] {
            let row = Row::find(number).unwrap();
            let mut parties = holders(&row, SEEDS).unwrap();
            let go = |(i, p)| start(p, &SEEDS.get("run", i, 0)).unwrap();
            let mut sent: Vec<Vec<Vec<u8>>> = vec![parties.iter_mut().enumerate().map(go).collect()];
            for r in 1..8 {
                let reply = sent[r - 1].concat();
                sent.push(parties.iter_mut().map(|p| step(p, &reply, 1).unwrap()).collect());
            }
            let opening = &sent[6][i][..sent[6][i].len() - 4627];
            for r in 2..9 {
                // A twin runs to round r - 1, makes the entry of round r and is dropped.
                let mut p = holders(&row, SEEDS).unwrap().swap_remove(i);
                let mut before = searched(|| start(&mut p, &SEEDS.get("run", i, 0)).unwrap()).1;
                for a in 2..r {
                    let reply = sent[a - 2].concat();
                    before.extend(searched(|| assert!(step(&mut p, &reply, 1).unwrap() == sent[a - 1][i])).1);
                }
                let (run, reply) = (p.run.take().unwrap(), sent[r - 2].concat());
                let (next, mut last) = searched(|| run.reply(&reply).unwrap());
                match next {
                    Next::Check(x) => last.extend(searched(|| drop(sample(*x, 1).unwrap())).1),
                    x => last.extend(searched(|| drop(x)).1),
                }
                none_in(&last, &parts("entry", &sent[r - 1][i]), &format!("row {number}, round {r}"));
                if r < 8 {
                    before.extend(last);
                    let secrets = [parts("opening", opening), values(opening)].concat();
                    none_in(&before, &secrets, &format!("row {number}, up to round {r}"));
                }
            }
        }
    });
}

#[test]
fn on_groups_a_coin_and_an_opening_are_wiped_unless_they_leave() {
    use rime_earned::groups::run::{KeyGen, Next, Relay};
    on_a_deep_stack(|| {
        let (own, d) = common::runs::enrolled(&Row::find(206).unwrap(), SEEDS);
        let start = |i: usize| KeyGen::start(&own[i], &d, 1, &SEEDS.get("run", i, 0)).unwrap();
        let next = |k: Box<KeyGen>, reply: &[u8]| match k.reply(reply) {
            Ok(Next::Round(k, out)) => (k, out),
            _ => panic!("a round"),
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..own.len()).map(start).unzip();
        let (mut relay, mut heard, mut said) = (Relay::new(&d).unwrap(), Vec::new(), Vec::new());
        for _ in 1..4 {
            let replies = relay.round(&sent).unwrap();
            (runs, sent) = runs.into_iter().zip(&replies).map(|(k, m)| next(k, m)).unzip();
            heard.push(replies[4].clone());
            said.push(sent[4].clone());
        }
        let (coin, opening) =
            (parts("coin", &said[0][..64]), [parts("opening", &said[2]), values(&said[2])].concat());
        // Party 4 again: after round 1 or 3 its run meets a false reply or is dropped.
        for (end, refused) in [(0, true), (0, false), (2, true), (2, false)] {
            let ((mut k, _), mut left) = searched(|| start(4));
            for reply in &heard[..end] {
                let (x, more) = searched(|| next(k, reply).0);
                left.extend(more);
                k = x;
            }
            let mut reply = heard[end].clone();
            *reply.last_mut().unwrap() ^= 1;
            left.extend(searched(|| assert!(!refused || k.reply(&reply).is_err())).1);
            none_in(&left, if end == 0 { &coin } else { &opening }, &format!("{end} {refused}"));
        }
    });
}
