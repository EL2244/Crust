//! Lists of messages against their definition, on messages that differ in trailing zeros or in late bytes alone.
mod common;
use aggregate_vectors::{Text, cases, changed};
use aggregate_verify::*;
use common::*;

struct Draw(u64);
impl Draw {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// Up to six messages, most of them near one length, of zeros with few other bytes.
    fn pool(&mut self) -> Vec<Message> {
        let base = self.below(206);
        let one = |_| {
            let len = match self.below(4) {
                0 => base,
                1 => (base + self.below(9)).min(205),
                2 => base.saturating_sub(self.below(9)),
                _ => self.below(206),
            };
            let mut body = vec![0; len];
            match self.below(4) {
                0 => (),
                1 => body.iter_mut().take(3).for_each(|b| *b = 7),
                2 => body.iter_mut().rev().take(1).for_each(|b| *b = self.next() as u8),
                _ => body.iter_mut().for_each(|b| *b = self.next() as u8),
            }
            Message::new(&[], &body).unwrap()
        };
        (0..6).map(one).collect()
    }
    fn list(&mut self, most: usize) -> Vec<Message> {
        let (pool, mut at) = (self.pool(), 0);
        let next = |_| {
            if self.below(3) == 0 {
                at = self.below(pool.len())
            }
            pool[at].clone()
        };
        (0..most).map(next).collect()
    }
}

#[test]
fn a_pair_list_gives_back_each_message() {
    let mut d = Draw(0x1234_5678_9abc_def1);
    for _ in 0..400 {
        let list = d.list(40);
        let pairs = PairList::new((0..).zip(&list)).unwrap();
        assert_eq!(prover::messages_in(&pairs, 0..40), Some(list))
    }
}

/// At the slot of a message, the table of a list is that of this message alone.
#[test]
fn the_table_holds_each_message_at_its_slot() {
    let mut d = Draw(0x0fed_cba9_8765_4321);
    for round in 0..200 {
        let form = [Version::Ring, Version::Module][round % 2];
        let count = 1 + d.below(256 - prover::spare(form));
        let list = d.list(count);
        let row: Vec<[u64; 4]> = (0..20).map(|_| [d.next(), d.next(), 0, 0]).collect();
        for _ in 0..8 {
            let j = d.below(count);
            let slot: Vec<_> =
                (0..8).map(|b| [((prover::spare(form) + j) as u64 >> b) & 1, 0, 0, 0]).collect();
            let value = |l: &[Message]| prover::message_table_value(form, l, &slot, &row).unwrap();
            assert_eq!(value(&list), value(&vec![list[j].clone(); count]), "{round} {j}");
            if let Some(other) = list.iter().find(|m| **m != list[j]) {
                assert_ne!(value(&list), value(&vec![other.clone(); count]), "the control")
            }
        }
    }
}

macro_rules! a_zero_byte_more_is_refused {
    ($form:literal, $calls:ident) => {{
        let mut played = 0;
        for case in cases($form).get("cases").list() {
            let (t, name) = (Text::of_case(case), case.get("id").text());
            let len = t.formatted().len();
            if case.get("verdict").text() != "accept" || t.form != "pure" || len % 8 == 0 || len == 207 {
                continue;
            }
            let header = $calls::open(&changed($form, "header", case), &id($form, name)).unwrap();
            let (systems, bytes) = ($calls::load_for(&header), changed($form, "aggregate", case));
            let signed = message(&t);
            let Ok(signers) = $calls::verify(&systems, &header, &signed, &bytes, ANY) else { continue };
            let longer = Message::new(&t.ctx, &[&t.body[..], &[0]].concat()).unwrap();
            let last = signers.indices().count() - 1;
            let passes = |m: &Message| {
                let pairs =
                    signers.indices().enumerate().map(|(k, i)| (i, if k == last { m } else { &signed }));
                $calls::verify_each(&systems, &header, &[PairList::new(pairs).unwrap()], &bytes).is_ok()
            };
            if last > 0 && played < 2 {
                assert!(passes(&signed) && !passes(&longer), "{}", case.get("case").text());
                played += 1
            }
        }
        assert!(played > 0)
    }};
}

#[test]
fn an_aggregate_on_a_message_is_refused_for_the_message_with_a_zero_byte_more() {
    a_zero_byte_more_is_refused!("two-layer", two_layer);
    a_zero_byte_more_is_refused!("ring", ring)
}
