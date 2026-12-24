//! Four of the plays on unregistered keys: 240 keys at 256 slots, and 24 keys at 64 and at 1,024 slots.
use super::eng::api::any_keys::{Aggregator, table_root};
use super::eng::forms::any_keys::{
    AnyKeysProver, FIRST_FOLDS, Form, Inner, ParamSet, Witness, circuit, record,
};
use super::eng::forms::common::salt_of;
use super::eng::forms::inner_any_keys::{Leaving, verify, verify_native};
use super::eng::forms::pinned::shapes;
use super::eng::lattice::inner::digest::{SPARE, WORDS};
use super::eng::lattice::inner::key_table::KeyTable;
use super::eng::lattice::inner::system::{Entry, InnerSystem, TOLD_ROWS, TOLD_SLOTS, prove_any_keys};
use super::eng::outer::context::Ctx;
use super::eng::outer::field::E;
use super::eng::outer::fold::Begun;
use super::eng::outer::params::Params;
use super::eng::outer::system::{Claim, SystemProve};
use super::eng::outer::terms::extracted;
use super::plays::{MARKED, SIGNED, Told, WANTED, changes, closing, failed, freed, opened_late, other_words};
use super::plays::{places_in, plant, pooled, telling};
use super::spy::Spy;
use super::world::{CTX, Pk, Sig, keys, placed, repinned, sign};
use crate::trapdoor;
use aggregate_verify::any_keys::{Key, Message};
use aggregate_verify::prover::any as read;
use aggregate_verify::prover::given_any;
use attacks_moraine::{Pool, sum_to};
use rayon::prelude::*;

fn message(text: &str) -> Message {
    Message::new(CTX, text.as_bytes()).unwrap()
}
fn print(play: &str, outcome: &str) {
    println!("play: any keys: {play}: {outcome}")
}
fn mu(pk: &Pk, m: &Message) -> [u8; 64] {
    mldsa::hash::mu_internal(&mldsa::hash::tr(pk), m.as_bytes())
}
fn value(rows: &[read::Row], slot: &[E], at: &[E]) -> E {
    let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    E(read::key_table_value(rows, &limbs(slot), &limbs(at)).unwrap())
}
/// Honest keys, each of which has signed one message and no other, and a system built from the circuits of this run.
struct World {
    base: InnerSystem,
    table: KeyTable,
    checker: Aggregator,
    pks: Vec<Pk>,
    listed: Vec<Key>,
    salt: [u64; 7],
    sigs: Vec<Sig>,
}
impl World {
    fn new(ln: usize, n: usize) -> Self {
        let (base, f) = (InnerSystem::any(ln), Form { ln, k: 1, param_set: ParamSet::Fast });
        let table = KeyTable::table(&base.p, &read::sigma()).unwrap();
        let pin = *read::pins().iter().find(|p| p.class == f.byte()).unwrap();
        let (st, mut sets) = shapes(pin.pin.prefix()).unwrap();
        let r = sets.remove(0);
        let q = AnyKeysProver::build(f, st, r.clone(), &extracted).unwrap_or_else(|_| {
            let lay = placed(InnerSystem::any(ln), st, &r, FIRST_FOLDS, |base| record(1, base));
            AnyKeysProver::build(f, st, Params { lay, ..r }, &extracted).unwrap()
        });
        let top = table_root(&base, &table.com_words());
        let pinned = (q.sys.key == pin.pin.key, read::roots().contains(&(ln as u8, top)));
        print("the system has its pinned key, and the table its pinned top", &format!("{pinned:?}"));
        let (pin, files) = repinned(&q.sys, f.label(), pin);
        let checker = Aggregator::given(q, top, given_any(pin, files, top));
        let signed = |k: &(Pk, _)| (k.0, sign(&k.1, &k.0, message(SIGNED).as_bytes()));
        let (pks, sigs): (Vec<_>, _) = keys(1, n).iter().map(signed).unzip();
        let listed = pks.iter().map(|pk| Key::new(pk).unwrap()).collect();
        Self { base, table, checker, pks, listed, salt: [0; 7], sigs }.on(SIGNED)
    }
    /// The keys in the order of their records on this text, with the salt that this order gives.
    fn on(mut self, text: &str) -> Self {
        let (rows, mut by) = (self.rows(&self.all(text)), (0..self.pks.len()).collect::<Vec<_>>());
        by.sort_by(|&a, &b| read::order(&rows[a], &rows[b]));
        (self.pks, self.sigs) = by.iter().map(|&i| (self.pks[i], self.sigs[i])).unzip();
        self.listed = by.iter().map(|&i| self.listed[i].clone()).collect();
        self.salt = salt_of(&read::inner_salt(self.listed.iter()));
        self
    }
    fn rows(&self, messages: &[Message]) -> Vec<read::Row> {
        read::rows(&self.listed.iter().zip(messages).collect::<Vec<_>>())
    }
    fn all(&self, text: &str) -> Vec<Message> {
        vec![message(text); self.pks.len()]
    }
    /// A proof whose slots hold these keys on this text, and whose transcript holds the list's keys on the named
    /// messages and, if given, these digest words.
    fn prove(
        &self,
        named: &[Message],
        words: Option<Vec<u64>>,
        text: &str,
        pks: &[Pk],
        sigs: &[Sig],
    ) -> Vec<u64> {
        let mus: Vec<_> = pks.iter().map(|pk| mu(pk, &message(text))).collect();
        let entries: Vec<_> =
            (0..sigs.len()).map(|j| Entry { pk: &pks[j], mu: &mus[j], sig: &sigs[j] }).collect();
        let md = read::message_digest(&self.salt, &self.rows(named)).unwrap();
        *TOLD_ROWS.write().unwrap() = (words, Some(self.rows(named)));
        prove_any_keys(&self.base, &self.salt, &self.table, &entries, &md, [0; 4]).unwrap()
    }
    fn again(&self, named: &[Message], words: Option<Vec<u64>>) -> Vec<u64> {
        self.prove(named, words, SIGNED, &self.pks, &self.sigs)
    }
    fn honest(&self) -> Vec<u64> {
        self.again(&self.all(SIGNED), None)
    }
    /// A run of the verifier on this text, with the point of the record table.
    fn spied(&self, text: &str, proof: &[u64]) -> (Spy, Leaving<E>, [Vec<E>; 2]) {
        let (mut c, rows) = (Spy::default(), self.rows(&self.all(text)));
        c.set_salt(self.salt.map(E::from_k));
        let md = read::message_digest(&self.salt, &rows).unwrap().map(E::from_k);
        let com: Vec<_> = self.table.com_words().into_iter().map(E::from_k).collect();
        let count = E::from_k((SPARE + rows.len()) as u64);
        let (left, claim) =
            verify(&self.base, &mut c, &md, &com, &count, proof, |slot, at| value(&rows, slot, at));
        (c, left, [claim.slot, claim.at])
    }
    /// Hands the proof to CheckInner, and an aggregate over it to VerifyAny.
    fn judge(&self, play: &str, messages: &[Message], proof: &[u64]) {
        let (rows, com, (q, loaded)) = (self.rows(messages), self.table.com_words(), self.checker.parts());
        let entries: Vec<_> = self.listed.iter().zip(messages).collect();
        let bytes = |head: &[u8], w: &[u64]| {
            [head.to_vec(), w.iter().flat_map(|x| x.to_le_bytes()).collect()].concat()
        };
        let unsigned = messages.iter().filter(|m| **m != message(SIGNED)).count();
        let said = |got: Result<(), String>| {
            got.map_or_else(
                |e| format!("refuses ({e})"),
                |_| format!("takes {} entries, {unsigned} unsigned", rows.len()),
            )
        };
        let (digest, mut at) = (read::message_digest(&self.salt, &rows).unwrap(), E::ZERO);
        let table = |x: &[E], y: &[E]| {
            at = value(&rows, x, y);
            at
        };
        let test = verify_native(&self.base, &self.salt, &digest, &com, rows.len(), proof, table);
        let inner = self.checker.check_inner(&entries, &bytes(&[q.form.ln as u8], &[&com, proof].concat()));
        let (id, fold) = read::named(&[read::inner_salt(self.listed.iter())]);
        let count = (SPARE + rows.len()) as u64;
        let one = Inner { com, count, salt: self.salt, digest, value: at, proof: proof.to_vec() };
        let w = Witness { salt: salt_of(&fold), proofs: vec![one] };
        let pf = (0..8).find_map(|retry| q.prove(ParamSet::Fast, &w, &id, retry).ok()).unwrap();
        let all =
            (0..rows.len().div_ceil(8)).map(|i| (0xff_u16 >> (8 * (i + 1)).saturating_sub(rows.len())) as u8);
        let head: Vec<_> = [q.form.byte()].into_iter().chain(all).collect();
        let whole = bytes(&head, &[q.acc_of(&pf), pf.words].concat());
        let false_rows = || {
            let mut c = Spy::default();
            let fold = |x: &[Claim<E>], mut b: Begun| {
                q.sys.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
                b.tr.out
            };
            circuit(&mut c, 1, &q.base, &q.sys.key, &w, fold);
            failed(&c)
        };
        let whole = aggregate_verify::any_keys::verify(loaded, &entries, &whole);
        let inner = said(inner.map(drop).map_err(|_| test.unwrap_err().into()));
        let whole = said(whole.map_err(|e| format!("{e:?}; false rows: {}", false_rows())));
        print(play, &format!("CheckInner {inner}; VerifyAny {whole}"))
    }
    fn decode(&self, play: &str, proof: &[u64]) {
        self.judge(play, &self.all(SIGNED), proof);
        let slots: Vec<_> = (0..self.pks.len()).map(|j| (SPARE + j) as u64).collect();
        let pairs = aggregate_verify::prover::table_pairs(&read::sigma(), &slots, &Pool).unwrap();
        let digits = trapdoor::of_ring(&pairs, &proof[..WORDS]);
        print(play, trapdoor::verdict(&self.pks[MARKED], CTX, message(SIGNED).as_bytes(), &digits))
    }
}

/// A record holds mu, the hash of its message. Records rise by mu, and the salt names the keys in this order. So the
/// adversary gives each of 239 records a choice of two messages whose mu keeps the record in its place. It tries
/// messages for the first record until the choices can close the gap. The choices cost about 2^18 hashes more.
#[test]
fn messages_after_the_point() {
    pooled(|| {
        let w = World::new(8, 240);
        let proof = w.honest();
        w.judge("an honest proof", &w.all(SIGNED), &proof);
        let ([slot, at], rows) = (w.spied(SIGNED, &proof).2, w.rows(&w.all(SIGNED)));
        let weight = |x: usize| {
            let mut other = rows.clone();
            other[x / 8][rows[0].len() - 8 + x % 8] ^= 1;
            value(&other, &slot, &at) + value(&rows, &slot, &at)
        };
        let weights: Vec<E> = (0..8 * 240).into_par_iter().map(weight).collect();
        let option = |a: u64| message(&format!("{WANTED}, {a}"));
        let part = |j: usize, m: &Message| -> E {
            let mu = mu(&w.pks[j], m);
            (0..8).map(|i| weights[8 * j + i].mul_k(u64::from_le_bytes(mu.as_chunks().0[i]))).sum()
        };
        // The first record takes the lower half of the values of mu's first word, and the others share the upper half.
        let place = |j: usize, a: u64| {
            let first = u64::from_le_bytes(mu(&w.pks[j], &option(a)).as_chunks().0[0]);
            first.checked_sub(1 << 63).map_or(0, |x| 1 + x / ((1 << 63) / 239 + 1)) == j as u64
        };
        let two = |j| (0..).filter(|&a| place(j, a)).take(2).map(option).collect::<Vec<_>>();
        let two: Vec<_> = (1..240).into_par_iter().map(two).collect();
        let parts = |i: usize| (1..240).map(|j| part(j, &two[j - 1][i])).collect::<Vec<_>>();
        let moves: Vec<_> = parts(0).into_iter().zip(parts(1)).map(|(a, b)| (a + b).0.to_vec()).collect();
        let gap: E = (0..240).map(|j| part(j, &message(SIGNED))).chain(parts(0)).sum();
        // Words whose parity with each move is even tell whether a target lies in the span of the moves.
        let columns = |skip: usize| {
            (skip..256).map(|b| {
                moves
                    .chunks(64)
                    .map(move |m| m.iter().rev().fold(0, |x, v| x << 1 | v[b / 64] >> (b % 64) & 1))
                    .collect()
            })
        };
        let tests: Vec<_> =
            (0..17).filter_map(|skip| sum_to(&[0; 4], columns(skip)).map(|set| (skip, set))).collect();
        let even = |t: &E| {
            tests.iter().all(|(skip, set)| {
                set.iter().fold(0, |x, b| x ^ t.0[(b + skip) / 64] >> ((b + skip) % 64)) & 1 == 0
            })
        };
        let hit = |a: &u64| {
            Some(gap + part(0, &option(*a)))
                .filter(|t| even(t) && place(0, *a))
                .and_then(|t| Some((*a, sum_to(&t.0, moves.clone())?)))
        };
        let (a, set) = (0..1usize << 24)
            .into_par_iter()
            .by_exponential_blocks()
            .find_map_first(|a| hit(&(a as u64)))
            .unwrap();
        let chosen = |set: &[usize]| {
            let rest = (0..239).map(|j| two[j][usize::from(set.contains(&j))].clone());
            [option(a)].into_iter().chain(rest).collect::<Vec<_>>()
        };
        let play = format!(
            "the slots proved again, on messages chosen after the point in 2^{:.1} tries",
            ((a + 1) as f64).log2()
        );
        w.judge(&play, &chosen(&set), &w.again(&chosen(&set), None));
        w.judge("control, one choice not as solved", &chosen(&set[1..]), &w.again(&chosen(&set[1..]), None))
    })
}

#[test]
fn digest_words_after_the_point() {
    plant();
    pooled(|| {
        let w = World::new(6, 24);
        let proof = w.honest();
        w.decode("an honest proof", &proof);
        let [solved, control] = other_words(&w.spied(SIGNED, &proof).0, 6, &proof);
        let showing = |words| w.again(&w.all(SIGNED), Some(words));
        w.decode("the slots proved again, on digest words solved at the link's point", &showing(solved));
        w.decode("control, one bit not as solved", &showing(control))
    })
}

#[test]
fn one_prime() {
    plant();
    pooled(|| {
        let (w, thief) = (World::new(6, 24), keys(2, 1).remove(0));
        let telling = |w: &World, told, text, sigs: &[Sig]| {
            *TOLD_SLOTS.write().unwrap() = told;
            let proof = w.prove(&w.all(text), None, text, &w.pks, sigs);
            *TOLD_SLOTS.write().unwrap() = (0, None);
            proof
        };
        w.decode("an honest proof", &w.honest());
        changes().iter().for_each(|(by, play)| w.decode(play, &telling(&w, (*by, None), SIGNED, &w.sigs)));
        let w = w.on(WANTED);
        let own: Vec<_> = w.pks.iter().map(|pk| sign(&thief.1, pk, message(WANTED).as_bytes())).collect();
        let proof = telling(&w, (0, Some(thief.0)), WANTED, &own);
        w.judge("slots under the adversary's key", &w.all(WANTED), &proof)
    })
}

/// The forger of proofs/aggregate-precomputation.md, Proposition 8.1, at 1,024 slots. It proves a list of its own
/// keys on the transcript of the listed keys, and closes three tests in turn.
#[test]
fn work_before_the_salt() {
    pooled(|| {
        let (w, own, lengths) = (World::new(10, 24), keys(2, 24), [14, 119, 128]);
        let honest = w.honest();
        w.judge("an honest proof", &w.all(SIGNED), &honest);
        let w = &w.on(WANTED);
        let at = places_in(&w.spied(WANTED, &(0..honest.len() as u64).collect::<Vec<_>>()).0);
        print("stored pairs, and openings in trees with rows of their lengths", &freed(&at, &lengths));
        let (pks, sigs): (Vec<_>, Vec<_>) =
            own.iter().map(|k| (k.0, sign(&k.1, &k.0, message(WANTED).as_bytes()))).unzip();
        let gap = |test| move |p: &[u64]| w.spied(WANTED, p).0.gap(test);
        let forge = |mut told: Told| {
            let run = |told: &Told| telling(told, || w.prove(&w.all(WANTED), None, WANTED, &pks, &sigs));
            closing(&run(&told), gap("carried claims"), at.carried, &mut told);
            // The prover runs the closing rounds on the value that it sends, and each round scales the gap by its draw.
            let first = run(&told);
            let before = |p: &[u64]| {
                let mut told = told.clone();
                told.extend(at.value.map(|x| (x, p[x])));
                let (c, left, _) = w.spied(WANTED, &run(&told));
                left.tables[0].row.iter().fold(c.gap("closing rounds"), |gap, x| gap * x.inv())
            };
            let mut value = Told::new();
            closing(&first, before, at.value, &mut value);
            told.extend(value);
            closing(&run(&told), gap("ring switch"), at.sums[0], &mut told);
            run(&told)
        };
        let [proof, control] = opened_late(&at, &lengths, forge, gap("final evaluation"));
        w.judge("stored pairs, on keys that came after them", &w.all(WANTED), &proof);
        w.judge("control, one row not as picked", &w.all(WANTED), &control)
    })
}
