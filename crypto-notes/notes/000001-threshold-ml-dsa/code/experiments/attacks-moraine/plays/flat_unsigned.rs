//! A forger of flat objects that holds public keys alone. Each slot holds z = 0, w = 0 and c = 0, which meet the ring
//! equation under any key. Only the rows that tie c to SampleInBall refuse such a slot, so the forger proves the
//! circuit without the rows that its slots break.
include!("../../flat-prove/tests/kit/name.rs");
#[path = "../../flat-prove/tests/kit/mod.rs"]
mod kit;

use engine::boolean::circuit::{Circuit, Term, Witness, WordExpr};
use engine::boolean::rounds::Prepared;
use engine::boolean::slot::{self, plane_block};
use flat_prove::{Pool, SlotOracle};
use flat_verify::mldsa::Shake256;
use harness::seed::Seeds;
use kit::*;
use std::sync::Mutex;

const SIGNED: &[u8] = b"the block that was signed";
const OTHER: &[u8] = b"a block that nobody signed";

/// The value of an expression in slot j.
fn value(x: &WordExpr, w: &Witness, j: usize) -> u64 {
    x.terms.iter().fold(x.konst, |sum, t| {
        sum ^ match *t {
            Term::Rot { word, mask, rot } => (w.get(word as usize, j) & mask).rotate_left(rot.into()),
            Term::Spread { word, bit, mask } => (w.get(word as usize, j) >> bit & 1) * mask,
        }
    })
}
/// The constraints (row, half) that some slot in use breaks.
fn broken(c: &Circuit, w: &Witness) -> Vec<(usize, usize)> {
    let halves = |g: usize| {
        let r = &c.gen_rows[g];
        [(g, 0, [&r.a1, &r.b1, &r.c1]), (g, 1, [&r.a2, &r.b2, &r.c2])]
    };
    let fails =
        |[a, b, c]: [&WordExpr; 3]| (0..w.active).any(|j| value(a, w, j) & value(b, w, j) != value(c, w, j));
    (0..c.gen_rows.len()).flat_map(halves).filter(|h| fails(h.2)).map(|h| (h.0, h.1)).collect()
}
/// The circuit with these constraints left empty.
fn without(mut c: Circuit, rows: &[(usize, usize)]) -> Circuit {
    for &(g, half) in rows {
        for e in 0..3 {
            *c.public_expr_mut((c.units.len() + g, 3 * half + e)) = WordExpr::default()
        }
    }
    c
}
/// Writes the zero slots, each with its word of 64 bytes (mu, or tr in the registered form), and fills the hashes.
fn zero_slots(o: &mut SlotOracle, c: &Circuit, layout: &slot::Layout, held: &[[u8; 64]]) {
    let n = o.words.n;
    for (j, bytes) in held.iter().enumerate() {
        let block = plane_block::block(&[[0; 256]; 5], &[[0; 256]; 6], &[[0; 256]; 6], &[0; 256], bytes);
        block.iter().enumerate().for_each(|(x, word)| o.block_mut()[x << n | j] = *word)
    }
    let long = slot::fill_first_units(c, layout, &mut o.words);
    assert!(slot::fill_last_units(layout, &mut o.words, &long).is_empty());
    slot::fill_masks(layout, &mut o.words)
}
/// Bytes in the form of a signature, with z = 0 and no hint. They only start the prover, which overwrites the slot.
fn blank() -> flat_prove::Signature {
    let mut s = [0; 3309];
    for pair in s[48..3248].chunks_mut(5) {
        pair.copy_from_slice(&(1u64 << 19 | 1 << 39).to_le_bytes()[..5])
    }
    s
}
/// What the forger does with its zero slots.
#[derive(Clone, Copy, PartialEq)]
enum Move {
    /// It proves the build's circuit.
    Plain,
    /// It leaves out the constraints that its slots break.
    Solved,
    /// The same, after one bit of z is changed, so that one ring equation fails.
    FalseRing,
    /// The same as Solved, with one more constraint left out.
    OneMore,
}
impl Move {
    fn slots(
        self,
        o: &mut SlotOracle,
        c: &Circuit,
        layout: &slot::Layout,
        held: &[[u8; 64]],
    ) -> Vec<(usize, usize)> {
        zero_slots(o, c, layout, held);
        if self == Move::FalseRing {
            o.block_mut()[0] ^= 1
        }
        broken(c, &o.words)
    }
    fn circuit(self, c: Circuit, broken: &[(usize, usize)]) -> Circuit {
        match self {
            Move::Plain => c,
            Move::OneMore => without(c, &[broken, &[(40, 0)]].concat()),
            _ => without(c, broken),
        }
    }
}
/// The forger. It takes the keys, what anyone derives from them and the message, and names all indices. A first run
/// finds the constraints that its slots break. It gives the object and the count of these constraints.
fn forged(setup: &Setup, keys: &[Key], message: &[u8], how: Move) -> (Vec<u8>, usize) {
    let (indices, blanks) = (&Vec::from_iter(0..keys.len()), vec![blank(); keys.len()]);
    let signatures = &blanks.iter().collect::<Vec<_>>();
    let tr: Vec<[u8; 64]> = keys.iter().map(|k| Shake256::new(&[k]).bytes()).collect();
    let found = Mutex::new(vec![]);
    match setup {
        #[cfg(not(feature = "gf192"))]
        Setup::Held(kind, held, prover) => {
            use flat_prove::held::Stage;
            let (circuit, layout) = flat_prove::boolean::slot_circuit();
            let mu: Vec<[u8; 64]> = tr.iter().map(|tr| Shake256::new(&[tr, message]).bytes()).collect();
            let messages = flat_verify::Messages::One(message);
            let votes = flat_prove::Votes { keys, held, indices, messages, signatures };
            let pin = flat_verify::pins::pin(*kind, indices.len()).unwrap();
            let tamper = |at: Stage| {
                if let Stage::Built(o, _) = at {
                    *found.lock().unwrap() = how.slots(o, &circuit, &layout, &mu)
                }
            };
            prover.attempt(&pin, votes, votes, 0, &tamper).unwrap();
            let (rows, mut own) = (found.lock().unwrap().clone(), flat_prove::Prover::default());
            own.slot.prepared = Prepared::new(how.circuit(circuit.clone(), &rows));
            (own.attempt(&pin, votes, votes, 0, &tamper).unwrap(), rows.len())
        }
        #[cfg(not(feature = "gf128"))]
        Setup::Registered(key_table, prover) => {
            use flat_prove::registered::{Prover, Stage, Votes};
            let (bare, layout) = flat_prove::boolean::registered_circuit();
            let public = flat_verify::registered::statement::public_words(message).unwrap();
            let circuit = prover.slot.with_public(&public).prepared.circuit;
            let votes = Votes { keys, key_table, indices, message, signatures };
            let pin = flat_verify::pins::registered(keys.len(), indices.len()).unwrap();
            let tamper = |at: Stage| {
                if let Stage::Built(o) = at {
                    *found.lock().unwrap() = how.slots(o, &circuit, &layout, &tr)
                }
            };
            prover.attempt(&pin, votes, votes, 0, &tamper).unwrap();
            let (rows, mut own) = (found.lock().unwrap().clone(), Prover::default());
            own.slot.prepared = Prepared::with_public(how.circuit(bare, &rows), layout.public_lanes());
            (own.attempt(&pin, votes, votes, 0, &tamper).unwrap(), rows.len())
        }
    }
}
/// The verdict on an object under a message, held against the record of all that was signed.
fn judged(setup: &Setup, signed: &Signed, message: &[u8], object: &[u8]) -> String {
    match setup.check(message, object, &Pool) {
        Ok(all) => {
            let fresh =
                all.iter().filter(|i| message != signed.message || !signed.indices.contains(i)).count();
            format!("accepted for {} keys, of which {fresh} never signed this block", all.len())
        }
        Err(why) => format!("refused, {why:?}"),
    }
}
/// Writes T as the build's writer makes it from the build's circuit. A verifier that is built on a changed circuit
/// reads this file at its first check, so this call comes first. It tells whether T and Kc equal the shipped files.
fn write_table() -> [bool; 2] {
    let folder = concat!(env!("CARGO_MANIFEST_DIR"), "/../flat-verify/tables");
    let [terms, constants] = flat_prove::tables::slot_tables();
    std::fs::write(format!("{folder}/made-terms.dat"), &terms).unwrap();
    let shipped = |name: &str| std::fs::read(format!("{folder}/slot-{name}.dat")).unwrap();
    [shipped("terms") == terms, shipped("constants") == constants]
}

#[test]
fn unsigned() {
    println!("play: T and Kc of the build's circuit equal the shipped files: {:?}", write_table());
    let large = if cfg!(feature = "gf128") { vec![(FORMS[0], 1024, 1024)] } else { vec![] };
    let small = FORMS.into_iter().filter(|f| f.1 != "half").map(|f| (f, 43, 64));
    let other = message(OTHER);
    for ((form, name, _), s, n) in small.chain(large) {
        let v = Signed::new(Seeds::Fixed("unsigned"), s, n, SIGNED);
        let setup = Setup::new(form, &v.keys);
        let honest = judged(&setup, &v, &v.message, &setup.aggregate(&v).unwrap());
        println!("play: {name}, {n} keys, honest object on the signed block: {honest}");
        for (how, words) in [
            (Move::Plain, "the build's circuit"),
            (Move::Solved, "these left out"),
            (Move::FalseRing, "these left out, one bit of z changed"),
            (Move::OneMore, "these and one more left out"),
        ] {
            let (object, rows) = forged(&setup, &v.keys, &other, how);
            let verdict = judged(&setup, &v, &other, &object);
            println!("play:   zero slots on another block break {rows} constraints; {words}: {verdict}")
        }
    }
}
