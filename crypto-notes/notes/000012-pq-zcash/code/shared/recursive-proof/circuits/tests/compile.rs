//! Small relations that use every kind of op, compiled, filled and checked against their matrices.
use circuits::{compile::*, fill::*, program::*};
use prover::cx::{Cx, Mode};
use prover::matrix::{Circuit, Table};
use prover::shape::Shape;

/// Writes a part in the format of the files p.ID.
#[derive(Default, Clone)]
struct Text {
    /// code with parameters, and arguments
    ops: Vec<(Vec<u64>, Vec<u64>)>,
    zeros: Vec<u64>,
    ports: Vec<u64>,
}
impl Text {
    fn op(&mut self, head: &[u64], args: &[u64]) -> u64 {
        self.ops.push((head.to_vec(), args.to_vec()));
        self.ops.len() as u64 - 1
    }
    fn out(&mut self, j: u64, r: u64) -> u64 {
        self.op(&[20, j], &[r])
    }
    fn parts(&self) -> Vec<Part> {
        let list = |l: &[u64]| [&[l.len() as u64], l].concat();
        let op = |(h, a): &(Vec<u64>, Vec<u64>)| [h.clone(), if h[0] == 20 { a.clone() } else { list(a) }].concat();
        let ports: Vec<u64> = self.ports.iter().enumerate().flat_map(|(i, &r)| [r, i as u64]).collect();
        let head = vec![1, 1, b'a' as u64, 0, 0, self.ops.len() as u64];
        parse(&[head, self.ops.iter().flat_map(op).collect(), list(&self.zeros), list(&[]), list(&ports), vec![0, 0]].concat())
    }
    fn showing(mut self, ports: Vec<u64>) -> Vec<Part> {
        self.ports = ports;
        self.parts()
    }
}
struct Values(Vec<u64>);
impl Inputs for Values {
    fn var(&self, _: &str, _: usize) -> Box<dyn Fn(u32) -> u64 + '_> {
        Box::new(|i| self.0[i as usize])
    }
    fn column(&self, _: u32) -> u64 {
        0
    }
}

/// Variables 0 to 7 are hashed, 8 and 9 are bits, 7 is also the sum of variables 0 and 1, 10 to 12 are an element of F,
/// and 13 to 15 are digits. Register 0 is variable 16, which nothing reads. The ports show the variables and a result.
fn relation() -> Text {
    let mut t = Text::default();
    t.op(&[0, 16], &[]);
    let v: Vec<u64> = (0..13).map(|i| t.op(&[[0, 1, 17][(i == 8) as usize + 2 * (i == 9) as usize], i], &[])).collect();
    let (zero, one) = (t.op(&[2, 0], &[]), t.op(&[2, 1], &[]));
    let call = t.op(&[10, 64, 27, 1], &[&[zero, one, zero, zero, zero], &v[..8]].concat());
    let h: Vec<u64> = (0..8).map(|j| t.out(j, call)).collect();
    let node = t.op(&[11, 10], &[&[zero], &h[4..], &[v[8]], &h[..4], &v[..4]].concat());
    let root = t.out(0, node);
    let alu = t.op(&[12], &[v[0], v[1], zero]);
    let sum = t.out(0, alu);
    let wrong = t.op(&[3], &[sum, v[7]]);
    let always = t.op(&[6], &[wrong, one]);
    let differ = t.op(&[3], &[v[2], root]);
    let gated = t.op(&[6], &[differ, v[8]]);
    let chosen = t.op(&[3], &[root, gated]);
    let is_zero = t.op(&[8], &[chosen]);
    let odd = t.op(&[9, 0], &[chosen]);
    let bits = t.op(&[15], &[chosen]);
    let low = t.out(0, bits);
    let same = t.op(&[3], &[low, odd]);
    let square = t.op(&[14], &[&v[10..], &v[10..], &h[..3]].concat());
    let top = t.out(2, square);
    let dot = t.op(&[5], &[top, chosen, v[3], v[4], v[5]]);
    let digits = t.op(&[16, 13], &[]);
    let d: Vec<u64> = (0..7).map(|j| t.out(j, digits)).collect();
    let tri = t.op(&[18, 11], &[&[zero], &v[..4], &h[..], &d[5..]].concat());
    let (picked, and, not) = (t.out(4, tri), t.op(&[19], &[v[5], v[6]]), t.op(&[7], &[v[9]]));
    let scaled = t.op(&[4, 77], &[not]);
    let rest = t.op(&[5], &[picked, and, scaled, v[1], d[3], v[2], d[4], v[3], dot]);
    // a tested bit, a copy, the same product twice, and a product in F of elements of K
    let (bit, copy) = (t.op(&[9, 5], &[v[6]]), t.op(&[5], &[v[6]]));
    let (once, twice) = (t.op(&[5], &[v[3], v[4], v[1]]), t.op(&[5], &[v[3], v[4], v[2]]));
    let short = t.op(&[14], &[v[1], zero, zero, v[5], zero, zero, v[0], v[2], v[3]]);
    let (k0, k1) = (t.out(0, short), t.out(1, short));
    let last = t.op(&[5], &[bit, v[0], copy, copy, once, twice, k0, k1, rest]);
    (t.zeros, t.ports) = (vec![always, same, is_zero], [&v[..], &d[..3], &[last]].concat());
    t
}

/// The circuit of the parts, on ports that are its first free words.
fn lay(parts: &[Part], sh: &Shape) -> (Circuit, Plan, Vec<u32>) {
    let mut cx = Cx::new(Mode::Setup, sh);
    let ports: Vec<u32> = parts[0].ports.iter().map(|_| cx.alloc_word(prover::cx::Part::Main)).collect();
    let mut t = Target::new(&mut cx);
    let c = compile(&mut t, parts, &ports);
    let plan = Plan::new(&c, t.copies());
    (cx.finish(1).1.unwrap(), Plan::read(&mut Reader(&plan.to_words(), 0)), ports)
}

/// Whether the statement is true, the table, and the words that were set.
fn filled(parts: &[Part], plan: &Plan, ports: &[u32], values: Vec<u64>) -> (bool, Table, Vec<u32>) {
    let (mut cx, values, mut words) = (Cx::new(Mode::Witness, &Shape::seal()), Values(values), ports.to_vec());
    let mut set = |c, v| {
        words.push(c);
        cx.set(c, v)
    };
    let ok = plan.fill(parts, &values, &mut set).is_ok();
    ports.iter().zip(parts[0].check(&values.var("a", 0)).1).for_each(|(&c, v)| cx.set(c, v));
    (ok, cx.finish(1).0, words)
}

fn witness(bits: u64) -> Vec<u64> {
    let mut v: Vec<u64> = (1..18).map(|i: u64| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
    v[7] = v[0].wrapping_add(v[1]);
    [8, 9, 13, 14, 15].iter().enumerate().for_each(|(j, &i)| v[i] = bits >> j & 1);
    v
}

#[test]
fn true_and_false_statements() {
    let parts = relation().parts();
    let (circuit, plan, ports) = lay(&parts, &Shape::seal());
    for bits in 0..32 {
        let mut v = witness(bits);
        let (ok, t, _) = filled(&parts, &plan, &ports, v.clone());
        assert!(ok && circuit.failures(&t).is_empty());
        v[7] ^= 4;
        let (ok, t, _) = filled(&parts, &plan, &ports, v);
        assert_eq!((ok, circuit.failures(&t).len()), (false, 1));
    }
}

/// A change to one word fails a row, unless the word is an output of a block, which the block's own constraints fix.
#[test]
fn every_word_is_wired() {
    let parts = relation().parts();
    let (circuit, plan, ports) = lay(&parts, &Shape::seal());
    let output = |c: u32| {
        plan.owned[0].iter().filter(|o| o.1 == c >> 8).any(|o| match parts[0].codes[o.0 as usize] {
            Code::Call { high: true, .. } | Code::Tri(_) => (180..188).contains(&(c & 255)),
            Code::Call { .. } | Code::Node(_) => (184..188).contains(&(c & 255)),
            _ => (190..193).contains(&(c & 255)),
        })
    };
    for bits in [0, 13, 31] {
        let (_, mut t, words) = filled(&parts, &plan, &ports, witness(bits));
        for (c, x) in words.iter().filter(|&&c| !output(c)).flat_map(|&c| [(c, 1), (c, 2), (c, 1 << 60)]) {
            t.set(c, t.get(c) ^ x);
            assert!(!circuit.failures(&t).is_empty(), "word {} of block {} is free", c & 255, c >> 8);
            t.set(c, t.get(c) ^ x);
        }
    }
}

/// A prover gives one op another argument, or another value, and computes all that follows from it. The blocks are then
/// computed correctly, so some row must fail, unless the ports show what they should.
#[test]
fn lies_fail() {
    let (text, mut caught) = (relation(), 0);
    let parts = text.parts();
    let (circuit, plan, ports) = lay(&parts, &Shape::seal());
    for (bits, x) in [0, 13, 31].into_iter().flat_map(|b| [(b, 1), (b, 6)]) {
        let v = witness(bits);
        let (values, honest) = (parts[0].eval(&|i| v[i as usize]), filled(&parts, &plan, &ports, v.clone()).1);
        let lying = |t: Text, about: u64| {
            let mut v = v.clone();
            v[16] = values[parts[0].at[about as usize] as usize] ^ x;
            (v[16], filled(&t.parts(), &plan, &ports, v).1)
        };
        let mut judge = |t: &Table, what: String| {
            let fails = !circuit.failures(t).is_empty();
            assert!(fails || ports.iter().all(|&c| t.get(c) == honest.get(c)), "{what}");
            caught += fails as usize;
        };
        for (r, (head, args)) in text.ops.iter().enumerate().filter(|o| !o.1 .1.is_empty()) {
            for i in (0..args.len()).filter(|_| head[0] != 20) {
                let mut t = text.clone();
                t.ops[r].1[i] = 0;
                judge(&lying(t, args[i]).1, format!("argument {i} of op {r}"));
            }
            if parts[0].codes[r].outputs() == 1 {
                let mut t = text.clone();
                t.ops[r].0 = vec![0, 16];
                let (lie, mut table) = lying(t, r as u64);
                for b in plan.owned[0].iter().filter(|o| o.0 == r as u32) {
                    (188..193).for_each(|j| table.set(256 * b.1 + j, honest.get(256 * b.1 + j)));
                }
                for w in &plan.words {
                    if matches!(w.1, Source::Fresh { reg, j, .. } if head[0] == 20 && (reg as u64, j as u64) == (args[0], head[1]))
                    {
                        table.set(w.0, lie);
                    }
                }
                judge(&table, format!("value of op {r}"));
            }
        }
    }
    assert!(caught > 500);
}

/// Tries all values below 4 at the ports and the other words. The first ports show the variables, and every solution
/// must show the values of the ops at the others. Returns the number of solutions.
fn solutions(parts: Vec<Part>) -> usize {
    let (circuit, plan, ports) = lay(&parts, &Shape::seal());
    let (_, mut table, mut words) = filled(&parts, &plan, &ports, vec![0; 8]);
    words.truncate(8);
    let mut n = 0;
    for x in 0..1u64 << (2 * words.len()) {
        words.iter().enumerate().for_each(|(i, &c)| table.set(c, x >> (2 * i) & 3));
        if circuit.failures(&table).is_empty() {
            let shown: Vec<u64> = ports.iter().map(|&c| table.get(c)).collect();
            assert_eq!(parts[0].check(&|i| shown[i as usize]).1, shown);
            n += 1;
        }
    }
    n
}

#[test]
fn ops_force_their_values() {
    let one = |f: &dyn Fn(&mut Text) -> Vec<u64>| {
        let mut t = Text::default();
        let ports = f(&mut t);
        solutions(t.showing(ports))
    };
    for bit in [1, 17] {
        let gate = one(&|t| {
            let (b, x) = (t.op(&[bit, 0], &[]), t.op(&[0, 1], &[]));
            vec![b, x, t.op(&[6], &[x, b]), t.op(&[7], &[b])]
        });
        assert_eq!(gate, 8);
    }
    // 0 has any inverse, and those of 2 and 3 are not tried
    let is_zero = one(&|t| {
        let x = t.op(&[0, 0], &[]);
        vec![x, t.op(&[8], &[x])]
    });
    assert_eq!(is_zero, 5);
    let digits = one(&|t| {
        let d = t.op(&[16, 0], &[]);
        (0..7).map(|j| t.out(j, d)).collect()
    });
    assert_eq!(digits, 8);
    let bits = one(&|t| {
        let x = t.op(&[0, 0], &[]);
        let b = t.op(&[15], &[x]);
        vec![x, t.out(0, b), t.out(1, b), t.out(2, b)]
    });
    assert_eq!(bits, 4);
}

/// The carry into an adder is the one that the op names.
#[test]
fn carry_in() {
    let mut t = Text::default();
    let (c, x) = (t.op(&[1, 0], &[]), t.op(&[0, 1], &[]));
    let alu = t.op(&[12], &[x, x, c]);
    let parts = t.showing(vec![c, alu]);
    let (circuit, plan, ports) = lay(&parts, &Shape::seal());
    for c in 0..2 {
        let (_, mut table, _) = filled(&parts, &plan, &ports, vec![c, 5]);
        let good = |w: &u64| {
            table.set(256 * plan.owned[0][0].1 + 191, *w);
            circuit.failures(&table).is_empty()
        };
        assert_eq!((0..8).filter(good).collect::<Vec<_>>(), [2 * c, 2 * c + 1]);
    }
}

#[test]
#[should_panic(expected = "need not be a bit")]
fn selector_that_is_no_bit() {
    let mut t = Text::default();
    let x = t.op(&[0, 0], &[]);
    let y = t.op(&[6], &[x, x]);
    lay(&t.showing(vec![y]), &Shape::seal());
}

#[test]
#[should_panic(expected = "upper half")]
fn upper_half_in_a_wide_circuit() {
    let mut t = Text::default();
    let x = t.op(&[0, 0], &[]);
    let y = t.op(&[10, 64, 27, 1], &[x; 13]);
    lay(&t.showing(vec![y]), &Shape::mid());
}
