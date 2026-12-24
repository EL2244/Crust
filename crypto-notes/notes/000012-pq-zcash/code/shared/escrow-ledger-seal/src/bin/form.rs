// form: checks that the compiled gates read Phi_p(wires, constants) = sw v[p], as in Section B of the page on registered keys
use escrow_seal::{circuit::*, compiler::*};
use std::collections::HashSet;

/// An affine form over GF(2) is held as the XOR of pseudorandom labels of its inputs. Different forms have different
/// labels, but for a chance of about 2^-64 for each pair.
type Word = [u64; 32];
fn label(i: u64) -> u64 {
    let z = (i + 1).wrapping_mul(0x9e3779b97f4a7c15);
    let z = (z ^ z >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
    let z = (z ^ z >> 27).wrapping_mul(0x94d049bb133111eb);
    z ^ z >> 31
}

/// Changes of the circuit that leave the form
#[derive(Clone, Copy, PartialEq)]
enum Fault {
    None,
    DisclosedInProduct,
    SecondSwitch,
    SwitchTimesWire,
    ExtraProduct,
    ProductFiledElsewhere,
    ClosedTwice,
    LeftOpen,
}
const FAULTS: [Fault; 7] = [
    Fault::DisclosedInProduct,
    Fault::SecondSwitch,
    Fault::SwitchTimesWire,
    Fault::ExtraProduct,
    Fault::ProductFiledElsewhere,
    Fault::ClosedTwice,
    Fault::LeftOpen,
];

struct Form<'a> {
    l: &'a Lay,
    fault: Fault,
    /// products of affine forms over GF(2^16) in each gate, two gates to a word
    products: Vec<usize>,
    /// the words named by the terms since the last one was closed
    open: HashSet<usize>,
    closed: HashSet<usize>,
    constants: HashSet<usize>,
    switches: HashSet<u64>,
    disclosed: HashSet<usize>,
    /// reads of v outside the term sw v[p], and terms or closings at the wrong word
    stray: usize,
}

impl Cx for Form<'_> {
    type T = Word;
    fn w(&mut self, i: usize) -> Word {
        if i >= self.l.pv {
            self.stray += 1
        } else if i >= self.l.nw {
            self.constants.insert(i);
        }
        std::array::from_fn(|b| label(32 * i as u64 + b as u64))
    }
    fn k(&mut self, c: u32) -> Word {
        std::array::from_fn(|b| if c >> b & 1 == 1 { label(u64::MAX - 1) } else { 0 })
    }
    fn x(&mut self, a: &Word, b: &Word) -> Word {
        std::array::from_fn(|i| a[i] ^ b[i])
    }
    fn rot(&mut self, a: &Word, n: u32, m: u32) -> Word {
        std::array::from_fn(|i| if m >> i & 1 == 1 { a[(i + 32 - n as usize) % 32] } else { 0 })
    }
    fn bc(&mut self, a: &Word, b: u32) -> Word {
        [a[b as usize]; 32]
    }
    /// Bit products that share a factor make one product: sum of beta_u a b_u = a (sum of beta_u b_u).
    fn prod(&mut self, h: usize, a: &Word, b: &Word) {
        let b = &if self.fault == Fault::DisclosedInProduct && h == self.l.ca { self.w(self.l.pv) } else { *b };
        self.open.insert(h);
        for q in 0..2 {
            let live = || (16 * q..16 * q + 16).filter(|&u| a[u] != 0 && b[u] != 0);
            let kinds = |w: &Word| live().map(|u| w[u]).collect::<HashSet<_>>().len();
            self.products[2 * h + q] += kinds(a).min(kinds(b))
        }
    }
    fn lin(&mut self, h: usize, _: &Word) {
        self.open.insert(h);
    }
    fn fin(&mut self, h: usize) {
        if h == self.l.ca {
            let (a, b) = (self.w(0), self.w(1));
            match self.fault {
                Fault::ExtraProduct => self.prod(h, &a, &b),
                Fault::ProductFiledElsewhere => self.prod(self.l.aa, &a, &b),
                _ => {}
            }
        }
        self.stray += self.open.drain().filter(|&g| g != h).count() + !self.closed.insert(h) as usize
    }
    fn gv(&mut self, h: usize, b: &Word, i: usize) {
        let first = i == self.l.pv;
        let b = if self.fault == Fault::SecondSwitch && first { [label(0); 32] } else { *b };
        let i = if self.fault == Fault::SwitchTimesWire && first { self.l.aa } else { i };
        self.switches.extend(b);
        if (self.l.pv..self.l.pv + self.l.nvw).contains(&i) && h == self.l.vhost(i - self.l.pv) {
            self.disclosed.insert(i);
        } else {
            self.stray += 1
        }
        self.fin(h)
    }
}

fn check(l: &Lay, fault: Fault) -> (bool, String) {
    let set = HashSet::new;
    let mut f = Form {
        l,
        fault,
        products: vec![0; 2 * l.nw],
        open: set(),
        closed: set(),
        constants: set(),
        switches: HashSet::new(),
        disclosed: set(),
        stray: 0,
    };
    circ(&mut f, l);
    let a = f.w(0);
    match fault {
        Fault::ClosedTwice => f.fin(l.na + 2),
        Fault::LeftOpen => f.lin(l.aa, &a),
        _ => {}
    }
    let (most, stray) = (*f.products.iter().max().unwrap(), f.stray + f.open.len());
    let ok = most <= 16 && stray == 0 && f.switches.len() == 1 && f.disclosed.len() == l.nvw;
    let (k0, c, v, s) = (2 * l.nw, f.constants.len(), 2 * f.disclosed.len(), f.switches.len());
    (
        ok,
        format!(
            "k0 {k0}, words of constants {c}, disclosed symbols {v}, switches {s}, stray terms {stray}, most products in a gate {most}"
        ),
    )
}

fn main() {
    let mut all = true;
    let payments = [(true, 34), (false, 42), (false, 34)]
        .map(|(ppk, rate)| (format!("payment, ppk {} rate {rate}", ppk as u8), Pg::new(ppk, rate, false)));
    let keys = [("activation", true), ("renewal", false)].map(|(name, act)| (name.to_string(), Pg::reg(act, 400).0));
    for (name, p) in payments.iter().chain(&keys) {
        let (ok, line) = check(&p.l, Fault::None);
        let kinds = p.pw.chunks(p.l.pv - p.l.nw).collect::<HashSet<_>>().len();
        let caught = FAULTS.iter().filter(|&&f| !check(&p.l, f).0).count();
        println!(
            "{name}: {line}; lanes {} with {kinds} different constants; form {ok}; faults caught {caught} of 7",
            p.m
        );
        all &= ok && caught == FAULTS.len()
    }
    assert!(all)
}
