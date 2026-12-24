//! Two proofs of one evaluator under one pad, as linear equations on r (specs/nunatak.md, section 5, and
//! specs/nunatak-stateless.md, sections 7 and 8), for sessions on one nonce.
//!
//! Each value of a level is linear in the second factors v of the relations, with coefficients that the dealer forms
//! from its halves u, the weights and the coins. Each v is an affine function of a few unknown bits of its
//! coordinate: the monomials of each digit of r, the G and P of nodes, and products of two of these.
use super::{Signed, Talk, bit, openings};
use attacks_stateless::bits::{Solved, System, lines, threads};
use nunatak::field::{Field, Gf256};
use nunatak_stateless::adder::{FIRST, Plan, SECOND};
use nunatak_stateless::check::lanes;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::oracle::{Key, prf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// An affine function of the unknown bits of one coordinate. The top bit is its constant.
type Form = u64;
const ONE: Form = 1 << 63;
/// The monomials of the digits of r: 3 for the digit of two places and 7 for each other one.
const MONOMIALS: usize = 38;

/// The number of the monomial t of digit d.
fn monomial(d: usize, t: usize) -> usize {
    if d == 0 { t - 1 } else { 7 * d - 5 + t }
}

/// The places of the bits that are set.
fn ones(form: Form) -> impl Iterator<Item = usize> {
    let rests = std::iter::successors(Some(form), |rest| Some(rest & rest.wrapping_sub(1)));
    rests.take_while(|&rest| rest != 0).map(|rest| rest.trailing_zeros() as usize)
}

/// The G or P of a range of digits.
type Atom = (usize, usize, bool);

/// The unknown bits of a coordinate after the monomials, in the order met.
#[derive(Default)]
pub struct Names(Vec<Vec<Atom>>);

impl Names {
    fn of(&mut self, name: Vec<Atom>) -> Form {
        if !self.0.contains(&name) {
            self.0.push(name.clone());
        }
        1 << (MONOMIALS + self.0.iter().position(|n| *n == name).expect("a name"))
    }
}

/// The values that the unknown bits of a coordinate can take: a point, plus any sum of the basis.
pub struct Span {
    point: Form,
    basis: Vec<Form>,
}

impl Names {
    /// Nothing is known of r.
    pub fn any(&self) -> Vec<Span> {
        let units = || (0..MONOMIALS + self.0.len()).map(|i| 1 << i).collect();
        (0..1280).map(|_| Span { point: 0, basis: units() }).collect()
    }

    /// The unknown bits for given a and r.
    fn bits(&self, a: u32, r: u32) -> Form {
        let part = |v: u32, lo: usize, hi: usize| (v % (1 << (3 * hi + 2))) >> (3 * lo).saturating_sub(1);
        let atom = |&(lo, hi, p): &Atom| {
            let (sum, size) = (part(a, lo, hi) + part(r, lo, hi), part(u32::MAX, lo, hi) + 1);
            if p { sum == size - 1 } else { sum >= size }
        };
        let digits = (0..6).flat_map(|d| (1..if d == 0 { 4 } else { 8 }).map(move |t| (d, t)));
        let set = digits.filter(|&(d, t)| t & !part(r, d, d) == 0).map(|(d, t)| monomial(d, t as usize));
        let named = (0..self.0.len()).filter(|&i| self.0[i].iter().all(atom)).map(|i| MONOMIALS + i);
        set.chain(named).fold(0, |form, i| form | 1 << i)
    }

    /// A release leaves open about 50 values of the index of piece J, and so of r.
    pub fn beside(&self, signed: &Signed, talk: &Talk, own: &Keys) -> Vec<Span> {
        let [ia, ib, fourth] = [talk.session.roles[2], talk.session.roles[1], talk.session.fourth()]
            .map(|j| talk.indices(own, j));
        let span = |c: usize| {
            let mut all = signed.choices(c).map(|x| self.bits(ia[c] + ib[c], x.1 + fourth[c] + 1));
            let (point, mut basis) = (all.next().expect("a value"), Vec::new());
            for v in all {
                let rest = basis.iter().fold(v ^ point, |v: Form, b: &Form| v.min(v ^ b));
                basis.extend((rest != 0).then_some(rest));
            }
            Span { point, basis }
        };
        (0..1280).map(span).collect()
    }
}

/// A second factor: a coefficient of a digit's G or P, or the product of some opened values.
#[derive(Clone)]
enum Factor {
    Digit(usize, bool, usize),
    Opened(Vec<usize>),
}

/// The coefficient of the monomial s of a in the test of digit d, as a form in the monomials of r.
fn coefficient(d: usize, width: usize, propagate: bool, s: usize) -> Form {
    let size = 1 << width;
    let test = |a: usize, rho: usize| if propagate { a + rho == size - 1 } else { a + rho >= size };
    let below = |x: usize| (0..size).filter(move |y| y & !x == 0);
    let term =
        |t: usize| below(s).flat_map(move |a| below(t).map(move |rho| (a, rho))).filter(|&(a, r)| test(a, r));
    let odd = (0..size).filter(|&t| term(t).count() % 2 == 1);
    odd.fold(0, |form, t| form ^ if t == 0 { ONE } else { 1 << monomial(d, t) })
}

/// The terms of a product of opened values, by the set of masks in each.
fn expand(list: &[usize]) -> Vec<Factor> {
    let rest = |s: usize| (0..list.len()).filter(|i| s >> i & 1 == 0).map(|i| list[i]).collect();
    (1..1 << list.len()).map(|s| Factor::Opened(rest(s))).collect()
}

/// The second factors of a coordinate in the order of the proof, and what each opening opens.
fn factors(plan: &Plan) -> (Vec<Factor>, Vec<(usize, bool)>) {
    let (digits, at) = (plan.digits.len(), plan.node_exchanges());
    let digit =
        |d: usize, p: bool| (1..1 << plan.digits[d]).map(|s| Factor::Digit(d, p, s)).collect::<Vec<_>>();
    let mut value: Vec<[Vec<Factor>; 2]> = (0..digits).map(|d| [digit(d, false), digit(d, true)]).collect();
    value.resize(digits + plan.nodes.len(), Default::default());
    let (mut out, mut opened) = (Vec::new(), Vec::new());
    for (e, list) in openings(plan).into_iter().enumerate() {
        for (child, p) in list {
            out.extend(value[child][usize::from(p)].clone());
            opened.push((child, p));
        }
        for k in (0..plan.nodes.len()).filter(|&k| at[k] == e + 1) {
            let children = &plan.nodes[k];
            let number = |c: usize, p: bool| opened.iter().position(|o| *o == (c, p));
            let mut g = value[children[children.len() - 1]][0].clone();
            for i in 0..children.len() - 1 {
                let later = children[i + 1..].iter().map(|&c| number(c, true));
                let list: Option<Vec<_>> = [number(children[i], false)].into_iter().chain(later).collect();
                g.extend(expand(&list.expect("opened values")));
            }
            let all: Option<Vec<_>> = children.iter().map(|&c| number(c, true)).collect();
            value[digits + k] = [g, all.map_or(Vec::new(), |list| expand(&list))];
        }
    }
    let (one, carry) = (Factor::Opened(Vec::new()), Factor::Opened(vec![opened.len() - 1]));
    out.extend([one.clone(), one.clone()]);
    (1..plan.top).for_each(|_| out.extend([one.clone(), carry.clone(), one.clone()]));
    (out, opened)
}

/// The lowest and the highest digit under a child.
fn span(plan: &Plan, child: usize) -> (usize, usize) {
    match child.checked_sub(plan.digits.len()) {
        None => (child, child),
        Some(k) => (span(plan, plan.nodes[k][0]).0, span(plan, plan.nodes[k][plan.nodes[k].len() - 1]).1),
    }
}

/// The Lagrange basis on the nodes lo to hi at the point z.
fn lagrange(lo: u32, hi: u32, z: Gf256) -> Vec<Gf256> {
    let product = |n: u32, at: Gf256| {
        (lo..=hi).filter(|&m| m != n).fold(Gf256::one(), |p, m| p.mul(at.sub(Gf256::node(m))))
    };
    (lo..=hi).map(|n| product(n, z).mul(product(n, Gf256::node(n)).inv())).collect()
}

fn inner(a: &[Gf256], b: impl Iterator<Item = Gf256>) -> Gf256 {
    a.iter().zip(b).fold(Gf256::zero(), |sum, (x, y)| sum.add(x.mul(y)))
}

fn element(bytes: &[u8]) -> Gf256 {
    Gf256::from_bytes(bytes).expect("32 bytes")
}

/// A level from the second on: the folded first factors, and the place and weight of each slot in the folded vector.
struct Level {
    blocks: usize,
    u: Vec<Gf256>,
    place: Vec<usize>,
    weight: Vec<Gf256>,
}

/// One proof, as its first verifier holds it.
pub struct Proved {
    /// V_P and the coins.
    sent: Vec<u8>,
    u: Vec<u8>,
    weights: Vec<Gf256>,
    lanes: Vec<Gf256>,
    levels: Vec<Level>,
    pu: Gf256,
    /// For each value of the levels: its level, its node and the share of the first verifier.
    values: Vec<(usize, u32, Gf256)>,
}

impl Proved {
    /// The proof of the evaluator in a place, from its message to the dealer and the key of ST_1.
    pub fn new(talk: &Talk, own: &Keys, place: usize, sent: Vec<u8>, key: &Key) -> Proved {
        let one = lanes(&talk.dealer(own).rel[place][0], 20);
        let (view, first) =
            (sent[..64].try_into().expect("a view"), sent[64..128].try_into().expect("a coin"));
        let each = Gf256::oracle_weights(view, first, one.shape.relations());
        let products = one.shape.products.iter().zip(each);
        let weights: Vec<_> = products.flat_map(|(&n, w)| std::iter::repeat_n(w, n as usize)).collect();
        let point = |i: usize| element(&sent[96 + 32 * i..128 + 32 * i]);
        let (slots, mut stream) = (weights.len(), prf(key, b"proof-v1", view));
        let mut p = Proved {
            u: one.factors.clone(),
            weights,
            lanes: lagrange(1, 16, point(1)),
            levels: Vec::new(),
            pu: Gf256::zero(),
            values: (17..32).map(|n| (1, n, Gf256::draw(&mut stream))).collect(),
            sent: sent.clone(),
        };
        let (mut u, mut place, mut weight) =
            (p.first(&p.lanes), (0..slots).collect(), vec![Gf256::one(); slots]);
        for (i, &blocks) in nunatak::proof::plan(slots).iter().enumerate() {
            let (level, l, size) = (i + 2, blocks as u32, u.len().div_ceil(blocks));
            u.resize(blocks * size, Gf256::zero());
            let nodes: Vec<u32> = if level < 5 {
                (1..2 * l).filter(|&n| n != l).collect()
            } else {
                (0..=2 * l).filter(|&n| n != l).collect()
            };
            if level == 5 {
                p.pu = Gf256::draw(&mut stream);
            }
            p.values.extend(nodes.into_iter().map(|n| (level, n, Gf256::draw(&mut stream))));
            let this = Level { blocks, u, place, weight };
            let basis = lagrange(1, l, point(level));
            u = (0..size).map(|e| inner(&basis, (0..blocks).map(|n| this.u[n * size + e]))).collect();
            place = this.place.iter().map(|x| x % size).collect();
            weight = (0..slots).map(|s| this.weight[s].mul(basis[this.place[s] / size])).collect();
            p.levels.push(this);
        }
        p
    }

    /// The first factors of level 1 with their weights, summed over the lanes by a basis.
    fn first(&self, basis: &[Gf256]) -> Vec<Gf256> {
        let slots = self.weights.len();
        let sum = |s: usize| (0..16).fold(Gf256::zero(), |v, x| v.add(basis[x].scale(self.u[x * slots + s])));
        (0..slots).map(|s| sum(s).mul(self.weights[s])).collect()
    }

    /// Value k is the sum over lanes x and slots s of lane[x] slot[s] v[x][s], plus a multiple of pv.
    fn equation(&self, k: usize) -> (Vec<Gf256>, Vec<Gf256>, Gf256) {
        let (level, node, _) = self.values[k];
        if level == 1 {
            let basis = lagrange(1, 16, Gf256::node(node));
            return (self.first(&basis), basis, Gf256::zero());
        }
        let l = &self.levels[level - 2];
        let (size, low) = (l.u.len() / l.blocks, u32::from(level < 5));
        let mut basis = lagrange(low, l.blocks as u32, Gf256::node(node));
        let head = if level == 5 { basis.remove(0) } else { Gf256::zero() };
        let at = |e: usize| inner(&basis, (0..l.blocks).map(|n| l.u[n * size + e])).add(head.mul(self.pu));
        let u: Vec<_> = (0..size).map(at).collect();
        let entry: Vec<_> = (0..l.u.len()).map(|x| u[x % size].mul(basis[x / size])).collect();
        let slot = (0..l.place.len()).map(|s| entry[l.place[s]].mul(l.weight[s])).collect();
        (slot, self.lanes.clone(), u[0].mul(head))
    }
}

/// Two proofs on one view, the XOR of their levels, and the number of the unknown pv of each.
pub struct Pair {
    forms: Vec<Vec<Form>>,
    runs: [Proved; 2],
    xor: Vec<Gf256>,
    pv: [usize; 2],
}

impl Pair {
    /// The XOR is that of the two messages to the other evaluator, which start with three planes of top shares.
    pub fn new(
        talk: &Talk,
        own: &Keys,
        names: &mut Names,
        runs: [Proved; 2],
        xor: &[u8],
        pv: [usize; 2],
    ) -> Pair {
        let (plan, dealer) = (talk.plan(), talk.dealer(own));
        let ((factors, opened), places) = (factors(&plan), plan.places());
        let (ia, ib) = (talk.indices(own, talk.session.roles[2]), talk.indices(own, talk.session.roles[1]));
        let table =
            |d: usize, p| (0..1 << plan.digits[d]).map(|s| coefficient(d, plan.digits[d], p, s)).collect();
        let kappa: Vec<[Vec<Form>; 2]> = (0..6).map(|d| [table(d, false), table(d, true)]).collect();
        let atom = |j: usize| (span(&plan, opened[j].0).0, span(&plan, opened[j].0).1, opened[j].1);
        let mut forms = Vec::new();
        for c in 0..1280 {
            let masks = |j: usize| {
                bit(&dealer.rel[FIRST][0].linear[j], c) != bit(&dealer.rel[SECOND][0].linear[j], c)
            };
            let mut e = Vec::new();
            for (j, &(child, p)) in opened.iter().enumerate() {
                let value = if child < 6 {
                    let a = ((ia[c] + ib[c]) >> places[child]) as usize % (1 << plan.digits[child]);
                    let table = &kappa[child][usize::from(p)];
                    (0..table.len()).filter(|s| s & !a == 0).fold(0, |v, s| v ^ table[s])
                } else {
                    names.of(vec![atom(j)])
                };
                e.push(if masks(j) { value ^ ONE } else { value });
            }
            let mut form = |f: &Factor| match f {
                Factor::Digit(d, p, s) => kappa[*d][usize::from(*p)][*s],
                Factor::Opened(list) => match list[..] {
                    [] => ONE,
                    [i] => e[i],
                    [i, j] => {
                        let (x, y) =
                            (if masks(j) { e[i] } else { 0 }, if masks(i) { e[j] & !ONE } else { 0 });
                        names.of(vec![atom(i), atom(j)]) ^ x ^ y
                    }
                    _ => panic!("no plan of the nonce has such a product"),
                },
            };
            forms.push(factors.iter().map(&mut form).collect());
        }
        Pair { forms, runs, xor: xor[480..].chunks(32).map(element).collect(), pv }
    }

    /// The values whose two equations differ, and none if the ciphertexts are equal. A value of level i reads V_P,
    /// h_0 and the points below i.
    fn useful(&self) -> Vec<usize> {
        let [a, b] = &self.runs;
        if self.xor.iter().all(|v| v.is_zero()) {
            return Vec::new();
        }
        let read = |k: usize| 96 + 32 * a.values[k].0;
        let differ =
            |&k: &usize| a.sent[..read(k)] != b.sent[..read(k)] || (a.values[k].0 == 5 && a.pu != b.pu);
        (0..a.values.len()).filter(differ).collect()
    }

    /// The columns and the right side of the sum of both equations on value k.
    fn rows(&self, k: usize, spans: &[Span], unknowns: usize) -> (Vec<[u64; 4]>, [u64; 4]) {
        let (mut columns, mut right) = (vec![Gf256::zero(); unknowns], self.xor[k]);
        for (run, pv) in self.runs.iter().zip(self.pv) {
            let (slot, lane, mut times) = run.equation(k);
            right = right.add(run.values[k].2);
            let mut at = 0;
            for (c, forms) in self.forms.iter().enumerate() {
                let mut sums = [Gf256::zero(); 64];
                for (f, &form) in forms.iter().enumerate() {
                    let v = slot[c / 16 * forms.len() + f];
                    ones(form).for_each(|i| sums[i] = sums[i].add(v));
                }
                let sum =
                    |form: Form| ones(form).fold(Gf256::zero(), |v, i| v.add(sums[i])).mul(lane[c % 16]);
                right = right.add(sum(ONE | spans[c].point));
                for &form in &spans[c].basis {
                    (columns[at], at) = (columns[at].add(sum(form)), at + 1);
                }
            }
            for column in &mut columns[at + 256 * pv..][..256] {
                (*column, times) = (column.add(times), times.mul(Gf256::node(2)));
            }
        }
        (columns.into_iter().map(|v| v.0).collect(), right.0)
    }
}

/// What the pairs on one nonce show: the equations over GF(2), the unknowns, and the 17 low bits of r where the
/// equations fix them.
pub fn read(pairs: &[Pair], spans: &[Span]) -> (usize, usize, Vec<Option<u32>>) {
    let bits: usize = spans.iter().map(|s| s.basis.len()).sum();
    let unknowns = bits + 256 * (1 + pairs.iter().flat_map(|p| p.pv).max().unwrap_or(0));
    let list: Vec<_> = pairs.iter().flat_map(|p| p.useful().into_iter().map(move |k| (p, k))).collect();
    if 256 * list.len() < unknowns {
        return (256 * list.len(), unknowns, vec![None; 1280]);
    }
    let (system, next) = (Mutex::new(System::new(list.len(), unknowns)), AtomicUsize::new(0));
    std::thread::scope(|scope| {
        for _ in 0..threads() {
            scope.spawn(|| {
                loop {
                    let block = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&(pair, k)) = list.get(block) else { break };
                    let (columns, right) = pair.rows(k, spans, unknowns);
                    let lines = lines(&columns, &right);
                    system.lock().expect("the system").put(block, &lines);
                }
            });
        }
    });
    let Solved { values, fits, .. } = system.into_inner().expect("the system").solve(threads());
    let place =
        |p: usize| if p < 2 { monomial(0, 1 << p) } else { monomial((p + 1) / 3, 1 << ((p + 1) % 3)) };
    let mut values = values.into_iter();
    let mut low = |span: &Span| {
        let part: Vec<_> = values.by_ref().take(span.basis.len()).collect();
        let form =
            span.basis.iter().zip(part).try_fold(span.point, |f, (b, v)| Some(if v? { f ^ b } else { f }))?;
        fits.then(|| (0..17).fold(0, |r, p| r | ((form >> place(p) & 1) as u32) << p))
    };
    (256 * list.len(), unknowns, spans.iter().map(&mut low).collect())
}
