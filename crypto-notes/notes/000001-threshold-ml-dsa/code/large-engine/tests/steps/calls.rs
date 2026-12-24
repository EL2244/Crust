//! The calls of a program, in the words of vectors/steps.txt, with the points and values that callers give.
use super::stream;
use large_engine::base::{Bit, Data, Held, Huge, Planes, Q, Ring, Small, Wide};
use large_engine::points::{self, Terms};
use large_engine::program::{Form, Lifted, Program, Shape, Star, To, Wire};
use large_engine::run::Run;
use std::collections::HashMap;

/// The batches that passed, with the named wires and the run of each member under its number.
pub type Done = HashMap<String, (Vec<(String, Wire)>, HashMap<usize, Run>)>;

macro_rules! on {
    ($ring:expr, $call:ident($($x:expr),*)) => {
        match $ring {
            Ring::Bit => $call::<Bit>($($x),*),
            Ring::Small => $call::<Small>($($x),*),
            Ring::Wide => $call::<Wide>($($x),*),
            Ring::Q => $call::<Q>($($x),*),
            Ring::Huge => $call::<Huge>($($x),*),
        }
    };
}

pub fn ring(word: &str) -> Ring {
    let at = ["bits", "2^17", "2^64", "q", "2^104"].iter().position(|x| *x == word).unwrap();
    [Ring::Bit, Ring::Small, Ring::Wide, Ring::Q, Ring::Huge][at]
}

fn shape(word: &str) -> Shape {
    match word {
        "lanes" => Shape::Lanes,
        "whole" => Shape::Whole,
        "equal" => Shape::Equal,
        "plain" => Shape::Plain,
        "level" => Shape::Level,
        "single-lanes" => Shape::OneLanes,
        "single-whole" => Shape::OneWhole,
        "single-plain" => Shape::OnePlain,
        "trace-zero" => Shape::OneTrace,
        _ => Shape::Low(word.strip_prefix("low-").unwrap().parse().unwrap()),
    }
}

fn to(word: &str) -> To {
    match word {
        "rows" => To::Rows,
        "plain" => To::Plain,
        "slots" => To::Slots,
        "equal" => To::Equal,
        "load" => To::Load,
        "packed" => To::Packed,
        "level" => To::Level,
        _ => match word.split_once('-').unwrap() {
            ("same", x) => To::Same(shape(x)),
            (_, x) => To::Coordinates(x.parse().unwrap()),
        },
    }
}

fn drawn<B: Held>(word: &str, planes: usize, count: usize) -> Planes<B> {
    let (mut s, mut out) = (stream(word), Planes::<B>::new(planes, count));
    (0..planes).for_each(|c| B::draw(&mut s, out.plane_mut(c), count, B::RING.bits()));
    out
}

fn values<B: Held>(word: &str, planes: usize, count: usize) -> Data {
    B::hold(drawn::<B>(word, planes, count))
}

/// The points of all holders on the polynomial through the points in known at these nodes.
fn through<B: Held>(t: &Terms, nodes: &[points::Element], known: &Planes<B>) -> Vec<Data> {
    let (w, all): (_, Vec<_>) = (B::RING.planes(), (0..t.n).map(|j| t.point::<B>(j)).collect());
    let rest = points::map::<B>(nodes, &all).times(known);
    (0..t.n).map(|j| B::hold(rest.rows(j * w, w))).collect()
}

fn of_degree<B: Held>(t: &Terms, word: &str, count: usize, degree: usize) -> Vec<Data> {
    let nodes: Vec<_> = (0..degree + 1).map(|j| t.point::<B>(j)).collect();
    through(t, &nodes, &drawn::<B>(word, nodes.len() * B::RING.planes(), count))
}

/// Points on a polynomial of this degree, whose first points are drawn.
pub fn listed(t: &Terms, ring: Ring, word: &str, count: usize, degree: usize) -> Vec<Data> {
    on!(ring, of_degree(t, word, count, degree))
}

fn shared<B: Held>(t: &Terms, shape: Shape, word: &str, count: usize) -> Vec<Data> {
    let (w, slots) = (B::RING.planes(), if shape.single() { 1 } else { t.slots });
    let each = match shape {
        Shape::Lanes | Shape::OneLanes => B::RING.lanes(),
        Shape::Whole | Shape::OneWhole => w,
        _ => 1,
    };
    let first = if shape == Shape::Equal { 1 } else { slots * each };
    let (x, mut known) =
        (drawn::<B>(word, first + t.f * w, count), Planes::<B>::new((slots + t.f) * w, count));
    for (s, k, c) in (0..slots * each * w).map(|i| (i / (each * w), i / w % each, i % w)) {
        let by = if each == B::RING.lanes() { points::lane_in::<B>(k) } else { points::digits(1 << k) };
        B::add_scaled(known.plane_mut(s * w + c), x.plane((s * each + k) % first), by[c]);
    }
    (0..t.f * w).for_each(|c| known.plane_mut(slots * w + c).copy_from_slice(x.plane(first + c)));
    let nodes: Vec<_> = (0..slots).map(|s| t.slot::<B>(s)).chain((0..t.f).map(|j| t.point::<B>(j))).collect();
    through(t, &nodes, &known)
}

/// A program in work, with names, and the given points and chosen values of each holder.
pub struct Script {
    pub program: Program,
    terms: Terms,
    pub wires: Vec<(String, Wire)>,
    lifts: HashMap<String, Lifted>,
    pub inputs: Vec<(Vec<Data>, Vec<Data>)>,
    /// Vector i of another program, for each i.
    pub foreign: Vec<Wire>,
    /// Whether a call gave nothing.
    pub refused: bool,
}

impl Script {
    pub fn new(t: &Terms) -> Script {
        let mut other = Program::new(t);
        let foreign = (0..64).map(|_| other.source(Ring::Bit, Shape::Lanes, 1)).collect();
        let (wires, lifts, inputs) = (Vec::new(), HashMap::new(), vec![(vec![], vec![]); t.n.min(256)]);
        Script { program: Program::new(t), terms: *t, wires, lifts, inputs, foreign, refused: false }
    }

    fn wire(&self, name: &str) -> Wire {
        match name.strip_prefix('#') {
            Some(i) => self.foreign[i.parse::<usize>().unwrap()],
            None => self.wires.iter().find(|x| x.0 == name).unwrap_or_else(|| panic!("no wire {name}")).1,
        }
    }

    fn form(&self, words: &[&str]) -> Form {
        let mut out = Form::default();
        for word in words {
            let star: Vec<_> = word.trim_start_matches("star(").trim_end_matches(')').split(',').collect();
            if let [x, s, period, runs] = star[..] {
                let (period, runs) = (period.parse().unwrap(), runs.parse().unwrap());
                out.star = Some(Star { x: self.wire(x), s: self.wire(s), period, runs });
            } else if let Some((a, b)) = word.split_once('*') {
                out.products.push((self.wire(a), self.wire(b)));
            } else {
                out.linear = Some(self.wire(word));
            }
        }
        out
    }

    /// One call. With run it also forms what the callers give.
    pub fn call(&mut self, names: &str, text: &str, done: Option<&Done>) {
        let (w, t): (Vec<_>, _) = (text.split(' ').collect(), self.terms);
        let number = |i: usize| w[i].parse::<u64>().unwrap();
        let out = match w[0] {
            "source" => vec![self.program.source(ring(w[1]), shape(w[2]), number(3) as usize)],
            "given" => {
                let (ring, shape, count) = (ring(w[1]), shape(w[2]), number(3) as usize);
                if let Some(done) = done {
                    let points = match w[4].split_once('.') {
                        Some((batch, name)) => {
                            let (wires, runs) = &done[batch];
                            let wire = wires.iter().find(|x| x.0 == name).unwrap().1;
                            (0..t.n).map(|j| runs[&t.number(j)].output(wire).unwrap().clone()).collect()
                        }
                        None => on!(ring, shared(&t, shape, w[4], count)),
                    };
                    self.inputs.iter_mut().zip(points).for_each(|(x, y)| x.0.push(y));
                }
                vec![self.program.given(ring, shape, count)]
            }
            "chosen" => {
                let (ring, shape, count) = (ring(w[1]), shape(w[2]), number(3) as usize);
                let planes = if shape == Shape::Equal { 1 } else { t.values(ring) };
                for (j, x) in self.inputs.iter_mut().enumerate().filter(|_| done.is_some()) {
                    x.1.push(on!(ring, values(&format!("{}/{}", w[5], t.number(j)), planes, count)));
                }
                vec![self.program.chosen(ring, shape, count, number(4) as usize)]
            }
            "sum" => {
                let part =
                    |x: &&str| x.split_once('*').map(|(a, b)| (self.wire(b), a.parse().unwrap())).unwrap();
                let parts: Vec<_> = w[2..].iter().map(part).collect();
                vec![self.program.sum(&parts, number(1))]
            }
            "part" => vec![self.program.part(self.wire(w[1]), number(2) as usize, number(3) as usize)],
            "join" => vec![self.program.join(&w[1..].iter().map(|x| self.wire(x)).collect::<Vec<_>>())],
            "pick" => {
                let (from, [step, count, signs]) = (self.wire(w[1]), [3, 4, 5].map(|i| number(i) as usize));
                let (first, all) = (number(2) as usize, number(6) as usize);
                let lanes = (0..count).map(|i| ((first + step * i) % all, signs > 0 && i % signs == 0));
                vec![self.program.pick(from, lanes.collect())]
            }
            "cast" => vec![self.program.cast(self.wire(w[1]))],
            "gate" => vec![self.program.keep(self.form(&w[1..]))],
            "values" => vec![self.program.keep_values(self.form(&w[2..]), to(w[1]))],
            "lift" => {
                let form = (w.len() > 4).then(|| self.form(&w[4..]));
                let lift = self.program.lift(ring(w[1]), number(2) as usize, form, number(3) as usize);
                self.lifts.insert(names.into(), lift);
                vec![lift.bit]
            }
            "weigh" => <[_; 2]>::from(self.program.weighed(self.lifts[w[1]], number(2))).to_vec(),
            "factors" => self.lifts[w[1]].factors().map_or(vec![], |x| vec![x.0, x.1]),
            other => panic!("no call is named {other}"),
        };
        self.refused |= out.is_empty();
        self.wires.extend(names.split(',').map(String::from).zip(out));
    }
}
