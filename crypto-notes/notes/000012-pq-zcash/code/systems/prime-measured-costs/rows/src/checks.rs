//! The constraints of the relations, each known by the place in the source that asks for it.
//! A build with the feature tamper can leave out the constraints of one place (DELETE=file:line:column), write a false value at a place,
//! and tell at which places a witness fails. Other builds do none of this.
use crate::{circuit::*, hash::Dg};
use std::collections::{BTreeMap, BTreeSet};
use std::{cell::RefCell, panic::Location, sync::OnceLock};

pub const TAMPER: bool = cfg!(feature = "tamper");
pub type Place = &'static Location<'static>;
pub fn show(p: Place) -> String {
    format!("{}:{}:{}", p.file().rsplit('/').next().unwrap(), p.line(), p.column())
}
/// Flip a bit of the value with this number, or write these values.
#[derive(Clone)]
pub enum Lie {
    Flip(usize),
    Write(Vec<u64>),
}
/// What one run of a relation met.
#[derive(Default)]
pub struct Watch {
    pub seen: BTreeSet<Place>,
    /// places whose constraints fail; put_off: those that the small circuit collects, and lays down at one later place
    pub failed: BTreeSet<Place>,
    pub put_off: BTreeSet<Place>,
    /// for each place, the values that could be falsified
    pub values: BTreeMap<Place, Vec<u64>>,
    /// the words that entered a network
    pub net: Vec<Dg>,
    lie: Option<(Place, Lie)>,
    count: BTreeMap<Place, usize>,
}
impl Watch {
    /// The places whose deletion alone would leave no failure.
    pub fn alone(&self) -> Vec<Place> {
        let one = |s: &BTreeSet<Place>| s.first().copied().filter(|_| s.len() == 1);
        let later = |p: Place| one(&self.put_off).filter(|_| self.lie.as_ref().is_none_or(|l| l.0 != p));
        one(&self.failed).into_iter().flat_map(|p| [Some(p), later(p)]).flatten().collect()
    }
}
thread_local!(static WATCH: RefCell<Option<Watch>> = const { RefCell::new(None) });
fn with<T>(f: impl FnOnce(&mut Watch) -> T) -> Option<T> {
    if TAMPER {
        WATCH.with_borrow_mut(|w| w.as_mut().map(f))
    } else {
        None
    }
}
/// Runs f, which tells the lie at the given place. Failures at places are noted here, and do not clear Cx::ok.
pub fn watch<T>(lie: Option<(Place, Lie)>, f: impl FnOnce() -> T) -> (T, Watch) {
    WATCH.set(Some(Watch { lie, ..Default::default() }));
    (f(), WATCH.take().unwrap())
}
/// For a relation that runs twice: forgets the failures and counts of the first pass.
pub fn rewind() {
    with(|w| (w.failed, w.put_off, w.count) = Default::default());
}
/// The caller's place, for a value that is written before its constraints.
#[track_caller]
pub fn place() -> Place {
    Location::caller()
}
pub fn gone_at(at: Place) -> bool {
    static DELETE: OnceLock<String> = OnceLock::new();
    with(|w| w.seen.insert(at));
    TAMPER && {
        let d = DELETE.get_or_init(|| std::env::var("DELETE").unwrap_or_default());
        !d.is_empty() && *d == show(at)
    }
}
/// Whether the constraints of the caller's place are deleted.
#[track_caller]
pub fn gone() -> bool {
    gone_at(place())
}
/// The value to write in place of v, which the constraints of this place fix.
pub fn lie_at(at: Place, v: u64) -> u64 {
    with(|w| {
        let (n, all) = (w.count.entry(at).or_default(), w.values.entry(at).or_default());
        *n += 1;
        if all.len() < *n {
            all.push(v)
        }
        match &w.lie {
            Some((p, Lie::Flip(j))) if *p == at && *j == *n - 1 => v ^ 1,
            Some((p, Lie::Write(x))) if *p == at => *x.get(*n - 1).unwrap_or(&v),
            _ => v,
        }
    })
    .unwrap_or(v)
}
pub fn lies_at(at: Place, v: &[u64]) -> Vec<u64> {
    v.iter().map(|x| lie_at(at, *x)).collect()
}
#[track_caller]
pub fn lie(v: u64) -> u64 {
    lie_at(place(), v)
}
/// Notes a failed constraint that is laid down later.
pub fn put_off(at: Place) {
    with(|w| w.put_off.insert(at));
}
pub fn entered(words: impl FnOnce() -> Vec<Dg>) {
    with(|w| w.net = words());
}
/// The constraints that f adds, as those of the given place.
pub fn here_at(at: Place, c: &mut Cx, f: impl FnOnce(&mut Cx)) {
    if !TAMPER {
        return f(c);
    }
    if gone_at(at) {
        return;
    }
    let was = std::mem::replace(&mut c.ok, true);
    f(c);
    c.ok = was && (c.ok || with(|w| w.failed.insert(at)).is_some())
}
#[track_caller]
pub fn here(c: &mut Cx, f: impl FnOnce(&mut Cx)) {
    here_at(place(), c, f)
}
pub trait Checks {
    /// a = b
    fn same(&mut self, a: &Kv, b: &Kv);
    fn same4(&mut self, a: &[Kv], b: &[Kv]);
    fn samef(&mut self, a: &Fv, b: &Fv);
    /// a b = c
    fn must(&mut self, a: &Fv, b: &Fv, c: &Fv);
    /// The sum of the products is c.
    fn must_sum(&mut self, g: &[(&Fv, &Fv)], c: &Fv);
    /// A fresh bit.
    fn flag(&mut self, v: bool) -> Kv;
}
impl Checks for Cx {
    #[track_caller]
    fn same(&mut self, a: &Kv, b: &Kv) {
        here(self, |x| x.eqk(a, b))
    }
    #[track_caller]
    fn same4(&mut self, a: &[Kv], b: &[Kv]) {
        here(self, |x| x.eqd(a, b))
    }
    #[track_caller]
    fn samef(&mut self, a: &Fv, b: &Fv) {
        here(self, |x| x.eq(a, b))
    }
    #[track_caller]
    fn must(&mut self, a: &Fv, b: &Fv, c: &Fv) {
        here(self, |x| x.enforce(a, b, c))
    }
    #[track_caller]
    fn must_sum(&mut self, g: &[(&Fv, &Fv)], c: &Fv) {
        here(self, |x| x.dot_is(g, c))
    }
    #[track_caller]
    fn flag(&mut self, v: bool) -> Kv {
        let (odd, v) = (lie(0) == 1, lie(v as u64) == 1);
        if odd {
            here(self, |x| x.ok = false);
            self.word(v as u64 ^ 2)
        } else if gone() {
            self.word(v as u64)
        } else {
            self.bit(v)
        }
    }
}
/// Prints each place, with the circuits that use it.
pub fn main() {
    assert!(TAMPER, "needs the feature tamper");
    let mut all = std::collections::BTreeMap::<String, Vec<&str>>::new();
    for s in &crate::circuits::cfg().specs {
        let run = || {
            let mut c = Cx::native();
            let k = vec![c.cd(&[0; 4]); s.slots.len()];
            (s.app)(&mut c, &k, &());
        };
        watch(None, run).1.seen.into_iter().for_each(|p| all.entry(show(p)).or_default().push(s.name));
    }
    all.iter().for_each(|(p, c)| println!("{p} {}", c.join(" ")));
}
