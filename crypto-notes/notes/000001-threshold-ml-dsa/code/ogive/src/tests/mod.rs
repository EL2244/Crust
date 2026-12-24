//! Runs on dealt keys and ideal kits, and attacks that work with one rule dropped.
mod more_checks;
mod pairs;
mod three;
mod three_checks;

use crate::lab;
use crate::{Abort, Coordinator, Form, Keeper, Name, Next, Parties, Plan};
use std::cell::Cell;

impl Keeper {
    /// List, on an approval for the own description, key and party.
    pub(crate) fn approve(
        &mut self,
        x: &[u8],
        set: Parties,
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let (did, gid) = (self.s.g.did, self.s.g.gid);
        self.list(x, &did, &gid, self.s.i, set, ctx, msg)
    }
}

thread_local!(static GRID: Cell<bool> = const { Cell::new(false) });

/// The row of a play, on stock pieces: with cells, or on a grid inside on_both_rows.
fn row(form: Form) -> u8 {
    [[13, 15], [1, 7]][usize::from(form == Form::Three)][usize::from(GRID.get())]
}
/// Runs a play on the row with cells, and again on the row with a grid.
fn on_both_rows(play: impl Fn()) {
    for grid in [false, true] {
        GRID.set(grid);
        play();
    }
    GRID.set(false);
}

/// The processes of a set by place, and their coordinator.
pub(crate) struct World {
    pub c: Coordinator,
    pub ks: Vec<Keeper>,
    pub set: Parties,
    pub pool: Name,
}
impl World {
    pub fn new(form: Form, row: u8, n: usize, set: Parties, label: &str) -> Self {
        let three = form == Form::Three;
        let d = lab::description(form, row, if three { 3 } else { 4 }, n, if three { 0 } else { 3 });
        let (g, signers) = lab::deal(&d, label);
        let (pools, seen) = lab::ideal(&signers, set, 4096, 4096, label);
        let mut c = Coordinator::new(g, set).unwrap();
        let mut all: Vec<_> = signers.into_iter().map(Some).collect();
        let mut ks: Vec<_> =
            c.places().iter().map(|&i| Keeper::new(all[usize::from(i) - 1].take().unwrap())).collect();
        ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
        let pool = c.keep(seen).unwrap();
        Self { c, ks, set, pool }
    }
    /// One block of count attempts. It gives the Take request.
    pub fn stock(&mut self, count: usize) -> Vec<u8> {
        let (b, ask) = self.c.commit(&self.pool, count).unwrap();
        let r: Vec<_> = self.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
        let (b, asks) = b.committed(&self.c, &r).unwrap();
        let r: Vec<_> = self.ks.iter_mut().zip(&asks).map(|(k, x)| k.open(x).unwrap()).collect();
        let take = b.opened(&mut self.c, &r).unwrap();
        self.ks.iter_mut().for_each(|k| k.take(&take).unwrap());
        take
    }
    /// One step at all places.
    pub fn each(
        &mut self,
        asks: &[Vec<u8>],
        f: fn(&mut Keeper, &[u8]) -> Result<Vec<u8>, Abort>,
    ) -> Vec<Vec<u8>> {
        self.ks.iter_mut().zip(asks).map(|(k, x)| f(k, x).unwrap()).collect()
    }
    /// Whether the response of a signature lies near the summed nonce of a free attempt.
    fn answered_is_free(&self, sig: &[u8]) -> bool {
        let (mut z, mut hint) = ([[0; 256]; 5], [[false; 256]; 6]);
        assert!(mldsa::encode::sig_decode(mldsa::Set::MlDsa65, sig, &mut z, &mut hint));
        let groups: &[(usize, usize)] =
            if self.ks.len() == 3 { &[(0, 0), (0, 1), (1, 0)] } else { &[(0, 0), (2, 0)] };
        (0..self.ks[0].free()).any(|at| {
            let y = |i: usize| {
                groups.iter().map(|&(p, g)| self.ks[p].free[at].drawn[g].y.one()[0][i]).sum::<i32>()
            };
            (0..256).all(|i| (mldsa::ring::centre(z[0][i]) - y(i)).abs() < 2000)
        })
    }
    /// Signs, and gives the signature with the rounds.
    pub fn sign(&mut self, plan: Plan, msg: &[u8]) -> (Vec<u8>, usize) {
        let (three, mut rounds) = (self.c.group().form() == Form::Three, 0);
        loop {
            if self.c.free() < plan.places {
                self.stock(32);
            }
            let (mut s, ask) = self.c.list(&self.pool, self.set, plan, b"", msg).unwrap();
            let set = self.set;
            let mut r: Vec<_> = self.ks.iter_mut().map(|k| k.approve(&ask, set, b"", msg).unwrap()).collect();
            loop {
                rounds += 1;
                (s, r) = match s.step(&mut self.c, &r).unwrap() {
                    Next::Test(s, x) => (s, self.each(&x, if three { Keeper::score } else { Keeper::flags })),
                    Next::Call(s, x) => {
                        (s, self.each(&x, if three { Keeper::release } else { Keeper::call }))
                    }
                    Next::Spent(name) => break self.ks.iter_mut().for_each(|k| k.close(&name)),
                    Next::Released(sig, x) => {
                        for (k, x) in self.ks.iter_mut().zip(&x) {
                            if three { k.reclaim(x).unwrap() } else { drop(k.call(x).unwrap()) }
                        }
                        assert!(self.ks.iter().all(|k| k.free() == self.c.free()));
                        match sig {
                            Some(sig) => {
                                assert!(!self.answered_is_free(&sig));
                                return (sig, rounds);
                            }
                            None => break,
                        }
                    }
                };
            }
        }
    }
}

fn signs(form: Form, row: u8, n: usize, set: Parties, plan: Plan) {
    let (mut w, mut rounds) = (World::new(form, row, n, set, "signs"), 0);
    for m in 0..20u8 {
        let (sig, r) = w.sign(plan, &[m]);
        harness::stock::assert_verifies(w.c.group().public_key(), b"", &[m], &sig);
        rounds += r;
    }
    let spent = 4096 - w.c.left(&w.pool).unwrap().0 - w.c.free();
    println!("row {row}: {rounds} rounds and {spent} attempts for 20 signatures");
}

#[test]
fn two_pairs_sign() {
    for row in 13..17 {
        signs(Form::Pairs, row, 4, 15, Plan { places: 16, first: 5, later: 3, slots: 0 });
        signs(Form::Slots, row, 5, 0b11011, Plan { places: 7, first: 1, later: 1, slots: 3 });
    }
}

#[test]
fn three_sign() {
    for (row, n, set) in [(1, 3, 7), (3, 5, 0b10110), (4, 3, 7), (7, 3, 7), (11, 4, 0b1101)] {
        signs(Form::Three, row, n, set, Plan { places: 24, first: 6, later: 4, slots: 0 });
    }
}

#[test]
fn places_with_no_pick_are_skipped_and_the_called_place_is_spent() {
    let plan = |slots| Plan { places: 12, first: 4, later: 3, slots };
    for (form, row, n, slots) in [(Form::Three, 1, 3, 0), (Form::Pairs, 13, 4, 0), (Form::Slots, 14, 4, 3)] {
        crate::switch::without(crate::switch::Rule::Picks, || signs(form, row, n, (1 << n) - 1, plan(slots)));
    }
}
