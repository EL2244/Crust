//! The press rule as a state machine in time steps: pages, dwell, one session, early presses, double run. The host times every draw; the user reacts late, pushes again, holds and bounces.
use crate::prim::*; use crate::world::*;
const T0: u32 = 6;
/// a request is its pages (true = acceptable to the user); the last page holds the totals
#[derive(Default)] struct Dev { req: Option<usize>, page: usize, drawn: bool, done: bool, shown: u32, up: u32, down: bool, early: bool, glass: Option<(usize, usize)> }
impl World { pub fn op_press(&mut self) { let rq: Vec<Vec<bool>> = (0..4).map(|i| (0..3).map(|j| i == 0 || i == 1 && j == 2 || i == 2 && j != 1).collect()).collect(); let calm = self.r.p(15);
  let (mut d, mut hist, mut hold, mut bounce, mut rel, mut last) = (Dev::default(), Vec::<Option<(usize, usize)>>::new(), 0, 0, 0, false);
  for _ in 0..400 { let c = if calm { 0 } else { self.r.n(16) };
    // host: start, next page, skip, restart inside a session, abort
    match (d.req, c) { (None, 0..=7) => { let p = if on("press.clear") { 0 } else { d.page }; d = Dev { req: Some(if calm { 0 } else { self.r.n(4) }), page: p, up: d.up, down: d.down, early: d.early, ..Dev::default() }; }
      (Some(r), 0..=2) if !d.drawn || d.done || !on("press.pages") && d.page < 2 && c > 0 => { if d.drawn { d.page += 1; } d.drawn = true; d.done = false; d.shown = 0; if on("press.up.under") { d.up = 0; } d.glass = Some((r, d.page)); }
      (Some(_), 3) if !on("press.one") && d.done => d.req = Some(self.r.n(4)), (Some(_), 4) if self.r.p(15) => { d.req = None; d.glass = None; } _ => {} }
    // user: acts on what the glass showed 1..T0-1 steps ago
    hist.push(d.glass); let lag = 1 + self.r.n(T0 as usize - 1); if hold == 0 && hist.len() > lag && hist[hist.len() - 1 - lag].map_or(false, |g| rq[g.0][g.1]) && self.r.p(12) { last = hist[hist.len() - 1 - lag].unwrap().1 >= 2; hold = 1 + self.r.n(14); bounce = if hold > 3 && self.r.p(40) { 2 } else { 0 }; }
    let b = hold > 0 && hold != bounce; if hold > 0 { hold -= 1; } let edge = b && !d.down; let live = d.req.is_some() && d.drawn && !d.done; if edge && !live && !on("press.drop") { d.early = true; }
    // press.up implies press.begin and, given press.up.under, press.dwell. So the mutant for either of those two deletes press.up as well.
    let ok = live && (last == (d.page >= 2) || !on("press.gesture")) && (d.early || (edge || b && !on("press.begin")) && (d.shown >= T0 || !on("press.dwell")) && (d.up >= T0 || !on("press.up") || !on("press.dwell") && on("press.up.under") || !on("press.begin"))); d.down = b; d.up = if b { 0 } else { d.up + 1 }; d.shown += 1;
    if ok { d.early = false; d.done = true; if d.page >= 2 { let r = if on("press.noread") { d.req.unwrap() } else { self.r.n(4) }; let c1 = self.r.d(); let c2 = if on("press.coin") { c1 } else { self.r.d() }; let fault = !calm && self.r.p(10); let run = |c: &D, f: bool| h("sg", &[c, &[r as u8, f as u8]]);
        if run(&c1, fault) == run(&c2, false) || !on("press.twice") { rel += 1; self.ck(rq[r].iter().all(|x| *x), "press: released without an informed press"); self.ck(!fault, "press: faulted run released"); } d.req = None; d.glass = None; d.page = 0; } } }
  self.ck(!calm || rel > 0, "press: honest session never releases"); *self.st.entry("press.released".into()).or_insert(0) += rel; } }
