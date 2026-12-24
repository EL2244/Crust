//! The checks of what tables 10 to 13 mean, each with controls that must fail.
mod common;
use aggregate_reference::constants::{Inner, inner};
use aggregate_reference::meaning::{
    EMPTY, check_omega, check_program, entries, omega_expected, row_part, wirings,
};
use aggregate_reference::tables::{Template, Term, TermList, parse};
use aggregate_reference::words_of;
use common::{small_files, term_list};

/// The row of CK that states each of the four checks.
const ROWS: [usize; 4] = [3, 0, 1, 2];

/// The data of one class.
struct Class {
    ip: Inner,
    terms: TermList,
    kw: [Vec<u64>; 2],
    clear_at: Vec<u64>,
}

impl Class {
    /// A class, on the term list of one of its systems.
    fn of(nu: u32, system: u8) -> Class {
        let [kw0, kw1, clear_at] = small_files(nu).map(|f| words_of(&f));
        Class { ip: inner(nu).unwrap(), terms: parse(&term_list(system)).unwrap(), kw: [kw0, kw1], clear_at }
    }
    /// The smallest class.
    fn smallest() -> Class {
        Class::of(8, 16)
    }
    /// The check of the program, with more counts of slots.
    fn check(&self, more: &[usize]) -> Result<[usize; 4], String> {
        check_program(&self.terms, &self.ip, [&self.kw[0], &self.kw[1]], &self.clear_at, b"meaning", more)
    }
    /// Requires a refusal that gives this reason.
    fn refused(&self, more: &[usize], why: &str) {
        let got = self.check(more);
        assert!(got.as_ref().is_err_and(|e| e.contains(why)), "wanted {why}, got {got:?}");
    }
    /// Adds the entry 1 at (R, C) of a wiring, in the form of the stack.
    fn plant(&mut self, tab: usize, r: u64, c: u64) {
        let row = (r & 15) | ((r >> 6) << 5);
        let entry = (((r >> 4) & 3) as usize, (row & 31) as usize, (c & 63) as usize, 0);
        self.terms.templates.push(Template { rb: 5, entries: vec![entry] });
        let template = self.terms.templates.len() - 1;
        self.terms.terms.push(Term {
            tab,
            template,
            r0: row >> 5,
            sr: 0,
            c0: c >> 6,
            sc: 0,
            len: 1,
            coef: 0,
        });
    }
    /// Adds one entry at a stack row below 32, with the value of this index.
    fn plant_raw(&mut self, tab: usize, row: usize, value: usize) {
        self.plant(tab, 0, 0);
        self.terms.templates.last_mut().unwrap().entries[0] = (0, row, 0, value);
    }
    /// Adds a slot to a cell: ONE times the low limb of the draw tf[0] (item 2 nu + 1), which is not zero.
    fn add_to_cell(&mut self, cell: u64) {
        let (w, lm, one) = (wirings(&self.terms, &self.ip).unwrap(), self.ip.lm, self.ip.mult);
        let slot = (16 * cell..16 * cell + 16).find(|&j| w.beta[j as usize] == EMPTY).unwrap();
        self.plant(
            11,
            slot,
            ((one >> lm) & 7) | ((one & ((1 << lm) - 1)) << 3) | ((one >> (lm + 3)) << (lm + 3)),
        );
        self.plant(12, slot, self.half_word(3, 0, 2 * self.clear_at[2 * 8 + 1]));
    }
    /// Writes gamma again, with each (row of MC, position) moved to another column or left out.
    fn rewrite_gamma(&mut self, f: impl Fn(u64, u64) -> Option<u64>) {
        let (old, mc) = (entries(&self.terms, 10), self.ip.mc.1);
        self.terms.terms.retain(|t| t.tab != 10);
        for (row, c, sel, _) in old {
            if let Some(to) = f(c & ((1 << mc) - 1), c >> mc) {
                self.plant(10, row_part(row, sel).unwrap(), to);
            }
        }
    }
    /// The first row of CK, counted within MC.
    fn ck(&self) -> u64 {
        self.ip.ck.0 - self.ip.mc.0
    }
    /// Adds to the first row of CK a new cell with one slot, which has a base, an exponent or both.
    fn plant_cell(&mut self, beta: Option<u64>, alpha: Option<u64>) {
        let (w, lm) = (wirings(&self.terms, &self.ip).unwrap(), self.ip.lm);
        let cell = (1u64 << self.ip.lc) - 1;
        let position = (0..32).find(|i| w.gamma[(32 * self.ck() + i) as usize] == EMPTY).unwrap();
        assert!(
            !w.gamma.contains(&(cell as u32)) && w.beta[16 * cell as usize..].iter().all(|&b| b == EMPTY)
        );
        self.plant(10, cell, self.ck() + (position << self.ip.mc.1));
        if let Some(b) = beta {
            self.plant(
                11,
                16 * cell,
                ((b >> lm) & 7) | ((b & ((1 << lm) - 1)) << 3) | ((b >> (lm + 3)) << (lm + 3)),
            );
        }
        if let Some(a) = alpha {
            self.plant(12, 16 * cell, a);
        }
    }
    /// The number of half-word i of an entry of region g of O3.
    fn half_word(&self, g: u64, entry: u64, i: u64) -> u64 {
        16 * ((g << self.ip.le) + entry) + i
    }
}

#[test]
fn omega_is_the_table_of_factors() {
    let want = omega_expected();
    assert_eq!(want.len(), 502);
    // (0, 0) of lo_0; (121, 5) of segment 7 at position 24; (251, 13) of segment 5's N list; bit 22 of LK's last row.
    for place in [(0, 0), (24 + 32 * 7, 121), (13 + 32 * 21, 251), (22 + 32 * 43, 214 + 256)] {
        assert!(want.contains(&place), "{place:?}");
    }
    assert!(!want.contains(&(5 + 32 * 7, 121)));
    let mut c = Class::smallest();
    assert_eq!(check_omega(&c.terms), Ok(502));
    let at = c.terms.terms.iter().position(|t| t.tab == 13).unwrap();
    c.terms.terms[at].c0 ^= 1;
    assert!(check_omega(&c.terms).is_err());
}

#[test]
fn the_wirings_state_section_5_at_every_count() {
    let every: Vec<usize> = (65..=256).collect();
    let mut c = Class::smallest();
    assert_eq!(c.check(&every), Ok(ROWS));
    // Bits 1 and 2 of s change places, which the counts 65 and 256 do not show.
    c.clear_at.swap(7, 6);
    c.refused(&every, "half 0");
    Class::smallest().refused(&[64], "used slots");
    Class::smallest().refused(&[257], "used slots");
}

#[test]
fn entries_of_ck_cannot_leave() {
    let mc = inner(8).unwrap().mc.1;
    let with = |f: &dyn Fn(u64, u64, bool) -> Option<u64>| {
        let mut c = Class::smallest();
        let ck = c.ck();
        c.rewrite_gamma(|row, i| f(row, i, (ck..ck + 4).contains(&row)));
        c
    };
    assert_eq!(with(&|row, i, _| Some(row + (i << mc))).check(&[]), Ok(ROWS), "the twin: gamma as it was");
    // Column (row - 1, position + 32) has the index 32 row + position too, but no claim weighs it.
    with(&|row, i, ck| Some(if ck { row - 1 + ((i + 32) << mc) } else { row + (i << mc) }))
        .refused(&[], "past its claim");
    with(&|row, i, ck| if ck && i == 0 { None } else { Some(row + (i << mc)) }).refused(&[], "no row of CK");
}

#[test]
fn a_cell_cannot_read_what_the_prover_chooses() {
    let c = Class::smallest();
    let (ip, one) = (&c.ip, c.ip.mult);
    let clear = |word: u64, upper: u64| c.half_word(3, 0, 2 * word + upper);
    // Word 1 of a bit of s is zero, so a cell on it adds nothing. Item 2 nu + 2 is quot[0].
    let (zero, quot) = (clear(c.clear_at[0] + 1, 0), c.clear_at[2 * 8 + 2]);
    let with = |beta, alpha| {
        let mut c = Class::smallest();
        c.plant_cell(beta, alpha);
        c
    };
    assert_eq!(with(Some(one), Some(zero)).check(&[]), Ok(ROWS), "the twin: a cell of value zero");
    let cases = [
        (Some(1 << ip.lr), Some(zero), "an Rk"),
        (Some((1 << ip.lr) + 5), Some(zero), "an Rk"),
        (Some((1 << ip.lv) - 1), Some(zero), "the padding"),
        (Some(1 << ip.lv), Some(zero), "past its claim"),
        (Some(one), Some(c.half_word(1, 5, 0)), "is no limb"),
        (Some(one), Some(c.half_word(0, 5, 9)), "is no limb"),
        (Some(one), Some(c.half_word(2, 5, 9)), "is no limb"),
        (Some(one), Some(c.half_word(2, 1 << ip.nu, 0)), "is no limb"),
        (Some(one), Some(clear(ip.nclear as u64, 0)), "is no limb"),
        (Some(one), Some(clear(quot + 4, 1)), "no row of CK states check 2"),
        (Some(one), Some(c.half_word(4, 0, 0)), "past its claim"),
        (Some(one), Some(c.half_word(0, ip.ck.0, 0)), "cycle"),
        (Some(ip.ck.0 + 3), Some(c.half_word(0, ip.ck.0 + 3, 0)), "has degree"),
        (Some(one), None, "alone"),
        (None, Some(zero), "alone"),
    ];
    for (beta, alpha, why) in cases {
        with(beta, alpha).refused(&[], why);
    }
    let mut past = Class::smallest();
    past.plant(10, 1 << ip.lc, c.ck() + (31 << ip.mc.1));
    past.refused(&[], "past its claim");
}

#[test]
fn entries_of_another_form_are_refused() {
    let with = |f: &dyn Fn(&mut Class)| {
        let mut c = Class::smallest();
        f(&mut c);
        c
    };
    for tab in 10..13 {
        with(&|c| c.plant_raw(tab, 16, 0)).refused(&[], "bit 4");
        with(&|c| c.plant_raw(tab, 0, 1)).refused(&[], "other than 1");
    }
    assert!(check_omega(&with(&|c| c.plant_raw(13, 16, 0)).terms).is_err_and(|e| e.contains("bit 4")));
    assert!(check_omega(&with(&|c| c.plant_raw(13, 0, 1)).terms).is_err_and(|e| e.contains("other than 1")));
    with(&|c| c.plant(10, 5, c.ck())).refused(&[], "second entry");
    // At this size ONE is the first row of MC.
    with(&|c| c.plant(10, 5, 0)).refused(&[], "link row or ONE");
    with(&|c| c.add_to_cell(c.ip.wec + 4 * 200 + 1)).refused(&[], "WE or WK");
    with(&|c| c.add_to_cell(c.ip.wkc.unwrap() + 7)).check(&[]).unwrap_err();
}

#[test]
fn constants_and_offsets_are_read() {
    let with = |f: &dyn Fn(&mut Class)| {
        let mut c = Class::smallest();
        f(&mut c);
        c
    };
    assert_eq!(with(&|_| ()).check(&[]), Ok(ROWS));
    with(&|c| c.kw[0][81] ^= 8).refused(&[], "half 0");
    with(&|c| c.kw[1][81] ^= 8).refused(&[], "half 1");
    with(&|c| c.clear_at.swap(18, 19)).refused(&[], "no row of CK states check 1");
    with(&|c| c.clear_at[19] = c.clear_at[18] + 4).refused(&[], "meet others");
    with(&|c| c.clear_at[19] = u64::MAX).refused(&[], "leave CLEAR");
    with(&|c| c.kw[0][0] = u64::MAX).refused(&[], "leave CLEAR");
    with(&|c| c.clear_at.truncate(395)).refused(&[], "offsets");
    assert_eq!(with(&|c| c.ip.nclear = 1 << 14).check(&[]), Ok(ROWS));
    with(&|c| c.ip.nclear = (1 << 14) + 1).refused(&[], "R8 reads");
    let end = inner(8).unwrap().nclear as u64;
    with(&|c| c.kw[1][0] = end).refused(&[], "leave CLEAR");
    with(&|c| c.clear_at[19] = end - 4).refused(&[], "CLEAR");
    with(&|c| c.ip = inner(10).unwrap()).check(&[]).unwrap_err();
}

#[test]
fn every_term_list() {
    for (nu, system) in [(8, 16), (8, 20), (10, 24), (10, 28), (12, 48), (12, 52)] {
        let mut c = Class::of(nu, system);
        assert_eq!((check_omega(&c.terms), c.check(&[])), (Ok(502), Ok(ROWS)), "system {system}");
        c.kw[0][81] ^= 8;
        c.refused(&[], "half 0");
    }
}

/// All counts of slots on all six term lists, in eight trials each.
#[test]
#[ignore = "takes about 1.5 hours of one core"]
fn all_lists_state_section_5_at_every_count() {
    let threads = std::thread::available_parallelism().unwrap().get();
    for (nu, system) in [(8, 16), (8, 20), (10, 24), (10, 28), (12, 48), (12, 52)] {
        let c = &Class::of(nu, system);
        let part = |k: usize| {
            let own: Vec<usize> = (65..=1 << nu).skip(k).step_by(threads).collect();
            let trial = |seed: [u8; 2]| {
                check_program(&c.terms, &c.ip, [&c.kw[0], &c.kw[1]], &c.clear_at, &seed, &own).is_ok()
            };
            (0..8).all(|trial_number| trial([trial_number, k as u8]))
        };
        let all = std::thread::scope(|s| {
            let parts: Vec<_> = (0..threads).map(|k| s.spawn(move || part(k))).collect();
            parts.into_iter().all(|p| p.join().unwrap())
        });
        assert!(all, "system {system}")
    }
}
