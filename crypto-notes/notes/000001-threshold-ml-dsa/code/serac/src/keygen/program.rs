//! The program of key generation.
use super::compare::Tree;
use crate::Abort;
use crate::deposits::GAMMA;
use crate::key;
use crate::key::WORDS;
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::profile::Profile;
use nunatak_cores::key::SLOTS;
use seed_engine::Set;
use seed_engine::keys::Terms;
use seed_engine::prime::P;
use seed_engine::program::Family;
use seed_engine::program::Form;
use seed_engine::program::Parties;
use seed_engine::program::Plan;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Ring;
use seed_engine::program::Wire;
use seed_engine::roots::SPARES;

/// The digits of a mask and of its top, the candidates for the tops, and all bits.
pub const DIGITS: usize = 49;
pub const TOP_DIGITS: usize = 9;
pub const CANDIDATES: usize = 12;
pub const BITS: usize = TOP_DIGITS * CANDIDATES + 2 * (DIGITS - TOP_DIGITS);
/// The bound on a top. A mask must lie under P, and cover nearly all of it.
pub const TOP: u64 = 329;
const _: () = assert!(P >> (DIGITS - TOP_DIGITS) == TOP);

/// The rounds after whose replies a party works. The two trees take four and six rounds.
pub mod after {
    pub const JOIN: usize = 0;
    pub const SQUARES: usize = 1;
    pub const CUBES: usize = 2;
    pub const MOVE: usize = 3;
    pub const CANDIDATES: usize = SQUARES + 4;
    pub const UNDER: usize = CANDIDATES + 1;
    pub const SUMS: usize = UNDER + 1;
    pub const MASKS: usize = SUMS + 6;
    pub const TEST: usize = MASKS + 1;
    pub const RHO: usize = TEST + 1;
}

/// A run of residues, their kept squares and their opened cubes.
pub type Trits = (Wire, Wire, Public);

/// A program whose places take their panels in turn.
pub struct Turns {
    program: Program,
    n: usize,
    f: usize,
    places: usize,
}

impl Turns {
    /// The next panel: 2f + 1 holders for products and else f + 1, in a cycle from the number of the place on.
    fn panel(&mut self, form: &Form) -> Set {
        let (wide, first) = (!form.products.is_empty() || form.star.is_some(), self.places % self.n);
        let low: u64 = ((1 << ((1 + wide as usize) * self.f + 1)) - 1) << first;
        self.places += 1;
        ((low | low >> self.n) & ((1 << self.n) - 1)) as Set
    }

    /// A given wire modulo P.
    pub fn given(&mut self, count: usize, ready: usize) -> Wire {
        self.program.given(Ring::P, count, ready, 0)
    }

    pub fn keep(&mut self, form: Form, after: usize) -> Wire {
        let panel = self.panel(&form);
        self.program.keep(form, panel, after)
    }

    fn open(&mut self, form: Form, after: usize) -> Public {
        let panel = self.panel(&form);
        self.program.open(form, panel, after)
    }

    /// The lanes of run k among n runs of count lanes.
    fn run(&self, count: usize, k: usize) -> usize {
        (k + 1) * count / self.n - k * count / self.n
    }

    fn trits(&mut self, ring: Ring, count: usize) -> Vec<Trits> {
        let (mut kept, mut out) = (Vec::new(), Vec::new());
        for k in 0..self.n {
            let a = self.program.source(Family::All, ring, self.run(count + SPARES, k));
            kept.push((a, self.keep(Form::product(a, a, None), 0)));
        }
        for k in 0..self.n {
            out.push((kept[k].0, kept[k].1, self.open(Form::product(kept[k].0, kept[k].1, None), 0)));
        }
        out
    }

    fn shown(&mut self, ring: Ring, count: usize, ready: usize) -> (Wire, Public) {
        let given = self.program.given(ring, count, ready, 0);
        (given, self.open(Form::linear(given), 0))
    }

    fn runs(&mut self, ring: Ring, count: usize, ready: usize) -> Vec<(Wire, Public)> {
        let mut out = Vec::new();
        for k in 0..self.n {
            out.push(self.shown(ring, self.run(count, k), ready));
        }
        out
    }

    /// K_v and K'_v for count holders.
    fn tags(&mut self, count: usize) -> Vec<(Wire, Wire)> {
        let mut out = Vec::new();
        for v in 0..count {
            let over_f = self.program.source(Family::Known(v, 0), Ring::F, SLOTS);
            out.push((over_f, self.program.source(Family::Known(v, 0), Ring::K, WORDS)));
        }
        out
    }

    /// The factor and all sigma_v, if there are tag keys.
    fn sigmas(&mut self, tags: &[(Wire, Wire)]) -> (Option<Wire>, Vec<Wire>) {
        let mut out = Vec::new();
        if tags.is_empty() {
            return (None, out);
        }
        let x = self.program.given(Ring::F, SLOTS, after::CUBES, 0);
        for v in 0..tags.len() {
            out.push(self.keep(Form::product(tags[v].0, x, None), after::TEST));
        }
        (Some(x), out)
    }

    fn star(&mut self, x: Wire, zero: Wire) -> Wire {
        self.keep(Form { products: Vec::new(), linear: Some(zero), star: Some((x, x)) }, 0)
    }
}

/// The wires and public vectors of the program.
pub struct Layout {
    /// The trits modulo P, run by run.
    pub trits_p: Vec<Trits>,
    /// The trits modulo q, run by run.
    pub trits_q: Vec<Trits>,
    /// The residues under the bits, and their opened squares.
    pub bits: (Wire, Public),
    /// K_v and K'_v, holder by holder.
    pub tags: Vec<(Wire, Wire)>,
    /// r modulo P, modulo q and in each slot.
    pub mask: (Wire, Wire, Vec<Wire>),
    /// s_1 + r and its reply, run by run.
    pub moves: Vec<(Wire, Public)>,
    /// s_1 modulo P.
    pub s1: Wire,
    /// Zeros as the linear parts of both stars, which set their lanes.
    pub zeros: [Wire; 2],
    /// Gamma_0 to Gamma_127.
    pub gamma: Wire,
    /// Gamma_1 to Gamma_127 with zeros after them, and Y_2.
    pub squares: (Wire, Wire),
    /// The comparisons of the candidates and those of the masks.
    pub trees: [Tree; 2],
    /// Whether each candidate lies under its bound.
    pub under: (Wire, Public),
    /// D_1 and D_2.
    pub sums: (Wire, Public),
    /// b_1 and b_2.
    pub inside: [Wire; 2],
    /// Their product.
    pub passes: Public,
    /// rho.
    pub rho: Public,
    /// In the first kind (0, -16 s_2), the factor of each sigma_v.
    pub factor: Option<Wire>,
    /// sigma_v, holder by holder.
    pub sigmas: Vec<Wire>,
    /// A s_1 + s_2 and t, run by run.
    pub t: Vec<(Wire, Public)>,
}

impl Layout {
    /// The layout and the plan. Order unless the profile is a row that fits the terms.
    pub fn new(p: &Profile, terms: &Terms) -> Result<(Layout, Plan), Abort> {
        if !p.valid() || !p.fits(terms) {
            return Err(Abort::Order);
        }
        let (n, f, folds) = (terms.n, terms.f, terms.slots == 1);
        let (all, narrow) = ((1 << n) - 1, (1 << (f + 1)) - 1);
        let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow, folds };
        #[cfg(feature = "sealed")]
        let parties = p.panels(parties, all);
        let mut c = Turns { program: Program::new(terms, parties), n, f, places: 0 };
        #[cfg(feature = "sealed")]
        p.guard(&mut c.program, all);
        let (trits_p, trits_q) = (c.trits(Ring::P, 2 * NONCE), c.trits(Ring::Residue, 2 * CORE));
        let a = c.program.source(Family::All, Ring::P, BITS + SPARES);
        let (bits, tags) = ((a, c.open(Form::product(a, a, None), 0)), c.tags(key::tagged(p)));
        let (mask, moves) = (c.program.source_small(NONCE), c.runs(Ring::P, NONCE, after::CUBES));
        let zeros = [c.given(GAMMA, after::JOIN), c.given(1, after::JOIN)];
        let (s1, rest) = (c.given(NONCE, after::CUBES), c.given(256, after::MOVE));
        let (gamma, squares) = (c.star(s1, zeros[0]), (rest, c.star(rest, zeros[1])));
        let candidates = Tree::new(&mut c, CANDIDATES, TOP_DIGITS, after::SQUARES);
        let under = c.shown(Ring::P, CANDIDATES, after::CANDIDATES);
        let (sums, masks) = (c.shown(Ring::P, 2, after::UNDER), Tree::new(&mut c, 4, DIGITS, after::SUMS));
        let inside = [c.given(1, after::MASKS), c.given(1, after::MASKS)];
        let passes = c.open(Form::product(inside[0], inside[1], None), 0);
        // rho opens only after the key test.
        let drawn = c.program.source(Family::All, Ring::Bit, 256);
        let (rho, (factor, sigmas)) = (c.open(Form::linear(drawn), after::TEST), c.sigmas(&tags));
        let (t, trees) = (c.runs(Ring::Residue, CORE, after::RHO), [candidates, masks]);
        let layout = Layout {
            trits_p,
            trits_q,
            bits,
            tags,
            mask,
            moves,
            s1,
            zeros,
            gamma,
            squares,
            trees,
            under,
            sums,
            inside,
            passes,
            rho,
            factor,
            sigmas,
            t,
        };
        Ok((layout, c.program.finish()?))
    }
}
