//! A class of the inner proof and its pinned data (aggregate-inner-proof.md, sections 1, 4 and 9): par, the
//! slot circuit with the opening's first group, the shape and wirings of the arithmetic table, the offsets of
//! the clear items and the constants, and group 1. The builder records the ring check's program, checks the
//! table's wirings, and refuses a class whose rounds miss the target.

use super::arithmetic;
use super::arithmetic::TableLayout;
use super::key_table::KeyTableParams;
use super::recorder::Rec;
use super::ring_check;
use super::ring_check::Clear;
use super::ring_check::Kind;
use crate::boolean::opening;
use crate::boolean::rounds::Prepared;
use crate::boolean::setup::Config;
use crate::boolean::setup::Setup;
use crate::boolean::slot;
use crate::boolean::slot::Layout;
use crate::boolean::slot::SlotOptions;
use crate::lattice::fq::DF;
use crate::lattice::fq::FW;
use crate::outer::exponent;
use crate::outer::exponent::R_CLEAR;
use crate::outer::exponent::R_EHAT;
use crate::outer::exponent::XTab;
use crate::outer::hash::NO_SALT;
use crate::outer::hash::Salt;
use crate::outer::hash::dom;
use crate::outer::hash::hash;

/// The target of the opening's rounds, that of every round.
pub(crate) const OPEN_BITS: f64 = super::key_table::BASE_TARGET;
/// The first word of the statement, before its flags (aggregate-inner-proof.md, section 4).
pub(crate) const MODE: u64 = 3;
/// The flag of the statement of an inner proof on unregistered slots.
pub(crate) const ANY_FLAG: u64 = 1 << 18;
/// The version byte of the two-layer form of this build.
pub(crate) const VERSION_TWO_LAYER: u64 = super::digest::shape::VERSION;
/// The version byte of the form for unregistered keys.
pub(crate) const VERSION_ANY: u64 = 0x79;
/// The long columns of O2: 24 planes of each of the 9 coordinates, 16 planes a column.
pub(crate) const FOLD_COLS: usize = (24 * DF).div_ceil(16);
/// One class of the inner proof.
pub struct InnerSystem {
    /// par.
    pub p: KeyTableParams,
    /// The slot circuit, its public words, vk, the opening's groups and its schedule.
    pub setup: Setup,
    /// Where the slot circuit keeps its words.
    pub layout: Layout,
    /// M', as set_message set it.
    pub mprime: Vec<u8>,
    /// The arithmetic table without words: its blocks and the wirings gamma, beta and alpha
    /// (aggregate-inner-proof.md, section 6).
    pub shape: XTab,
    /// The place of each row of the table, by the order in which the program made it. The prover reads it.
    pub pos: Vec<usize>,
    /// The columns of O3.
    pub lay: TableLayout,
    /// The columns of O3 that the prover commits, as indices into lay.cols, in order.
    pub kept: Vec<usize>,
    /// clear_at: the offset of each clear item in CLEAR.
    pub clear_at: Vec<usize>,
    /// Kw of each half: the offset and word of each constant after the clear items.
    pub konsts: [Vec<(usize, u64)>; 2],
    /// All that vk names but the version byte.
    pub named: Vec<u64>,
    /// The salt of the prover's transcript on registered keys. A verifier takes its salt from its caller.
    pub salt: Salt,
}
/// The clear items of one half with all words zero (aggregate-inner-proof.md, section 5). An opened row has
/// the length of half 0's values.
pub(crate) fn clear_shape(p: &KeyTableParams) -> Clear {
    let (n, mut v) = (p.log_keys, vec![]);
    let row = p.half_cols(0) / 2;
    let mut put = |k: Kind, count: usize| {
        let len = match k {
            Kind::Chal => DF,
            Kind::Opened => row,
            _ => FW,
        };
        v.extend((0..count).map(|_| (k, vec![0u64; len])))
    };
    put(Kind::Stmt, n + 1);
    put(Kind::Chal, 1 + n);
    put(Kind::Read, 256);
    put(Kind::Chal, 1);
    for _ in 0..n {
        put(Kind::Read, 3);
        put(Kind::Chal, 1)
    }
    put(Kind::Read, p.vals());
    put(Kind::Chal, 2);
    put(Kind::Opened, p.queries);
    for _ in 0..ring_check::HB + n {
        put(Kind::Read, 2);
        put(Kind::Chal, 1)
    }
    put(Kind::Read, 2);
    Clear { items: v }
}
impl InnerSystem {
    /// Panics if vk reads as the first word of a middle proof's transcript. A tree runs both under one salt:
    /// the wrap runs this class's transcript, and the join and the outer circuit run a middle proof's.
    fn assert_vk_apart(&self) {
        assert!(
            self.setup.vk[0] & 0xffff_0000_ffff_0000 != 0,
            "vk reads as the first word of a middle proof's transcript"
        );
    }
    /// The statement's first words: MODE with its flags, then par.
    pub fn stmt_prefix(&self) -> Vec<u64> {
        let mode = MODE | super::digest::DIGEST_FLAG | if self.p.keyless { ANY_FLAG } else { 0 };
        [&[mode][..], &self.p.words()].concat()
    }
    /// The digest words that stand first in a proof.
    pub fn digest_words(&self) -> usize {
        16 * super::digest::blocks().count()
    }
    /// The opening's settings of a pinned class, and group 1's log2 inverse rate.
    fn config_of(pin: &super::pins::InnerPin) -> (Config, usize) {
        let cfg = Config { bits: OPEN_BITS, ..Config::new(pin.rates[0], pin.log_row, pin.schedule) };
        (cfg, pin.rates[1])
    }
    /// Sets M' and the public words W = words(M') of the message table.
    pub fn set_message(&mut self, mprime: &[u8]) {
        self.setup.prep.set_public(&slot::select_words(mprime));
        self.mprime = mprime.to_vec();
    }
    /// Clears M' and W, for inner proofs whose slots each have a message of their own.
    pub fn set_each(&mut self) {
        self.setup.prep.set_public(&vec![0; self.setup.prep.public.len()]);
        self.mprime.clear();
    }
    /// Sets the salt of the list for which the next proofs on registered keys are made.
    pub fn set_salt(&mut self, salt: &Salt) {
        self.salt = *salt
    }
    /// The pinned class of 2^n registered keys.
    pub fn registered(n: usize) -> Self {
        let (c, layout) = slot::slot_circuit_with(&[], &SlotOptions::with_tr(28 << 8));
        let pin = super::pins::registered(n);
        Self::build_on(pin.par(), pin, Prepared::with_public(c, layout.public_lanes()), layout)
    }
    /// The pinned class of 2^n unregistered slots, over the pair table.
    #[cfg(not(feature = "module"))]
    pub fn any(n: usize) -> Self {
        let (pin, slot) = (super::pins::any(n), crate::boolean::wide::Wide::build());
        let layout = slot.sig_layout.clone();
        Self::build_on(pin.par().with_pairs_alone(), pin, Prepared::of_wide(slot), layout)
    }
    /// The class, if every round line reaches the target and the opening its bits. Panics otherwise.
    fn checked(self) -> Self {
        let (b, o) =
            (super::errors::min(&self), self.setup.params.security_bits(crate::boolean::setup::MAX_CLAIMS));
        assert!(
            b >= super::key_table::BASE_TARGET && o >= self.setup.cfg.bits,
            "the inner proof's parameters give {b} bits, its opening {o}"
        );
        self
    }
    /// The class of par and this pin on a slot circuit. The slot is wide exactly if the table holds no key.
    fn build_on(p: KeyTableParams, pin: &super::pins::InnerPin, prep: Prepared, layout: Layout) -> Self {
        let (cfg, side_rate) = Self::config_of(pin);
        let (n, keyless) = (p.log_keys, p.keyless);
        assert!(p.valid() && cfg.level == p.level && keyless == prep.wide.is_some());
        let zero = clear_shape(&p);
        let (words, clear_at) = super::recorder::clear_layout(&zero.items);
        let mut rec = Rec::new(words.len());
        ring_check::equations(&mut rec, &zero, &p);
        rec.check_link_classes().unwrap();
        let (shape, pos) = rec.plan();
        super::recorder::check_layout(&shape).unwrap();
        let checks = shape.class.iter().filter(|c| **c == exponent::Class::Check).count();
        assert_eq!(checks, 4, "the ring check has four checks");
        let konsts = [0, 1].map(|h| rec.konsts(h));
        // The first link rows of the classes LS, LK and LA.
        let first = [0, ring_check::SEGMENTS, ring_check::SEGMENTS + DF].map(|m| 64 * m as u32);
        assert!(
            shape.we.1 == n + 2
                && shape.wk.1 == n
                && shape.lk == 11 + keyless as usize
                && shape.nkeys == if keyless { 0 } else { 1 << n }
                && shape.link_at.iter().all(|x| x.2 == first[x.0 as usize] + x.1),
            "the row table's blocks are not those of the class"
        );
        // Each half's columns in group 1 have 2^m1 rows, so that its rows over both halves number 2^(m1 + 1).
        // A column of O2 holds 2^(m1 - n) planes.
        let m1 = if keyless {
            n + ring_check::keyless_planes(n).ilog2() as usize
        } else {
            (n + 4).min(shape.le) - 1
        };
        assert!(n <= m1 && m1 <= shape.le && shape.le <= m1 + 3);
        let (c2_room, c2_cols) = if keyless {
            (256 >> (m1 - n), (24 * DF).div_ceil(1 << (m1 - n)))
        } else {
            (256 >> (m1 - n), FOLD_COLS << (n + 4 - m1))
        };
        let lay = TableLayout::new(shape.le, m1);
        let kept: Vec<usize> = (0..lay.cols.len())
            .filter(|j| {
                let (r, _, h) = lay.cols[*j];
                let at = h << lay.hc;
                match r {
                    R_EHAT => at < shape.nkeys,
                    R_CLEAR => at * exponent::TW < shape.nclear,
                    _ => at < shape.rows(),
                }
            })
            .collect();
        let h1 = kept.len().max(c2_room).next_power_of_two();
        let g = opening::Group {
            kappa: h1.ilog2() as usize + 1,
            log_msg: m1 + 1,
            log_inv_rate: side_rate,
            queries: 0,
            level: cfg.level,
            oracles: vec![(0..c2_cols).collect(), (h1..h1 + kept.len()).collect()],
        };
        let setup = Setup::with_second_group(prep, n, cfg, g);
        let mut s = Self {
            p,
            setup,
            layout,
            mprime: vec![],
            shape,
            pos,
            lay,
            kept,
            clear_at,
            konsts,
            named: vec![],
            salt: NO_SALT,
        };
        if let Err(e) = s.check_wirings(&s.shape) {
            panic!("the arithmetic table breaks its template: {e}")
        }
        s.named = s.names();
        s.for_version(if keyless { VERSION_ANY } else { VERSION_TWO_LAYER }).checked()
    }
    /// Runs template_check on t in this class's layout, with the half-words of CLEAR that hold a limb.
    pub(crate) fn check_wirings(&self, t: &XTab) -> Result<(), String> {
        let mut limbs = vec![false; 2 * t.nclear];
        for ((kind, words), at) in clear_shape(&self.p).items.iter().zip(&self.clear_at) {
            // A value of five words has nine limbs, and so has a constant.
            let value = matches!(kind, Kind::Read | Kind::Stmt);
            limbs[2 * at..][..if value { DF } else { 2 * words.len() }].fill(true)
        }
        self.konsts[0].chunks(FW).for_each(|k| limbs[2 * k[0].0..][..DF].fill(true));
        arithmetic::template_check(t, &self.lay, &self.kept, &limbs)
    }
    /// What fixes a class: the statement's first words, the slot's key (the slot circuit and the opening's
    /// parameters) from vk, the numbers of the arithmetic table, and each list by its length and the digests
    /// of its pieces. KB and the bits of the nonces before the draws are not among them: they are constants of
    /// the code, which an outer system's key pins through its matrices. It runs before for_version, which
    /// replaces vk.
    fn names(&self) -> Vec<u64> {
        use rayon::prelude::*;
        let t = &self.shape;
        let mut w = [&self.stmt_prefix()[..], &self.setup.vk].concat();
        if let Some(x) = &self.setup.prep.wide {
            w.extend(
                [&x.sig, &x.block].into_iter().flat_map(|c| crate::boolean::rounds::circuit_digest(c, &[])),
            );
            w.extend(super::key_table::table_salt())
        }
        let numbers = [
            t.lr, t.lm, t.mult, t.lc, t.l3, t.le, t.kp, t.ehat, t.clear, t.nclear, t.nkeys, t.lk, t.wec,
            t.wkc, t.wac, t.one,
        ];
        let blocks = [t.we, t.wk, t.ck, t.mc, t.wa].into_iter().flat_map(|b| [b.0, b.1]);
        w.extend(numbers.into_iter().chain(blocks).chain([self.layout.plane_base]).map(|x| x as u64));
        let wide = |v: &[u32]| v.iter().map(|&x| u64::from(x)).collect::<Vec<_>>();
        let flat = |v: &[(usize, u64)]| v.iter().flat_map(|x| [x.0 as u64, x.1]).collect::<Vec<_>>();
        let omega = super::link::wiring_of(super::link::Form::of(t));
        let lists = [
            wide(&t.gamma),
            wide(&t.beta),
            wide(&t.alpha),
            omega.iter().flat_map(|x| [x.0, x.1, x.2].map(|y| y as u64)).collect(),
            t.link_at.iter().flat_map(|x| [x.0.into(), x.1.into(), x.2.into()]).collect(),
            flat(&self.konsts[0]),
            flat(&self.konsts[1]),
            self.clear_at.iter().map(|&x| x as u64).collect(),
            self.kept.iter().map(|&x| x as u64).collect(),
        ];
        for l in &lists {
            w.push(l.len() as u64);
            w.extend(l.par_chunks(1 << 16).flat_map_iter(|x| hash(x, dom::INNER_KEY, 0)).collect::<Vec<_>>())
        }
        w
    }
    /// The class under the key of a version byte: vk hashes the byte with all that the class names.
    pub fn for_version(mut self, form: u64) -> Self {
        self.setup.vk = hash(&[&[form][..], &self.named].concat(), dom::INNER_KEY, 0);
        self.assert_vk_apart();
        self
    }
    /// The zero words after a statement of len words, in a transcript that absorbs this many public words
    /// first, so that the digest words start a call of the transcript.
    pub fn pad(&self, public: usize, len: usize) -> usize {
        (16 - (self.setup.vk.len() + public + 1 + len) % 16) % 16
    }
    /// (MODE, par): the words between nu and com in a shard's descriptor.
    pub fn prefix(&self) -> Vec<u64> {
        [&[MODE][..], &self.p.words()].concat()
    }
    /// The bitmap of these offsets, 2^nu / 64 words.
    pub fn bitmap(&self, signers: &[usize]) -> Vec<u64> {
        let mut b = vec![0u64; (1usize << self.p.log_keys) / 64];
        for k in signers {
            b[k / 64] |= 1 << (k % 64)
        }
        b
    }
    /// kappa_1 - 1: the column variables of one oracle of group 1.
    pub fn half(&self) -> usize {
        self.setup.params.groups[1].kappa - 1
    }
    /// m1 - nu: the bits of the plane among group 1's row variables.
    pub fn pi_rows(&self) -> usize {
        self.lay.hc - self.p.log_keys
    }
}
