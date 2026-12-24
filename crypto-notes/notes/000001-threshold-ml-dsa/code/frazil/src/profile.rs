//! Profiles: the constants of a key.
use seed_engine::Set;
use seed_engine::keys::Keys;
use seed_engine::keys::Long;
use seed_engine::keys::Terms;
use seed_engine::large;
use seed_engine::program::Parties;
use seed_engine::program::Program;
use seed_engine::program::members;
use seed_engine::small::Small;

/// Places of the wide part, which faces s_1, and of the narrow part, which faces s_2.
pub const PLACES: [usize; 2] = [1280, 1536];
/// Places of both.
pub const BOTH: usize = 2816;
/// Coefficients of Gamma that are held.
pub const GAMMA: usize = 128;
/// Bits of the circle of a kit.
pub const CIRCLE: usize = 22;
/// The most positions of a list.
pub const MOST_POSITIONS: usize = 16;
/// Bytes of an encoded profile.
pub const PROFILE_BYTES: usize = 5;

/// The rounds after the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// List, Mask and Release.
    Three,
    /// List and Answer.
    Two,
}

/// The rows of constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Row {
    /// Row 3.
    Three,
    /// Row 2.
    Two,
    /// Row 2s.
    Small,
}

/// The sets that have seeds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Seeds {
    /// All sets of f holders.
    All,
    /// A covering, and any T holders sign.
    Covering,
    /// A covering, and a second family for each set of signers.
    Signers,
}

/// The constants of a key. All holders prepare.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The form.
    pub form: Form,
    /// The signers.
    pub t: usize,
    /// The holders.
    pub n: usize,
    /// The degree. On all sets it is also the bound on cheaters.
    pub f: usize,
    /// The slots of the engine.
    pub slots: usize,
    /// The sizes T_1 and T_2 of the panels of Commit.
    pub panels: [usize; 2],
    /// The digits r_w of a term of w.
    pub digits: usize,
    /// The row of constants.
    pub row: Row,
    /// The prime p' of the last table, or 0 in three rounds.
    pub last: u32,
    /// The level with its margin over the circle, in units of 2^-40.
    pub level: u64,
    /// Whether a list may start on an announcement and take its approval late.
    pub late: bool,
    /// The sets with seeds.
    pub seeds: Seeds,
    /// The bound on cheaters, which lies under the degree on a covering.
    pub cheaters: usize,
    /// With a second family, the signers that a party or coordinator serves. No encoding holds them.
    pub signers: Set,
    /// Whether the key serves the robust form, and that form alone.
    pub firm: bool,
    /// The guards of a sealed key.
    #[cfg(feature = "sealed")]
    pub guards: crate::sealed::Guards,
    /// The levers of the key, one bit for each.
    #[cfg(feature = "levers")]
    pub levers: u8,
}

impl Profile {
    /// The profile for t signers among n holders with degree f, if there is one.
    pub fn row(form: Form, t: usize, n: usize, f: usize) -> Option<Profile> {
        let three = form == Form::Three;
        let (slots, first, second, levels) = match (t, n, f) {
            (3, 3, 1) => (1, [2, 3, 11], [2, 3, 11], [392717419247, 362484245176]),
            (3, 4, 1) => (2, [2, 3, 11], [2, 3, 11], [392718184876, 362487260375]),
            (5, 5, 2) => (1, [3, 5, 12], [3, 5, 12], [392721505934, 362500339346]),
            (5, 7, 2) => (3, [3, 5, 11], [3, 5, 11], [392725564251, 362516321788]),
            (7, 10, 3) => (4, [5, 7, 11], [5, 7, 12], [392743771059, 362588023734]),
            (9, 9, 4) => (1, [6, 9, 12], [7, 9, 12], [392744544038, 362591067874]),
            (9, 13, 4) => (5, [6, 9, 12], [7, 9, 12], [392788874764, 362765650803]),
            (13, 13, 6) => (1, [9, 13, 12], [10, 13, 12], [392830835710, 362930900984]),
            (13, 19, 6) => (7, [9, 13, 12], [9, 13, 12], [393183131647, 197999901908]),
            (17, 17, 8) => (1, [12, 17, 13], [13, 17, 13], [393157982937, 364219265803]),
            (17, 25, 8) => (9, [12, 17, 12], [12, 17, 12], [395684158919, 201248897262]),
            (5, 6, 2) => (2, [3, 5, 11], [3, 5, 11], [392723536683, 362508336831]),
            (17, 19, 8) => (3, [12, 17, 12], [12, 18, 12], [393498027456, 197492799590]),
            (17, 21, 8) => (5, [12, 17, 12], [12, 19, 12], [394001436783, 198357741062]),
            (17, 23, 8) => (7, [12, 17, 12], [12, 17, 12], [394713296251, 199580824875]),
            (7, 9, 3) => (3, [4, 6, 11], [4, 6, 12], [392722368356, 362503735734]),
            (21, 25, 10) => (5, [12, 17, 12], [12, 19, 13], [393280133178, 197118418959]),
            (5, 9, 3) => (3, [6, 7, 11], [6, 7, 12], [392721505934, 362500339346]),
            (17, 25, 10) => (5, [15, 17, 12], [16, 17, 13], [393158092882, 197901294963]),
            _ => return None,
        };
        let (seeds, cheaters) = match (t, n, f) {
            (7, 9, 3) => (Seeds::Covering, 2),
            (21, 25, 10) => (Seeds::Covering, 8),
            (5, 9, 3) => (Seeds::Signers, 2),
            (17, 25, 10) => (Seeds::Signers, 8),
            _ => (Seeds::All, f),
        };
        let [a, b, digits] = if three { first } else { second };
        let (row, last) = if three {
            (Row::Three, 0)
        } else if n > 17 {
            (Row::Two, if matches!((t, n), (17, 19) | (17, 21) | (21, 25)) { 151 } else { 101 })
        } else {
            (Row::Small, 151)
        };
        Some(Profile {
            form,
            t,
            n,
            f,
            slots,
            panels: [a, b],
            digits,
            row,
            last,
            level: levels[!three as usize],
            late: false,
            seeds,
            cheaters,
            signers: 0,
            firm: false,
            #[cfg(feature = "sealed")]
            guards: crate::sealed::Guards::None,
            #[cfg(feature = "levers")]
            levers: 0,
        })
    }

    public_under! {
        "inner",
        /// The profile of the robust form among 3f + 1 holders, for f from 1 to 8.
        fn robust(f: usize) -> Option<Profile> {
            let (first, level) = match (f, Profile::row(Form::Three, 2 * (f % 9) + 1, 3 * (f % 9) + 1, f)) {
                (_, Some(p)) => (p.panels[0], p.level),
                (5, _) => (7, 392901316350),
                (7, _) => (10, 393892486559),
                _ => return None,
            };
            let (t, n, slots, digits) = (2 * f + 1, 3 * f + 1, f + 1, if f == 1 { 11 } else { 12 });
            let (form, row) = (Form::Three, Row::Three);
            let (panels, seeds) = ([first, t], Seeds::All);
            Some(Profile {
                form,
                t,
                n,
                f,
                slots,
                panels,
                digits,
                row,
                last: 0,
                level,
                late: false,
                seeds,
                cheaters: f,
                signers: 0,
                firm: true,
                #[cfg(feature = "sealed")]
                guards: crate::sealed::Guards::None,
                #[cfg(feature = "levers")]
                levers: 0,
            })
        }
    }

    /// The same with late approval, or without it.
    pub fn with_late_approval(&self, late: bool) -> Profile {
        let mut out = *self;
        out.late = late;
        out
    }

    /// Whether the profile is one of the table, with no signers or with signers that it serves. Late approval takes all
    /// seeds.
    pub fn valid(&self) -> bool {
        if self.firm {
            return Profile::robust(self.f) == Some(*self);
        }
        #[cfg(feature = "levers")]
        if self.levers != 0 {
            return crate::levers::valid(self);
        }
        #[cfg(feature = "sealed")]
        if self.sealed() {
            return crate::sealed::valid(self);
        }
        let row = Profile::row(self.form, self.t, self.n, self.f)
            == Some(Profile { signers: 0, late: false, ..*self });
        row && !(self.late && self.seeds != Seeds::All) && (self.signers == 0 || self.serves(self.signers))
    }

    /// Rounds (4 if robust) plus 16 if late and 32 or 96 if sealed, T, N, f, version plus 8 times the levers.
    #[cfg_attr(feature = "levers", doc = "The last byte holds eight times the levers more.")]
    pub fn encode(&self) -> [u8; PROFILE_BYTES] {
        if self.firm {
            return [4, self.t as u8, self.n as u8, self.f as u8, 1];
        }
        #[cfg(feature = "levers")]
        if self.levers != 0 {
            return crate::levers::encode(self);
        }
        #[cfg(feature = "sealed")]
        if self.sealed() {
            return crate::sealed::encode(self);
        }
        let form = 2 + (self.form == Form::Three) as u8 + 16 * self.late as u8;
        [form, self.t as u8, self.n as u8, self.f as u8, 1]
    }

    /// From these bytes.
    pub fn decode(b: &[u8]) -> Option<Profile> {
        #[cfg(feature = "levers")]
        if b.len() == PROFILE_BYTES && b[4] >= 8 {
            return crate::levers::decode(b);
        }
        #[cfg(feature = "sealed")]
        if b.len() == PROFILE_BYTES && b[0] >= 32 {
            return crate::sealed::decode(b);
        }
        if b.len() == PROFILE_BYTES && b[0] == 4 {
            let p = Profile::robust(b[3] as usize)?;
            return if p.encode() == b { Some(p) } else { None };
        }
        if b.len() != PROFILE_BYTES || b[0] & !17 != 2 || b[4] != 1 {
            return None;
        }
        let form = if b[0] & 1 == 1 { Form::Three } else { Form::Two };
        let row = Profile::row(form, b[1] as usize, b[2] as usize, b[3] as usize)?;
        let out = row.with_late_approval(b[0] >= 16);
        if out.valid() { Some(out) } else { None }
    }

    /// Whether a set-up has the profile's count of holders, degree and slots, and one of the first two forms of streams.
    pub fn fits(&self, terms: &Terms) -> bool {
        let form = (terms.long == Long::Aes) | (terms.long == Long::Keccak);
        // This feature adds the third form.
        #[cfg(feature = "whitened")]
        let form = form | (terms.long == Long::Whitened && self.whitens());
        form && terms.n == self.n && terms.f == self.f && terms.slots == self.slots
    }

    /// Whether it takes whitened terms, as all do but the robust form. The engine refuses sealed keys on them.
    #[cfg(feature = "whitened")]
    fn whitens(&self) -> bool {
        if self.firm {
            return false;
        }
        true
    }

    /// Whether keys lie on the family of the profile, too.
    pub fn fits_keys(&self, keys: &Keys) -> bool {
        let (family, want) = (keys.family(), crate::families::digest(self));
        self.fits(&keys.terms) && family.len() == 2 * want.len() && family[..want.len()] == want[..]
    }

    /// An empty program for keys of this profile.
    pub(crate) fn program(&self, terms: &Terms, parties: Parties) -> Program {
        let mut out = Program::new(terms, parties);
        if self.seeds != Seeds::All {
            out.on_covering();
        }
        out
    }

    /// Whether a second family serves fixed signers.
    pub fn fixed(&self) -> bool {
        self.seeds == Seeds::Signers
    }

    /// Whether these are T holders, for whom a second family may be set up.
    pub fn serves(&self, signers: Set) -> bool {
        self.fixed() && signers & !self.all() == 0 && signers.count_ones() as usize == self.t
    }

    /// The count n_0 of the sets whose pieces have scaled forms.
    pub fn sets(&self) -> usize {
        let mut all = 1;
        for i in 0..self.f {
            all = all * (self.n - i) / (i + 1);
        }
        match (self.seeds, self.n) {
            (Seeds::All, _) => all,
            (Seeds::Covering, 9) => 12,
            (Seeds::Covering, _) => 39_468,
            (Seeds::Signers, 9) => 10,
            (Seeds::Signers, _) => 24_322,
        }
    }

    /// The degree of all that a signer reads after the message.
    pub fn late(&self) -> usize {
        if self.fixed() { self.cheaters } else { self.f }
    }

    /// The senders of a place that reads a value of the second family, or of the only one.
    pub fn second_senders(&self) -> usize {
        1 + if self.fixed() { seed_engine::family::wide(self.n, self.f) } else { self.f }
    }

    /// The vectors of s_1 modulo q in a share: one for each lane, or one at 0.
    pub fn stored_lanes(&self) -> usize {
        if self.fixed() { 1 } else { self.lanes() }
    }

    /// Whether a holder is no helper of fixed signers. It ignores the signers that a sealed batch names.
    pub fn signs(&self, j: usize) -> bool {
        !self.fixed() || (self.signers >> j) & 1 == 1
    }

    /// An arc among the members of a set. It is empty if the set is.
    fn arc_in(set: Set, first: usize, count: usize) -> Set {
        let (all, mut out) = (members(set), 0);
        for i in 0..if all.is_empty() { 0 } else { count } {
            out |= 1 << all[(first + i) % all.len()];
        }
        out
    }

    /// All holders.
    pub fn all(&self) -> Set {
        (1 << self.n) - 1
    }

    /// Whether the check of a batch folds.
    pub fn folds(&self) -> bool {
        self.n <= 3 * self.f
    }

    /// Whether it folds on slots.
    pub fn spreads(&self) -> bool {
        self.folds() && self.slots > 1
    }

    /// The field of the points of bits.
    pub fn small(&self) -> Small {
        Small::of(self.n + self.slots - 1)
    }

    /// The point of slot s in that field.
    pub fn slot(&self, s: usize) -> u8 {
        if s == 0 { 0 } else { (self.n + s) as u8 }
    }

    /// The bits of the ring of a part: n and n - 1.
    pub fn ring(&self, part: usize) -> usize {
        #[cfg(feature = "levers")]
        if self.pulls(crate::levers::HALF) {
            return self.with_levers(0).ring(part) + 1;
        }
        17 + (self.row == Row::Two) as usize - part
    }

    /// The bits in which the ring form of the key is held.
    pub fn held(&self) -> usize {
        if self.folds() { CIRCLE } else { self.ring(0) }
    }

    /// The scales k_1 and k_2.
    pub fn scale(&self, part: usize) -> u64 {
        let second = match self.row {
            Row::Three => 43,
            Row::Two => 86,
            Row::Small => 44,
        };
        if part == 0 { 12 * second } else { second }
    }

    /// g_0 = (P - 1) / 2 k_1 q.
    pub fn factor(&self) -> u64 {
        60_392_640 / (2 * self.scale(0))
    }

    /// The bits that number the cells, log_2 G.
    pub fn cell_bits(&self) -> usize {
        match self.row {
            Row::Three => 7,
            Row::Two => 4,
            Row::Small => 5,
        }
    }

    /// The cells G.
    pub fn cells(&self) -> usize {
        1 << self.cell_bits()
    }

    /// k_0.
    pub fn ahead(&self) -> usize {
        if self.row == Row::Three { 4 } else { 1 }
    }

    /// The five primes of M_0.
    pub fn primes(&self) -> [u32; 5] {
        if self.sets() < 1 << 15 { [31, 37, 41, 43, 47] } else { [41, 43, 47, 53, 59] }
    }

    /// The modulus m_0 of a kit: P in three rounds and M_0 in two.
    pub fn modulus(&self) -> u64 {
        let p = self.primes();
        if self.form == Form::Three {
            large::P
        } else {
            p[0] as u64 * p[1] as u64 * p[2] as u64 * p[3] as u64 * p[4] as u64
        }
    }

    /// The lanes: T less the degree after the message. Lane s is the point -(s + 1) modulo q.
    pub fn lanes(&self) -> usize {
        self.t - self.late()
    }

    /// The bundles of a response.
    pub fn bundles(&self) -> usize {
        PLACES[0].div_ceil(self.lanes())
    }

    /// The holders first, first + 1 and on, count of them, in a circle.
    pub fn arc(&self, first: usize, count: usize) -> Set {
        let mut out = 0;
        for i in 0..count {
            out |= 1 << ((first + i) % self.n);
        }
        out
    }

    /// The places of piece k of a part, among N pieces.
    pub fn piece(&self, part: usize, k: usize) -> (usize, usize) {
        (PLACES[part] * k / self.n, PLACES[part] * (k + 1) / self.n)
    }

    /// The panel of piece k of a part of an attempt. It is empty while fixed signers are not named.
    pub fn panel(&self, part: usize, attempt: usize, k: usize) -> Set {
        if !self.fixed() {
            return self.arc(attempt + k, self.panels[part]);
        }
        if self.signers == 0 {
            return 0;
        }
        let (size, room) = (self.panels[part], self.panels[part] - self.cheaters - 1);
        let helpers = if room < self.n - self.t { room } else { self.n - self.t };
        Profile::arc_in(self.signers, attempt + k, size - helpers)
            | Profile::arc_in(self.all() & !self.signers, attempt + k, helpers)
    }

    /// The garblers of an attempt, under the turn of its batch. There are none while fixed signers are not named.
    pub fn garblers(&self, turn: usize, attempt: usize) -> Set {
        let among = if self.fixed() { self.signers } else { self.all() };
        Profile::arc_in(among, turn + attempt * (self.late() + 1), self.late() + 1)
    }

    /// The panel that sends its rows. It is empty while fixed signers are not named.
    pub fn row_panel(&self, turn: usize, attempt: usize) -> Set {
        let among = if self.fixed() { self.signers } else { self.all() };
        Profile::arc_in(among, turn + attempt * (self.late() + 1), 2 * self.late() + 1)
    }

    /// The index j_0 of the verdict bit for a public D under P.
    pub fn first_cell(&self, d: u64) -> usize {
        let (p, g) = (large::P as u128, self.cells() as u128);
        ((g * (((d as u128) << 40) + self.level as u128 * p)).div_ceil(p << 40) % g) as usize
    }
}
