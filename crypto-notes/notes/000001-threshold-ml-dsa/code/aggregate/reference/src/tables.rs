//! The tables of a system (shared tools, section 6): the term list in its plain file form, and Tab.
use crate::constants::{DOM_SYSTEM, SYSTEM_BYTES, System, VERSION, system};
use crate::field::{E4, Field, eq_table};
use crate::inner_hash::hash;

/// A block of entries that terms repeat: rb, and entries (sel, r < 2^rb, c < 64, value index).
pub struct Template {
    /// Row bits of the block.
    pub rb: usize,
    /// The entries.
    pub entries: Vec<(usize, usize, usize, usize)>,
}

/// A term (tab, template, R0, sr, C0, sc, len, coef): entries coef e at rows 2^rb (R0 + sr i) + r and
/// columns 64 (C0 + sc i) + c, for i < len.
pub struct Term {
    /// The table.
    pub tab: usize,
    /// The template.
    pub template: usize,
    /// The first block row and its stride.
    pub r0: u64,
    /// The row stride.
    pub sr: u64,
    /// The first block column and its stride.
    pub c0: u64,
    /// The column stride.
    pub sc: u64,
    /// The number of repeats.
    pub len: u64,
    /// The value index of the coefficient.
    pub coef: usize,
}

/// A term list: the sixteen tables of a system.
pub struct TermList {
    /// Column and row coordinates of the stack, MU and MR.
    pub big_mu: usize,
    /// MR.
    pub big_mr: usize,
    /// For each table: column bits, row bits and rb.
    pub layout: Vec<(u64, u64, u64)>,
    /// The values; value 0 is the element 1.
    pub values: Vec<E4>,
    /// The templates.
    pub templates: Vec<Template>,
    /// The terms.
    pub terms: Vec<Term>,
}

/// Reads minimal unsigned LEB128 integers.
struct Leb<'a> {
    b: &'a [u8],
    at: usize,
}

impl Leb<'_> {
    /// The next integer, or None at the end, on an overlong or a non-minimal encoding.
    fn next(&mut self) -> Option<u64> {
        let mut v = 0u64;
        for shift in (0..64).step_by(7) {
            let x = *self.b.get(self.at)?;
            self.at += 1;
            if shift == 63 && x > 1 {
                return None;
            }
            v |= ((x & 0x7f) as u64) << shift;
            if x & 0x80 == 0 {
                return if x == 0 && shift > 0 { None } else { Some(v) };
            }
        }
        None
    }
    /// The next integer, if it is below a bound.
    fn below(&mut self, bound: u64) -> Option<u64> {
        let v = self.next()?;
        if v < bound { Some(v) } else { None }
    }
}

/// The most entries that a list may stand for, or its templates hold; the largest system has fewer than 7 million.
const MOST_ENTRIES: u128 = 1 << 23;

/// Parses the plain file form. It bounds every index, each count, and the entries of terms and of templates.
pub fn parse(b: &[u8]) -> Option<TermList> {
    if b.len() < 4 || &b[..4] != b"TRW1" {
        return None;
    }
    let mut r = Leb { b, at: 4 };
    // No system has MU above 22 or MR above 21.
    let big_mu = r.below(23)? as usize;
    let big_mr = r.below(22)? as usize;
    if r.next()? != 4 || big_mu < 6 || big_mr < 6 {
        return None;
    }
    let mut layout = Vec::new();
    for _ in 0..16 {
        let (cols, rows, rb) = (r.below(big_mu as u64 + 1)?, r.below(big_mr as u64 + 1)?, r.below(7)?);
        if cols < 6 || rows < 6 {
            return None;
        }
        layout.push((cols, rows, rb));
    }
    let count = r.below(1 << 24)? as usize;
    let mut values = vec![E4::ONE];
    for _ in 0..count {
        values.push(E4::from_words(&[r.next()?, r.next()?, r.next()?, r.next()?]));
    }
    let count = r.below(1 << 24)? as usize;
    let (mut templates, mut held) = (Vec::new(), 0u128);
    for _ in 0..count {
        let rb = r.below(7)? as usize;
        let n = r.below(1 << 24)? as usize;
        held += n as u128;
        if rb < 5 || held > MOST_ENTRIES {
            return None;
        }
        let mut entries = Vec::new();
        for _ in 0..n {
            let a = r.below(4 << 12)? as usize;
            let (sel, row, col) = (a >> 12, (a >> 6) & 63, a & 63);
            if row >> rb != 0 {
                return None;
            }
            entries.push((sel, row, col, r.below(values.len() as u64)? as usize));
        }
        templates.push(Template { rb, entries });
    }
    let count = r.below(1 << 24)? as usize;
    let (mut terms, mut total) = (Vec::new(), 0u128);
    for _ in 0..count {
        let tab = r.below(16)? as usize;
        let template = r.below(templates.len() as u64)? as usize;
        let (r0, sr, c0, sc, len) = (r.next()?, r.next()?, r.next()?, r.next()?, r.next()?);
        let coef = r.below(values.len() as u64)? as usize;
        // The last repeat must lie in its table, or the key would not bind Tab; u128 cannot overflow here.
        let rows = 1u128 << (layout[tab].1 as usize - templates[template].rb);
        let cols = 1u128 << (layout[tab].0 - 6);
        total += len as u128 * (1 + templates[template].entries.len() as u128);
        if len == 0
            || total > MOST_ENTRIES
            || r0 as u128 + sr as u128 * (len as u128 - 1) >= rows
            || c0 as u128 + sc as u128 * (len as u128 - 1) >= cols
        {
            return None;
        }
        terms.push(Term { tab, template, r0, sr, c0, sc, len, coef });
    }
    if r.at != b.len() {
        return None;
    }
    Some(TermList { big_mu, big_mr, layout, values, templates, terms })
}

impl TermList {
    /// NV = MU + MR + 6: the coordinates of a point on the stack.
    pub fn nv(&self) -> usize {
        self.big_mu + self.big_mr + 6
    }

    /// Tab(P) for P = (col: MU, row: MR, sel: 2, tab: 4): one pass over templates and one over runs.
    pub fn tab(&self, p: &[E4]) -> E4 {
        let (mu, mr) = (self.big_mu, self.big_mr);
        let (col, row, sel, tab) =
            (&p[..mu], &p[mu..mu + mr], &p[mu + mr..mu + mr + 2], &p[mu + mr + 2..mu + mr + 6]);
        let (e_sel, e_col, e_tab) = (eq_table(sel), eq_table(&col[..6]), eq_table(tab));
        let e_high = eq_table(&col[6..]);
        // eq tables of row[0..rb] and row[rb..], by rb.
        let mut low: Vec<Option<Vec<E4>>> = (0..=mr).map(|_| None).collect();
        let mut high: Vec<Option<Vec<E4>>> = (0..=mr).map(|_| None).collect();
        let mut tv = Vec::with_capacity(self.templates.len());
        for t in &self.templates {
            let el = low[t.rb].get_or_insert_with(|| eq_table(&row[..t.rb]));
            let mut s = E4::ZERO;
            for &(sl, r, c, v) in &t.entries {
                s += self.values[v] * e_sel[sl] * el[r] * e_col[c];
            }
            tv.push(s);
        }
        let mut total = E4::ZERO;
        for t in &self.terms {
            let rb = self.templates[t.template].rb;
            let eh = high[rb].get_or_insert_with(|| eq_table(&row[rb..]));
            let mut s = E4::ZERO;
            for i in 0..t.len {
                s += eh[(t.r0 + t.sr * i) as usize] * e_high[(t.c0 + t.sc * i) as usize];
            }
            total += e_tab[t.tab] * self.values[t.coef] * tv[t.template] * s;
        }
        total
    }
}

/// The words of a system's prefix (section 6): its label, dimensions, parameters and the layout of each table.
pub fn prefix(sys: &System, terms: &TermList) -> Vec<u64> {
    let (nu, ht) = (sys.class.nu as u64, sys.class.ht as u64);
    let label = VERSION + (nu + ht) * (1 << 8) + nu * (1 << 16) + (1 << 24) + ((sys.byte as u64) << 48);
    let mut p = vec![label, 4, 7, terms.big_mu as u64, terms.big_mr as u64, 4];
    // The circuit's first eight words, which other tables but 8 to 13 repeat.
    let circuit =
        [sys.mu as u64, 6, 0, sys.nb as u64, sys.na as u64, sys.m as u64 - 5, sys.sl as u64, sys.cut];
    let mut words = circuit.to_vec();
    words.extend([5, sys.gm as u64, sys.levels.len() as u64]);
    for l in &sys.levels {
        words.extend([l.k as u64, l.rate as u64, l.gq as u64, l.t as u64]);
    }
    let after = sys.k as u64 * (sys.class.ht as u64 + (1 << sys.class.nu) / 64 + 7);
    words.extend([terms.nv() as u64, after, 0]);
    p.extend([1, words.len() as u64]);
    p.extend(words);
    for tab in 0..16 {
        if tab == 0 {
            p.push(2);
            p.extend(circuit);
        } else if (8..14).contains(&tab) {
            let (cols, rows, _) = terms.layout[tab];
            p.extend([1, cols, 3, 0, 0, 0, rows - 5, 6, 0]);
        } else {
            p.push(0);
            p.extend(circuit);
        }
    }
    p
}

/// The matrix words of table tab: its entries, equal places summed and zeros dropped, by rising (sel, x, y), each as
/// sel + 4 x + 2^32 vc + 2^35 y and then the value (none for 1 or Y^i, one word in K, else four).
pub fn matrix_words(terms: &TermList, tab: usize) -> Vec<u64> {
    let mut entries: Vec<(u64, E4)> = Vec::new();
    for t in &terms.terms {
        if t.tab != tab {
            continue;
        }
        let tp = &terms.templates[t.template];
        for i in 0..t.len {
            for &(sel, r, c, v) in &tp.entries {
                let x = ((t.r0 + t.sr * i) << tp.rb) + r as u64;
                let y = ((t.c0 + t.sc * i) << 6) + c as u64;
                entries.push((((sel as u64) << 60) | (x << 30) | y, terms.values[t.coef] * terms.values[v]));
            }
        }
    }
    entries.sort_by_key(|e| e.0);
    let mut out = Vec::new();
    let mut i = 0;
    while i < entries.len() {
        let (place, mut value) = (entries[i].0, entries[i].1);
        i += 1;
        while i < entries.len() && entries[i].0 == place {
            value += entries[i].1;
            i += 1;
        }
        if value == E4::ZERO {
            continue;
        }
        let (sel, x, y) = (place >> 60, (place >> 30) & ((1 << 30) - 1), place & ((1 << 30) - 1));
        let w = value.words();
        let power = (0..4).find(|&k| (0..4).all(|j| w[j] == if j == k { 1 } else { 0 }));
        let vc = match power {
            Some(0) => 0,
            Some(k) => 2 + k as u64,
            None if w[1] == 0 && w[2] == 0 && w[3] == 0 => 1,
            None => 2,
        };
        out.push(sel + 4 * x + (vc << 32) + (y << 35));
        match vc {
            1 => out.push(w[0]),
            2 => out.extend(w),
            _ => {}
        }
    }
    out
}

/// The pieces of a key: each table's count of matrix words, and the hash of each run of 2^16 of them.
pub fn pieces(terms: &TermList) -> Vec<u64> {
    let mut words = Vec::new();
    for tab in 0..16 {
        let m = matrix_words(terms, tab);
        words.push(m.len() as u64);
        for run in m.chunks(1 << 16) {
            words.extend(hash(&[0; 7], run, DOM_SYSTEM, 0));
        }
    }
    words
}

/// A system's key: Hash(prefix || pieces, 0x20, 0), unsalted.
pub fn system_key(sys: &System, terms: &TermList, pieces: &[u64]) -> [u64; 7] {
    hash(&[0; 7], &[&prefix(sys, terms), pieces].concat(), DOM_SYSTEM, 0)
}

/// A term list with the systems whose keys it gives. Only load makes one, so Verify meets no other list.
pub struct Tied {
    /// The system bytes that the list serves.
    pub(crate) serves: Vec<u8>,
    /// The list.
    pub(crate) terms: TermList,
}

impl Tied {
    /// The system bytes that the list serves.
    pub fn serves(&self) -> &[u8] {
        &self.serves
    }
}

/// Ties a plain file to the systems whose keys it gives, or gives None if it gives no key. It takes seconds, once.
pub fn load(file: &[u8]) -> Option<Tied> {
    let terms = parse(file)?;
    let pieces = pieces(&terms);
    let mut serves = Vec::new();
    for byte in SYSTEM_BYTES {
        let sys = system(byte)?;
        if system_key(&sys, &terms, &pieces) == sys.key {
            serves.push(byte);
        }
    }
    if serves.is_empty() { None } else { Some(Tied { serves, terms }) }
}
