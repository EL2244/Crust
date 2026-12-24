//! Term lists, Tab and the keys of systems (tools 6; variants 2; any 6).
use crate::inner_hash::{Seven, hash};
use crate::system::{FAMILIES, System, systems};
use shared::binary::{E, E4, eq_table};

/// A template: rb, and entries (sel, r, c, value).
struct Template {
    rb: usize,
    entries: Vec<[usize; 4]>,
}

/// A term list that passed the tests of [parse].
pub struct TermList {
    /// MU, MR and lty.
    stack: [usize; 3],
    /// The column bits and row bits of each table.
    bits: Vec<[usize; 2]>,
    values: Vec<E4>,
    templates: Vec<Template>,
    /// tab, template, R0, sr, C0, sc, len and the value.
    terms: Vec<[usize; 8]>,
}

/// The integers of a file.
struct Integers<'a>(&'a [u8]);

impl Integers<'_> {
    /// A minimal unsigned LEB128 integer of at most 64 bits.
    fn next(&mut self) -> Option<u64> {
        let last = self.0.iter().take(10).position(|b| b & 0x80 == 0)?;
        let (bytes, rest) = self.0.split_at(last + 1);
        self.0 = rest;
        let value = bytes.iter().rev().fold(0u128, |v, b| v << 7 | u128::from(b & 0x7f));
        if last > 0 && bytes[last] == 0 { None } else { value.try_into().ok() }
    }
    fn some<const N: usize>(&mut self) -> Option<[usize; N]> {
        let mut all = [0; N];
        for x in &mut all {
            *x = self.next()? as usize;
        }
        Some(all)
    }
    /// A count, and then as many items.
    fn list<T>(&mut self, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        (0..self.next()?).map(|_| item(self)).collect()
    }
}

/// Reads the plain file form, with the loader's tests but for the first, which [load] makes. It also refuses an index
/// past its list, bytes after the last term, and terms that stand for more than 2^25 runs and entries in all.
pub fn parse(file: &[u8]) -> Option<TermList> {
    let mut r = Integers(file.strip_prefix(b"TRW1")?);
    let stack @ [mu, mr, lty] = r.some()?;
    ((6..=22).contains(&mu) && (6..=21).contains(&mr) && lty <= 4).then_some(())?;
    let table = |_| r.some().map(|[columns, rows, _]| [columns, rows]).filter(|b| b[0] <= mu && b[1] <= mr);
    let bits: Vec<[usize; 2]> = (0..1 << lty).map(table).collect::<Option<_>>()?;
    let mut values = vec![E::ONE];
    values.extend(r.list(|r| Some(E::from_words(&r.some::<4>()?.map(|x| x as u64))))?);
    let templates = r.list(|r| {
        let rb = r.some().map(|[rb]| rb).filter(|rb| (5..=6).contains(rb))?;
        let entries = r.list(|r| {
            let [place, value] = r.some()?;
            let entry = [place >> 12, place >> 6 & 63, place & 63, value];
            (entry[0] < 4 && entry[1] < 1 << rb && value < values.len()).then_some(entry)
        })?;
        Some(Template { rb, entries })
    })?;
    let mut room = 1usize << 25;
    let terms = r.list(|r| {
        let term @ [tab, template, r0, sr, c0, sc, len, coef] = r.some()?;
        let ([columns, rows], rb) = (*bits.get(tab)?, templates.get(template)?.rb);
        let last = |first: usize, step: usize| step.checked_mul(len.saturating_sub(1))?.checked_add(first);
        let fits = last(r0, sr)? < 1 << rows >> rb && last(c0, sc)? < 1 << columns >> 6;
        room = room.checked_sub(len.checked_mul(1 + templates[template].entries.len())?)?;
        (fits && coef < values.len()).then_some(term)
    })?;
    r.0.is_empty().then_some(TermList { stack, bits, values, templates, terms })
}

impl TermList {
    /// Tab(P).
    pub(crate) fn tab(&self, p: &[E4]) -> E4 {
        let [mu, mr, _] = self.stack;
        let (col, row) = (&p[..mu], &p[mu..mu + mr]);
        let (sel, tab) = (eq_table(&p[mu + mr..mu + mr + 2]), eq_table(&p[mu + mr + 2..]));
        let (low, high) = (eq_table(&col[..6]), eq_table(&col[6..]));
        let rows = [5, 6].map(|rb| [eq_table(&row[..rb]), eq_table(&row[rb..])]);
        let entry =
            |rb: usize, &[s, r, c, v]: &[usize; 4]| self.values[v] * sel[s] * rows[rb - 5][0][r] * low[c];
        let tv: Vec<E4> =
            self.templates.iter().map(|t| t.entries.iter().map(|e| entry(t.rb, e)).sum()).collect();
        let term = |&[table, template, r0, sr, c0, sc, len, coef]: &[usize; 8]| {
            if tab[table] == E::ZERO {
                return E::ZERO;
            }
            let row = &rows[self.templates[template].rb - 5][1];
            let run: E4 = (0..len).map(|i| row[r0 + sr * i] * high[c0 + sc * i]).sum();
            tab[table] * self.values[coef] * tv[template] * run
        };
        self.terms.iter().map(term).sum()
    }
    /// The matrix words of a table.
    fn matrix_words(&self, table: usize) -> Vec<u64> {
        let mut entries: Vec<(u64, u32, u32)> = Vec::new();
        for &[_, template, r0, sr, c0, sc, len, coef] in self.terms.iter().filter(|t| t[0] == table) {
            let template = &self.templates[template];
            for i in 0..len {
                for &[sel, r, c, value] in &template.entries {
                    let (x, y) = (((r0 + sr * i) << template.rb) + r, 64 * (c0 + sc * i) + c);
                    entries.push(((sel << 60 | x << 30 | y) as u64, coef as u32, value as u32));
                }
            }
        }
        entries.sort_unstable();
        let mut words = Vec::new();
        let value = |i: u32| self.values[i as usize];
        for equal in entries.chunk_by(|a, b| a.0 == b.0) {
            let product = |e: &(u64, u32, u32)| if e.1 == 0 { value(e.2) } else { value(e.1) * value(e.2) };
            let sum = equal.iter().map(product).sum::<E4>().words();
            let (vc, follow) = match sum {
                [0, 0, 0, 0] => continue,
                [1, 0, 0, 0] => (0, 0),
                [0, 1, 0, 0] => (3, 0),
                [0, 0, 1, 0] => (4, 0),
                [0, 0, 0, 1] => (5, 0),
                [_, 0, 0, 0] => (1, 1),
                _ => (2, 4),
            };
            let (sel, x, y) = (equal[0].0 >> 60, equal[0].0 >> 30 & 0x3fff_ffff, equal[0].0 & 0x3fff_ffff);
            words.push(sel + 4 * x + (vc << 32) + (y << 35));
            words.extend(&sum[..follow]);
        }
        words
    }
    /// The pieces of a key.
    fn pieces(&self) -> Vec<u64> {
        let mut pieces = Vec::new();
        for table in 0..self.bits.len() {
            let words = self.matrix_words(table);
            pieces.push(words.len() as u64);
            pieces.extend(words.chunks(1 << 16).flat_map(|run| hash(&[0; 7], run, 0x20, 0)));
        }
        pieces
    }
    /// The prefix of a system's key.
    fn prefix(&self, s: &System) -> Vec<u64> {
        let (l, [mu, mr, lty], middle) = (&s.layout, s.stack, s.byte.is_none());
        let label = usize::from(s.version) + (s.class[0] << 8) + (s.class[1] << 16);
        let label = label + s.byte.map_or(0, |byte| (1 << 24) + (usize::from(byte) << 48));
        let circuit = [l.mu, l.lu, 0, l.nb, l.na, l.m - 5, l.sl, l.cut];
        let mut words = circuit.to_vec();
        words.extend(s.gm.map_or(vec![if middle { 0 } else { 3 }], |gm| vec![5, gm]));
        words.push(s.levels.len());
        for (i, &(k, rate, grind, t)) in s.levels.iter().enumerate() {
            words.extend([k, rate, grind, t]);
            if middle {
                words.push(FAMILIES[i].len());
                words.extend(FAMILIES[i].iter().map(|&f| f as usize));
            }
        }
        words.extend([if s.version == 0x6f { 45 } else { s.nv() }, s.after, 0]);
        let mut prefix = [vec![label, 4, 7, mu, mr, lty, 1, words.len()], words].concat();
        for (table, &[columns, rows]) in self.bits.iter().enumerate() {
            if (8..14).contains(&table) {
                prefix.extend([1, columns, 3, 0, 0, 0, rows.wrapping_sub(5), 6, 0]);
            } else {
                prefix.push(if table == 0 || table == 1 && middle { 2 } else { 0 });
                prefix.extend(circuit);
            }
        }
        prefix.into_iter().map(|x| x as u64).collect()
    }
    /// The key of a system on this list.
    fn key(&self, s: &System, pieces: &[u64]) -> Seven {
        hash(&[0; 7], &[&self.prefix(s), pieces].concat(), 0x20, 0)
    }
}

/// A term list with the keys that it gives. Only load makes one, so a verifier meets no other list.
pub struct Tied {
    keys: Vec<Seven>,
    terms: TermList,
}

impl Tied {
    /// The printed keys that the list gives.
    pub fn keys(&self) -> &[Seven] {
        &self.keys
    }
}

/// Ties a plain file to the systems whose keys it gives, unless it gives none. It takes seconds.
pub fn load(file: &[u8]) -> Option<Tied> {
    let terms = parse(file)?;
    let fitting: Vec<System> = systems().into_iter().filter(|s| s.stack == terms.stack).collect();
    let pieces = fitting.first().map(|_| terms.pieces())?;
    let keys: Vec<Seven> =
        fitting.iter().filter(|s| terms.key(s, &pieces) == s.key()).map(System::key).collect();
    (!keys.is_empty()).then_some(Tied { keys, terms })
}

/// The list of a system among those that a verifier holds. It refuses Unsupported if it lacks it.
pub(crate) fn held<'a>(lists: &'a [Tied], s: &System) -> crate::Checked<&'a TermList> {
    lists.iter().find(|l| l.keys.contains(&s.key())).map(|l| &l.terms).ok_or(crate::Refusal::Unsupported)
}
