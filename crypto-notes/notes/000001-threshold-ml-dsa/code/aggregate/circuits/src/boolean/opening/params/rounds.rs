//! The boundaries of the opening (specs/aggregate-inner-proof.md, section 9) that follow from `Params`.
//! It gives their query sets, the shapes of the oracles of the levels and the sizes of commitments.
//! It also counts the error of each round of the opening against a target (section 11).
use super::*;

impl Params {
    /// The grinding bits of the query round at boundary `l`.
    pub fn pow_at(&self, l: usize) -> u32 {
        self.pows[l]
    }
    /// The boundaries of the opening, from `walk`, after checks on the groups, the levels and the query
    /// rounds. Panics on parameters outside the analysed range.
    pub fn boundaries(&self) -> Vec<Boundary> {
        let bs = self.walk();
        for g in &self.groups {
            let mut seen = vec![false; 1 << g.kappa];
            assert!(
                g.queries >= 1
                    && g.log_inv_rate >= 1
                    && g.log_msg + g.log_inv_rate <= 32
                    && !g.oracles.is_empty()
                    && g.oracles.iter().all(|o| !o.is_empty()),
                "bad group"
            );
            for c in g.oracles.iter().flatten() {
                assert!(
                    *c < seen.len() && !std::mem::replace(&mut seen[*c], true),
                    "column ids must be distinct and below 2^kappa"
                );
            }
        }
        for (l, b) in bs.iter().enumerate() {
            if !b.last {
                let v = self.levels[l];
                assert!(
                    v.queries >= 1 && v.log_inv_rate >= 1 && self.level_shape(b, l).log_len() <= 32,
                    "bad level"
                );
            }
            // A query round must fit one call's output and its 31 counter buffers. It takes the grinding word
            // if there is one, the index words and `gq`. `gq` is never split across buffers, so up to
            // `LIMBS - 1` words are lost.
            let words = (self.pow_at(l) > 0) as usize
                + crate::boolean::queries::index_words(&self.query_specs(b, l))
                + 2 * LIMBS
                - 1;
            assert!(
                self.query_specs(b, l)
                    .iter()
                    .all(|q| q.depth - q.depth.min(q.count.trailing_zeros() as usize)
                        <= crate::outer::params::FIELD),
                "a query's free bits leave its field"
            );
            assert!(
                self.pow_at(l) <= 63 && words <= 32 * crate::outer::hash::SQ,
                "a query round leaves one class of calls"
            );
        }
        bs
    }
    /// Walks the boundaries: `size` starts at group 0's `log_msg`, and the next group joins where its
    /// `log_msg` equals `size`. A boundary takes the level's `fold` rounds, or all `tot` at the last, and
    /// `size` becomes `tot - rounds`. Panics on a schedule outside the analysed range, or where a group never
    /// joins.
    pub(super) fn walk(&self) -> Vec<Boundary> {
        let mut size = self.groups[0].log_msg;
        let mut next = 1;
        let mut out = vec![];
        for l in 0..=self.levels.len() {
            let join = (next < self.groups.len() && self.groups[next].log_msg == size).then(|| {
                next += 1;
                next - 1
            });
            let tot = size + join.is_some() as usize;
            let last = l == self.levels.len();
            let rounds = if last { tot } else { self.levels[l].fold };
            assert!(size >= 3 && (last || (rounds >= 1 && tot >= rounds + 3)), "bad schedule");
            out.push(Boundary { size, join, rounds, last });
            size = tot - rounds;
        }
        assert_eq!(next, self.groups.len(), "a group never joins");
        out
    }
    /// Words of the cap that commits an oracle of shape `s` that takes `queries` queries.
    pub fn com_words(&self, s: &OracleShape, queries: usize) -> usize {
        DIG << cap_bits(queries, s.log_len())
    }
    /// The query sets drawn at boundary `l`: the running set's, then the joining group's if one joins.
    pub fn query_specs(&self, b: &Boundary, l: usize) -> Vec<crate::boolean::queries::QuerySpec> {
        let g = |j: usize| crate::boolean::queries::QuerySpec {
            count: self.groups[j].queries,
            depth: self.groups[j].shape(0).log_len(),
        };
        let mut v = vec![if l == 0 {
            g(0)
        } else {
            crate::boolean::queries::QuerySpec {
                count: self.levels[l - 1].queries,
                depth: b.size + self.levels[l - 1].log_inv_rate,
            }
        }];
        v.extend(b.join.map(g));
        v
    }
    /// The shape of the oracle that level `l` commits: the running table as `2^fold` columns of elements.
    pub fn level_shape(&self, b: &Boundary, l: usize) -> OracleShape {
        let v = self.levels[l];
        OracleShape {
            ncols: LIMBS << v.fold,
            log_msg: b.size + b.join.is_some() as usize - v.fold,
            log_inv_rate: v.log_inv_rate,
            level: self.groups[0].level,
        }
    }
    /// Each group's code, analysed at the grinding bits of the boundary where the group is opened.
    pub fn group_codes(&self) -> Vec<Code> {
        let bs = self.boundaries();
        self.groups
            .iter()
            .enumerate()
            .map(|(i, g)| {
                let l = if i == 0 { 0 } else { bs.iter().position(|b| b.join == Some(i)).unwrap() };
                analyse(GROUP_LIST_MAX, g.log_msg, g.log_inv_rate, None, g.queries, self.pow_at(l))
            })
            .collect()
    }
    /// The bits of security of each round of the opening, as pairs of a label and its bits, for `claims`
    /// claims.
    pub fn soundness(&self, claims: usize) -> Vec<(String, f64)> {
        let f = FIELD_BITS;
        let gc = self.group_codes();
        let bs = self.boundaries();
        let mut o = vec![];
        let fold = |c: &Code| lse(c.log_list + 1.0, c.log_exc);
        for (i, c) in gc.iter().enumerate() {
            o.push((
                format!("group {i} batching and alignment (rounds over rows, columns and bits)"),
                f - c.log_list - ((claims.max(3) - 1) as f64).log2(),
            ));
            o.push((format!("group {i} ring switch"), f - c.log_list - ring_log()));
            if self.groups[i].kappa > 0 {
                o.push((format!("group {i} folding (m {}, list 2^{:.1})", c.m, c.log_list), f - fold(c)));
            }
            // The next group's batching challenge follows this group's last challenge with no message
            // between, so the errors add.
            if let Some(n) = gc.get(i + 1) {
                let own = if self.groups[i].kappa > 0 { fold(c) } else { c.log_list + ring_log() };
                o.push((
                    format!("group {i}'s last challenge with group {}'s batching", i + 1),
                    f - lse(own, n.log_list + ((claims.max(2) - 1) as f64).log2()),
                ));
            }
        }
        let lc: Vec<Code> = bs
            .iter()
            .enumerate()
            .filter(|x| !x.1.last)
            .map(|(l, b)| {
                let s = self.level_shape(b, l);
                analyse(
                    LIST_MAX,
                    s.log_msg,
                    s.log_inv_rate,
                    Some(s.log_msg + self.levels[l].fold),
                    self.levels[l].queries,
                    self.pow_at(l + 1),
                )
            })
            .collect();
        for (l, b) in bs.iter().enumerate() {
            let (c, q) = if l == 0 {
                (gc[0], self.groups[0].queries)
            } else {
                (lc[l - 1], self.levels[l - 1].queries)
            };
            let (mut pass, mut t) = (q as f64 * c.log_alpha, q);
            // `zj` follows the previous challenge with no message between, so the errors add. That challenge
            // is level `l - 1`'s fold, or at boundary 0 the last group's fold and its ring switch, both
            // charged.
            if let Some(j) = b.join {
                o.push((
                    format!("join {j}"),
                    f - lse(
                        if l == 0 {
                            lse(fold(&gc[gc.len() - 1]), gc[gc.len() - 1].log_list + ring_log())
                        } else {
                            fold(&c)
                        },
                        c.log_list + gc[j].log_list,
                    ),
                ));
                pass = pass.max(self.groups[j].queries as f64 * gc[j].log_alpha);
                t += self.groups[j].queries;
            }
            let next = if b.last { 0.0 } else { lc[l].log_list };
            if !b.last && next > 0.0 {
                o.push((
                    format!("level {l} out-of-domain"),
                    f - (2.0 * next - 1.0 + (b.size + b.join.is_some() as usize) as f64),
                ));
            }
            o.push((
                format!("boundary {l} queries and batching"),
                self.pow_at(l) as f64 - lse(pass, next + ((t + 1) as f64).log2() - f),
            ));
            if b.last {
                o.push(("final rounds".into(), f - 1.0));
            } else {
                o.push((format!("level {l} folding (m {}, list 2^{:.1})", lc[l].m, next), f - fold(&lc[l])));
            }
        }
        o
    }
    /// The least bits of security over the rounds that `soundness` lists.
    pub fn security_bits(&self, claims: usize) -> f64 {
        self.soundness(claims).iter().map(|x| x.1).fold(f64::INFINITY, f64::min)
    }
    /// The shared ledger, applied to each group where it is opened and to each level with its out-of-domain
    /// sample.
    pub fn ledger(&self, bits: f64) -> Ledger {
        let mut lg = Ledger::default();
        let f = FIELD_BITS;
        for (l, b) in self.boundaries().iter().enumerate() {
            for j in (l == 0).then_some(0).into_iter().chain(b.join) {
                let g = &self.groups[j];
                lg.opening(
                    g.log_msg + g.kappa,
                    &[(g.kappa, g.log_inv_rate, g.queries, self.pow_at(l) as usize)],
                    f,
                    bits,
                );
            }
            if !b.last {
                let (v, tot) = (self.levels[l], b.size + b.join.is_some() as usize);
                let list = lg.opening(
                    tot,
                    &[(v.fold, v.log_inv_rate, v.queries, self.pow_at(l + 1) as usize)],
                    f,
                    bits,
                );
                lg.pin(format!("level {l} sample"), tot, list, f);
            }
        }
        lg
    }
    /// Returns the parameters if the ledger and `soundness` both reach `bits`, and panics otherwise. The two
    /// share the bounds on a code, and choose multiplicities and count rounds apart.
    pub(super) fn gate(self, bits: f64) -> Self {
        let (a, b) = (self.ledger(bits).min(), errors::min_bits(&self.soundness(64)));
        assert!(a >= bits && b >= bits, "parameters miss the target: ledger {a}, own accounting {b}");
        self
    }
}
