//! The rows that voters show of one lock, and the search for T true ones. All data are public.
use crate::setting::{SPICE_LEN, Setting, TAG_LEN};
use crate::{Abort, Digest, label};
use quorum_lock::MAX_N;
use quorum_lock::field::{Elem, ZERO, decode, eval, scale_add};
use quorum_lock::search::{Set, plan, size};

/// What a vote shows of a lock.
#[derive(Clone)]
pub struct Ballot {
    /// The check on the voter's value of the opened polynomial.
    pub check: Vec<u8>,
    spice: Vec<u8>,
    row: Vec<Elem>,
    tags: Vec<u8>,
}

impl Ballot {
    /// Reads check, spice, row and tags from the head of a vote whose length was tested.
    fn read(setting: &Setting, lock: u8, vote: &[u8]) -> Result<Ballot, Abort> {
        let a = if lock == 0 { 32 } else { 24 };
        let b = a + SPICE_LEN;
        let c = b + setting.row_len();
        match decode(vote, b, setting.f + 1) {
            Some(row) => Ok(Ballot {
                check: vote[..a].to_vec(),
                spice: vote[a..b].to_vec(),
                row,
                tags: vote[c..c + TAG_LEN * setting.n].to_vec(),
            }),
            None => Err(Abort::Malformed),
        }
    }
}

/// The value of a polynomial in Y at party i.
pub fn value_at(poly: &[Elem], i: usize) -> Elem {
    eval(poly, 0, 1, poly.len(), i as u32)
}

/// The ballots on one digest, by the number of the party less one. The calls that take a setting refuse one with
/// another number of parties.
pub struct Tally {
    lock: u8,
    dig: Digest,
    ballots: Vec<Option<Ballot>>,
    present: Set,
    /// Who rejects whom, among the compared parties.
    rejects: Vec<Set>,
    compared: Set,
    opened: Vec<Elem>,
    /// The parties whose check fits the opened polynomial, among those judged.
    fits: Set,
    judged: Set,
    /// The tests made so far.
    pub tests: usize,
}

impl Tally {
    /// An empty tally of lock 0 or 1.
    pub fn new(setting: &Setting, lock: u8, dig: &Digest) -> Tally {
        let mut ballots = Vec::new();
        for _ in 0..setting.n {
            ballots.push(None);
        }
        Tally {
            lock,
            dig: *dig,
            ballots,
            present: [false; MAX_N],
            rejects: Vec::new(),
            compared: [false; MAX_N],
            opened: Vec::new(),
            fits: [false; MAX_N],
            judged: [false; MAX_N],
            tests: 0,
        }
    }

    /// Whether the setting has the number of parties for which the tally was made.
    fn serves(&self, setting: &Setting) -> bool {
        setting.n == self.ballots.len()
    }

    /// Takes the first ballot of party i. The vote has its length.
    pub(crate) fn add(&mut self, setting: &Setting, i: usize, vote: &[u8]) -> Result<(), Abort> {
        if !self.serves(setting) || i == 0 || i > setting.n {
            return Err(Abort::Malformed);
        }
        if self.present[i - 1] {
            return Err(Abort::Voted);
        }
        self.ballots[i - 1] = Some(Ballot::read(setting, self.lock, vote)?);
        self.present[i - 1] = true;
        Ok(())
    }

    /// Whether party i has a ballot here.
    pub fn has(&self, i: usize) -> bool {
        i >= 1 && i <= self.ballots.len() && self.present[i - 1]
    }

    /// Whether the check of party i fits the polynomial.
    fn passes(&self, i: usize, poly: &[Elem]) -> bool {
        match &self.ballots[i - 1] {
            Some(ballot) => ballot.check == label::check(&self.dig, self.lock, i as u8, &value_at(poly, i)),
            None => false,
        }
    }

    /// Whether the check of party i fits the opened polynomial. Each check is tested once.
    pub(crate) fn fits(&mut self, i: usize) -> bool {
        if self.present[i - 1] && !self.judged[i - 1] && !self.opened.is_empty() {
            self.fits[i - 1] = self.passes(i, &self.opened);
            self.judged[i - 1] = true;
        }
        self.fits[i - 1]
    }

    fn add_row(&self, sum: &mut [Elem], j: u32, weight: u32) {
        if let Some(ballot) = &self.ballots[j as usize - 1] {
            for e in 0..sum.len() {
                sum[e] = scale_add(&ballot.row[e], weight, &sum[e]);
            }
        }
    }

    /// Interpolates the rows of T parties at X = 0, and keeps the result if T checks pass.
    fn test(&mut self, setting: &Setting, points: &[u32]) {
        let weights = setting.weights(points, 0);
        let mut poly = vec![ZERO; setting.f + 1];
        for j in 0..points.len() {
            self.add_row(&mut poly, points[j], weights[j]);
        }
        let mut passed = [false; MAX_N];
        for i in 1..setting.n + 1 {
            passed[i - 1] = self.passes(i, &poly);
        }
        self.tests += 1;
        if size(&passed, setting.n) >= setting.t {
            self.opened = poly;
            self.fits = passed;
            self.judged = self.present;
        }
    }

    /// Whether voter i rejects the row of j.
    fn refuses(&self, i: usize, j: usize) -> bool {
        match (&self.ballots[i - 1], &self.ballots[j - 1]) {
            (Some(voter), Some(other)) => {
                let tag = label::tag(
                    &self.dig,
                    self.lock,
                    &voter.spice,
                    i as u8,
                    j as u8,
                    &value_at(&other.row, i),
                );
                voter.tags[TAG_LEN * (j - 1)..TAG_LEN * j] != tag[..]
            }
            _ => false,
        }
    }

    /// Compares party i with itself and with the parties compared before.
    fn compare(&mut self, i: usize) {
        self.compared[i - 1] = true;
        for j in 1..self.ballots.len() + 1 {
            if self.compared[j - 1] {
                self.note(i, j);
                self.note(j, i);
            }
        }
    }

    fn note(&mut self, i: usize, j: usize) {
        let verdict = self.refuses(i, j);
        self.rejects[i - 1][j - 1] = verdict;
    }

    fn compare_all(&mut self, n: usize) {
        while self.rejects.len() < n {
            self.rejects.push([false; MAX_N]);
        }
        for i in 1..n + 1 {
            if self.present[i - 1] && !self.compared[i - 1] {
                self.compare(i);
            }
        }
    }

    /// The first T parties of the order that have a ballot here.
    fn leading(&self, setting: &Setting, order: &[usize]) -> Vec<u32> {
        let mut seen = [false; MAX_N];
        let mut points = Vec::new();
        for k in 0..order.len() {
            if points.len() < setting.t && self.has(order[k]) && !seen[order[k] - 1] {
                seen[order[k] - 1] = true;
                points.push(order[k] as u32);
            }
        }
        points
    }

    fn search(&mut self, setting: &Setting) {
        self.compare_all(setting.n);
        let sets = plan(&self.rejects, &self.present, setting.t, setting.f / 2 + 1);
        let mut k = 0;
        while k < sets.len() && self.opened.is_empty() {
            self.test(setting, &members(&sets[k], setting.n));
            k += 1;
        }
    }

    /// The polynomial at X = 0, once T checks fit it. The order lists the parties, the most trusted first, and decides
    /// only which rows are tried first. After a failure the search alone runs, which T honest ballots satisfy.
    pub fn open(&mut self, setting: &Setting, order: &[usize]) -> Option<&[Elem]> {
        if !self.serves(setting) {
            return None;
        }
        if self.opened.is_empty() && size(&self.present, setting.n) >= setting.t {
            let points = self.leading(setting, order);
            if points.len() == setting.t && self.rejects.is_empty() {
                self.test(setting, &points);
            }
            if self.opened.is_empty() {
                self.search(setting);
            }
        }
        if self.opened.is_empty() { None } else { Some(&self.opened) }
    }

    fn rejecters(&self, j: usize) -> usize {
        let mut count = 0;
        for i in 0..self.rejects.len() {
            if self.rejects[i][j - 1] {
                count += 1;
            }
        }
        count
    }

    /// The parties whose row more than f voters rejected in a search. Such a row is false. No search runs if the first
    /// test passes.
    pub fn false_rows(&self, setting: &Setting) -> Vec<usize> {
        let mut out = Vec::new();
        if !self.serves(setting) {
            return out;
        }
        for j in 1..setting.n + 1 {
            if self.rejecters(j) > setting.f {
                out.push(j);
            }
        }
        out
    }
}

fn members(set: &Set, n: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for x in 0..n {
        if set[x] {
            out.push(x as u32 + 1);
        }
    }
    out
}
