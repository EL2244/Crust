//! Step V4: gathering finalize votes into one signature. All data are public but for the receiver's coins.
use crate::decode::{evaluate, nearest};
use crate::lock::{Tally, value_at};
use crate::notarization::{Challenge, Opened};
use crate::setting::Setting;
use crate::table::Table;
use crate::{Abort, Digest, FINAL_LEN, SALT_LEN, label};
use mldsa::ring::{add, sub};
use quorum_lock::field::Elem;
use range_keys::share::{blend, inner, sub_values};
use range_keys::wire::{get_values, put_values};

/// A prime above each number of guesses in a group, which spreads their order.
const STRIDE: usize = 10007;

/// The finalize votes on one message.
pub struct Shares {
    dig: Digest,
    /// The rows so far.
    pub tally: Tally,
    /// The values under their pads, and without them once the party is in clear.
    values: Vec<Vec<u32>>,
    clear: Vec<bool>,
    /// The sets of voters on one polynomial that gave no signature.
    failed: Vec<Vec<u32>>,
    /// How often a polynomial has met T voters.
    met: usize,
    /// The number of shares at which all guesses have failed.
    spent: usize,
    /// The decodings made so far.
    pub decodings: usize,
}

/// Adds X^g to z, for g below 512.
fn add_power(z: &mut [u32; 256], g: usize) {
    z[g % 256] = if g >= 256 { sub(z[g % 256], 1) } else { add(z[g % 256], 1) };
}

/// Steps to the next rising choice of g numbers below m, and tells whether there is one.
fn advance(choice: &mut [usize; 4], g: usize, m: usize) -> bool {
    let mut k = g;
    while k > 0 && choice[k - 1] == m - g + k - 1 {
        k -= 1;
    }
    if k == 0 {
        return false;
    }
    choice[k - 1] += 1;
    for j in k..g {
        choice[j] = choice[j - 1] + 1;
    }
    true
}

/// All choices of g numbers below m, for g up to 4 and up to m.
fn choices(g: usize, m: usize) -> Vec<[usize; 4]> {
    let mut choice = [0, 1, 2, 3];
    let mut out = Vec::new();
    let mut more = true;
    while more {
        out.push(choice);
        more = advance(&mut choice, g, m);
    }
    out
}

fn shuffle(points: &mut [u32], draws: &[u32]) {
    for k in 0..points.len() {
        let pick = k + draws[k] as usize % (points.len() - k);
        points.swap(k, pick);
    }
}

/// The points without the g chosen members of a group, or none if the group is too small. Member c of group r stands
/// at place r + c groups.
fn without(points: &[u32], choice: &[usize; 4], g: usize, group: usize, groups: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut next = 0;
    for k in 0..points.len() {
        if next < g && k == group + groups * choice[next] {
            next += 1;
        } else {
            out.push(points[k]);
        }
    }
    if next == g { out } else { Vec::new() }
}

/// The points that lie on p, in rising order. mixed holds a value for each party.
fn fitting(p: &[u32], clear: &[bool], mixed: &[u32]) -> Vec<u32> {
    let mut out = Vec::new();
    for i in 0..clear.len() {
        if clear[i] && evaluate(p, i as u32 + 1) == mixed[i] {
            out.push(i as u32 + 1);
        }
    }
    out
}

impl Shares {
    /// No vote yet.
    pub fn new(setting: &Setting, tab: &Digest, message: &[u8]) -> Shares {
        let dig = label::digest(tab, message);
        let mut values = Vec::new();
        for _ in 0..setting.n {
            values.push(Vec::new());
        }
        let tally = Tally::new(setting, 1, &dig);
        Shares {
            dig,
            tally,
            values,
            clear: vec![false; setting.n],
            failed: Vec::new(),
            met: 0,
            spent: 0,
            decodings: 0,
        }
    }

    /// Takes the vote of party i from its authenticated link.
    pub fn add(&mut self, setting: &Setting, i: usize, vote: &[u8]) -> Result<(), Abort> {
        if vote.len() != setting.second_len() {
            return Err(Abort::Malformed);
        }
        let values = match get_values(&vote[vote.len() - setting.share_len()..], 256 * setting.groups) {
            Ok(values) => values,
            Err(_) => return Err(Abort::Malformed),
        };
        self.tally.add(setting, i, vote)?;
        self.values[i - 1] = values;
        Ok(())
    }

    /// Takes the pads off the shares of these voters, whose check passes.
    fn uncover(&mut self, setting: &Setting, keys: &[Elem], points: &[u32]) {
        for k in 0..points.len() {
            let i = points[k] as usize;
            if !self.clear[i - 1] {
                let pad = label::pad(&self.dig, i as u8, &value_at(keys, i), 256 * setting.groups);
                sub_values(&mut self.values[i - 1], &pad);
                self.clear[i - 1] = true;
            }
        }
    }

    /// The voters whose check passes, in the order given.
    fn ranked(&mut self, order: &[usize]) -> Vec<u32> {
        let mut left = Vec::new();
        for i in 0..self.clear.len() {
            left.push(self.tally.fits(i + 1));
        }
        let mut out = Vec::new();
        for k in 0..order.len() {
            if order[k] >= 1 && order[k] <= left.len() && left[order[k] - 1] {
                left[order[k] - 1] = false;
                out.push(order[k] as u32);
            }
        }
        for i in 0..left.len() {
            if left[i] {
                out.push(i as u32 + 1);
            }
        }
        out
    }

    /// Interpolates the shares of the first e + 1 points, adds the shift and sets the hints.
    fn sign(&self, table: &Table, opened: &Opened, ch: &Challenge, points: &[u32]) -> Option<Vec<u8>> {
        let s = &table.setting;
        let mut rows = Vec::new();
        for k in 0..s.degree + 1 {
            rows.push(self.values[points[k] as usize - 1].clone());
        }
        let mut z = [[0; 256]; 5];
        for r in 0..5 {
            let weights = s.weights(&points[..s.degree + 1], s.slot(r % s.slots));
            z[r].copy_from_slice(&blend(&rows, &weights, 256 * (r / s.slots), 256));
        }
        add_power(&mut z[0], ch.entry.shift as usize % 512);
        add_power(&mut z[1], ch.entry.shift as usize / 512);
        let key = &table.keys[ch.place / table.terms.span];
        let mut out = vec![0; FINAL_LEN];
        out[..SALT_LEN].copy_from_slice(&opened.salt);
        let made = key.assemble_for(&ch.c, &ch.c_tilde, &z, &ch.entry.w1, &mut out[SALT_LEN..]);
        if made && key.verify_mu(&ch.mu, &out[SALT_LEN..]) { Some(out) } else { None }
    }

    /// The round, then the shares in clear, each behind the number of its voter.
    fn shown(&self, round: u8) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(round);
        for i in 0..self.clear.len() {
            if self.clear[i] {
                out.push(i as u8 + 1);
                put_values(&mut out, &self.values[i]);
            }
        }
        out
    }

    /// One value for each share in clear, under these weights.
    fn mixed(&self, setting: &Setting, weights: &[u32]) -> Vec<u32> {
        let mut out = vec![0; setting.n];
        for i in 0..setting.n {
            if self.clear[i] {
                out[i] = inner(&self.values[i], &weights[..256 * setting.groups]);
            }
        }
        out
    }

    /// Whether these voters hold a set of e + 1 whose shares gave no signature.
    fn tried(&self, fit: &[u32]) -> bool {
        let mut found = false;
        for k in 0..self.failed.len() {
            if covers(fit, &self.failed[k]) {
                found = true;
            }
        }
        found
    }

    /// The voters on the polynomial that the kept points give.
    fn decode(&mut self, s: &Setting, kept: &[u32], mixed: &[u32]) -> Vec<u32> {
        if kept.is_empty() {
            return Vec::new();
        }
        let mut y = Vec::new();
        for k in 0..kept.len() {
            y.push(mixed[kept[k] as usize - 1]);
        }
        self.decodings += 1;
        match nearest(s, kept, &y, s.degree) {
            Some(p) => fitting(&p, &self.clear, mixed),
            None => Vec::new(),
        }
    }

    /// The signature from T or more voters on one polynomial, unless they have failed before.
    fn attempt(&mut self, table: &Table, opened: &Opened, ch: &Challenge, fit: &[u32]) -> Option<Vec<u8>> {
        if fit.len() < table.setting.t {
            return None;
        }
        self.met += 1;
        if self.tried(fit) {
            return None;
        }
        let made = self.sign(table, opened, ch, fit);
        if made.is_none() {
            self.failed.push(fit[..table.setting.degree + 1].to_vec());
        }
        made
    }

    /// Erases g points and decodes the rest, first without the least trusted points. Beside T true points stand
    /// t others. In fewer than t / (g - 1) groups one group holds g of them, so the choices within groups suffice.
    fn guess(
        &mut self,
        table: &Table,
        opened: &Opened,
        ch: &Challenge,
        coins: &[u8; 32],
        round: u8,
        mut points: Vec<u32>,
    ) -> Option<(Vec<u8>, Vec<u32>)> {
        let s = &table.setting;
        let all = points.len();
        let g = (all + s.degree + 1).saturating_sub(2 * s.t);
        let draws = label::private(coins, &self.dig, &self.shown(round), 256 * s.groups + all);
        let mixed = self.mixed(s, &draws);
        let groups = if g < 2 { all } else { (all - s.t - 1) / (g - 1) };
        let within = choices(g, (all + groups - 1) / groups);
        let mut fit = self.decode(s, &points[..all - g], &mixed);
        let mut made = self.attempt(table, opened, ch, &fit);
        shuffle(&mut points, &draws[256 * s.groups..]);
        let mut k = 0;
        // No other polynomial can fit T points if this one misses too few.
        while g > 0 && made.is_none() && fit.len() + s.t <= all + s.degree && k < groups * within.len() {
            let choice = within[k / groups * STRIDE % within.len()];
            fit = self.decode(s, &without(&points, &choice, g, k % groups, groups), &mixed);
            made = self.attempt(table, opened, ch, &fit);
            k += 1;
        }
        Some((made?, fit))
    }

    /// The finalization, and the voters whose share missed the decoded polynomial, which proves nothing against them.
    /// The order lists the parties, the most trusted first. The coins are the receiver's secret. A call searches once
    /// for each number of shares, and finds T true ones if they are in.
    pub fn assemble(
        &mut self,
        table: &Table,
        opened: &Opened,
        coins: &[u8; 32],
        order: &[usize],
    ) -> Option<(Vec<u8>, Vec<usize>)> {
        let s = &table.setting;
        if opened.dig != self.dig || opened.tab != table.tab {
            return None;
        }
        let keys = self.tally.open(s, order)?.to_vec();
        let ch = match opened.challenge(table) {
            Ok(ch) => ch,
            Err(_) => return None,
        };
        let points = self.ranked(order);
        if points.len() == self.spent {
            return None;
        }
        self.uncover(s, &keys, &points[..s.degree + 1]);
        if let Some(signature) = self.sign(table, opened, &ch, &points) {
            return Some((signature, Vec::new()));
        }
        self.uncover(s, &keys, &points);
        let (all, met) = (points.len(), self.met);
        let mut found = self.guess(table, opened, &ch, coins, 0, points.clone());
        // A false share passes one mix with chance 1/q, and then spoils the true polynomial.
        if found.is_none() && self.met > met {
            found = self.guess(table, opened, &ch, coins, 1, points);
        }
        match found {
            Some((signature, fit)) => Some((signature, self.outside(&fit))),
            None => {
                self.spent = all;
                None
            }
        }
    }

    fn outside(&self, fit: &[u32]) -> Vec<usize> {
        let mut left = self.clear.clone();
        for k in 0..fit.len() {
            left[fit[k] as usize - 1] = false;
        }
        let mut out = Vec::new();
        for i in 0..left.len() {
            if left[i] {
                out.push(i + 1);
            }
        }
        out
    }
}

/// Whether the rising list whole holds each entry of the rising list part.
fn covers(whole: &[u32], part: &[u32]) -> bool {
    let mut next = 0;
    for k in 0..whole.len() {
        if next < part.len() && whole[k] == part[next] {
            next += 1;
        }
    }
    next == part.len()
}
