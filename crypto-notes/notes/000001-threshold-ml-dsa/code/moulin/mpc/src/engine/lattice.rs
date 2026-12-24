//! The lattice engine: a party's state, the fields of each step, and the steps from upload to check.
use super::multiply::{self, Pairs};
use super::openings::{self, Openings};
use super::params::*;
use super::project::{self, Links, Pass, Projector, SPANS};
use super::relations::{
    Challenge, Fields, Values, cut, cut_form, key_step, key_terms, own_terms, split, uncut, unpack,
};
use super::sample::{Big, Draws, Long, Short, interval, narrow, residues, small, wide};
use super::{Data, Engine, KeyPad, Setting, Step, products_field};
use crate::channel::Landed;
use crate::crs::Crs;
use crate::error::{Abort, check, due};
use crate::field::Fp;
use crate::layout::Layout;
use crate::program::Program;
use crate::ring::{BASE, ESCROW, Factor, I192, Modulus, N, PRIMES, Residues, slots};
use crate::secret::Secret;
use crate::toss::Coin;
use crate::wire::{Field, Route, Vector};

/// The lengths of Ua, Ub, Ca and Cb, and the degrees of their entries.
const LENGTHS: [usize; 4] = [RANK * ESCROW, 2 * N, N, LOW * BASE];
const DEGREES: [usize; 4] = [ESCROW, ESCROW, N, BASE];
/// Small values lie below 2^6 in size, and masks below 2^13.
const SMALL_BITS: u32 = 6;
const MASK_BITS: u32 = RESPONSE_BITS - 1;

/// The engine of the specification, at one party.
pub struct Lattice {
    setting: Setting,
    /// The secrets of the upload: the values of the maps, the errors e_2 to e_5, e_0 and e_1, the phases, ym,
    /// what Cm commits to, and the interval masks iv.
    own: Values,
    errors: [Short; 4],
    e0: Short,
    e1: Short,
    phases: Short,
    ym: Long,
    committed: Residues,
    iv: Big,
    /// os and on, with the interval masks that hide them.
    os: Short,
    on: Short,
    iv_lk: Big,
    iv_fk: Big,
    /// The masks of the final check.
    masks: Values,
    error_masks: [Short; 4],
    /// What the replies gave: the summed fields, Ko and ms, toss 1, the claims' maps and toss 3.
    sums: Fields,
    ct: Vec<Residues>,
    ko: Residues,
    ms: Vec<i64>,
    /// These four lie in boxes, so that an empty place holds no old bytes of the stack.
    toss: Option<Box<Coin>>,
    links: Option<Box<Links>>,
    openings: Option<Box<Openings>>,
    challenge: Option<Box<Challenge>>,
    /// The reply to the commit step: the claims, the first moves of Ua by place and of Ub, Ca, Cb and Ko, and
    /// those of the claims.
    claims: Vec<Residues>,
    moves: Vec<Residues>,
    claim_moves: Vec<Residues>,
    /// For tests: a change of the masks once they are drawn, as a party with a long mask would make.
    #[cfg(test)]
    widen: fn(&mut Values),
}

/// A vector of the upload's secrets, or of their masks.
fn vector(draws: &Draws, name: &str, masks: bool, count: usize) -> Short {
    if masks { narrow(draws, name, 1, MASK, count) } else { small(draws, name, 0, count) }
}

/// All values of the maps but lk, and the errors e_2 to e_5, or their masks.
fn draw(setting: &Setting, draws: &Draws, masks: bool) -> (Values, [Short; 4]) {
    let mut x = Values::default();
    for place in 0..setting.parties.len() {
        x.rk.push(if place == setting.place {
            vector(draws, "rk", masks, LENGTHS[0])
        } else {
            Short::default()
        });
    }
    (x.sk, x.uk) = (vector(draws, "sk", masks, N), vector(draws, "uk", masks, N));
    (x.ck, x.cn) = (vector(draws, "ck", masks, N), vector(draws, "cn", masks, LOW * BASE));
    x.bits = if masks { MASK_BITS } else { SMALL_BITS };
    let (e2, e3) = (vector(draws, "e2", masks, LENGTHS[0]), vector(draws, "e3", masks, LENGTHS[1]));
    (x, [e2, e3, vector(draws, "e4", masks, LENGTHS[2]), vector(draws, "e5", masks, LENGTHS[3])])
}

/// What Cm commits to: ym, and then gm with the constant terms 0 for linking claims and lm for opening
/// claims.
fn committed(draws: &Draws, ym: &[i128], lm: &[I192]) -> Residues {
    let (mut out, gm) =
        (Residues::zero(Modulus::Q1, LOW * BASE), residues(draws, "gm", 0, Modulus::Q1, CLAIMS * BASE));
    for g in 0..4 {
        let row = out.row_mut(g);
        for i in 0..YM * BASE {
            row[i] = PRIMES[g].of_wide(ym[i]);
        }
        row[YM * BASE..].copy_from_slice(gm.row(g));
        for c in 0..CLAIMS {
            row[BASE * (YM + c)] = if c < LINKS { 0 } else { PRIMES[g].of_big(lm[c - LINKS]) };
        }
    }
    out
}

/// The bytes of a map plus its error, from minus the map.
fn sent(negated: &Residues, error: &Residues) -> Vec<u8> {
    let mut field = error.clone();
    field.sub(negated);
    field.write()
}

/// The phase of ciphertext k, and the bytes of the ciphertext over prime 0.
fn encrypt(crs: &Crs, draws: &Draws, sk: &Factor, k: usize) -> (Short, Vec<u8>) {
    let (mut sample, mut phase, first) = (crs.a(k).times(sk), narrow(draws, "nz", k, NOISE, N), PRIMES[0]);
    for i in 0..N {
        phase[i] = phase[i].wrapping_sub(first.centre(first.add(first.of(phase[i]), sample.row(0)[i])));
    }
    sample.add_integers(&phase);
    let mut rest = sample.slice(Modulus::Rest, 0, N);
    rest.scale(OVER_FIRST);
    (phase, rest.write())
}

/// The inverse of prime 0 modulo the product of the other three.
const OVER_FIRST: I192 = I192([0xdb95_1cf4_80e7_35c8, 0x3_dd82_9907_5e90, 0]);

fn less(mut x: Short, y: &[i64]) -> Short {
    for i in 0..x.len() {
        x[i] = x[i].wrapping_sub(y[i]);
    }
    x
}

fn plus_interval(mut x: Short, iv: &[I192]) -> Short {
    for i in 0..x.len() {
        x[i] = x[i].wrapping_add(iv[i].low_i64());
    }
    x
}

/// The 36 claims from the links of the three projections and the opening claims, each plus its entry of Cm.
fn claims_of(links: &[Residues], openings: &Residues, cm: &Residues) -> Vec<Residues> {
    let mut claims = Vec::new();
    for c in 0..CLAIMS {
        let mut claim = cm.slice(claim_modulus(c), BASE * (YM + c), BASE);
        if c < LINKS {
            claim.add(&links[c / LINKS_EACH].slice(claim.modulus, BASE * (c % LINKS_EACH), BASE));
        } else {
            claim.add(&openings.slice(claim.modulus, BASE * (c - LINKS), BASE));
        }
        claims.push(claim);
    }
    claims
}

/// One entry of projected list i on one input, as integers or as residues.
fn pass_integers(pass: &mut Pass, i: usize, values: &[i64]) {
    for span in 0..values.len() / SPANS[i] {
        pass.next_span();
        pass.add_integers(0, values, SPANS[i] * span);
    }
}

fn pass_residues(pass: &mut Pass, i: usize, values: &Residues) {
    for span in 0..values.len / SPANS[i] {
        pass.next_span();
        pass.add(0, values, SPANS[i] * span);
    }
}

/// One entry on two inputs: the party's own integers, and the secret side on the masks.
fn pass_both(pass: &mut Pass, i: usize, own: &[i64], masked: &Residues) {
    for span in 0..own.len() / SPANS[i] {
        pass.next_span();
        pass.add_integers(0, own, SPANS[i] * span);
        pass.add(1, masked, SPANS[i] * span);
    }
}

/// A response mask + ch v, and all ones if a value passes the bound.
fn response(ch: &Challenge, secret: &[i64], mask: &[i64], degree: usize) -> (Short, u64) {
    let (mut z, mut outside) = (ch.times(secret, degree), 0);
    for i in 0..z.len() {
        z[i] = z[i].wrapping_add(mask[i]);
        outside |= I192::from_i64(z[i]).above(RESPONSE_BOUND);
    }
    (z, outside)
}

/// All ones if some iv - ch v leaves the inner range (E4).
fn leaves(ch: &Challenge, iv: &[I192], v: &[i64]) -> u64 {
    let (shift, mut outside) = (ch.times(v, N), 0);
    for i in 0..N {
        outside |= KEY_INTERVAL.outside(iv[i].sub(I192::from_i64(shift[i])));
    }
    outside
}

fn write_response(z: &[i64]) -> Vec<u8> {
    let (mut values, mut out) = (vec![0; z.len()], Vec::new());
    for i in 0..z.len() {
        values[i] = z[i].wrapping_add(1 << MASK_BITS) as u64;
    }
    ct::open_slice(&values);
    Vector::integers(z.len(), RESPONSE_BITS).write_words(&mut out, &values);
    out
}

/// The sum of this many parties' responses, and whether it keeps its bound.
fn read_response(form: Vector, bytes: &[u8], parties: usize) -> (Short, bool) {
    let (words, bound) = (form.read_words(bytes), RESPONSE_BOUND.mul_u64(parties as u64));
    let (mut z, mut holds) = (Secret::new(vec![0; form.count]), true);
    for i in 0..form.count {
        let value = words[i] as i64 - ((parties as i64) << MASK_BITS);
        z[i] = value;
        holds &= I192::from_i64(value).above(bound) == 0;
    }
    (z, holds)
}

/// A first move plus what its field holds beyond the map, split at the gap.
fn relation(first: &Residues, beyond: &Residues, gap: I192, bound: I192, error: I192) -> (Vec<i64>, bool) {
    let mut sum = first.clone();
    sum.add(beyond);
    split(&sum, gap, bound, error)
}

/// E1's bound on the opened joint key's quotient by its gap and on its rest: |S| b_key.
fn key_bound(parties: usize) -> I192 {
    KEY_STEP_BOUND.mul_u64(parties as u64)
}

fn summed(modulus: Modulus, count: usize) -> Field {
    Field::new(Route::Summed, &modulus.vectors(count))
}

fn push_claims(fields: &mut Vec<Field>) {
    for c in 0..CLAIMS {
        fields.push(summed(claim_modulus(c), BASE));
    }
}

fn read_claims(landed: &Landed, at: usize) -> Vec<Residues> {
    let mut claims = Vec::new();
    for c in 0..CLAIMS {
        claims.push(Residues::read(claim_modulus(c), BASE, landed.common(at + c)));
    }
    claims
}

/// Ua, or its first move, of each place.
fn read_listed(landed: &Landed, at: usize) -> Vec<Residues> {
    let mut listed = Vec::new();
    for place in 0..landed.senders(at) {
        listed.push(Residues::read(Modulus::Q3, LENGTHS[0], landed.entry(at, place)));
    }
    listed
}

impl Lattice {
    /// The party's three projections, plus ym.
    fn projections(&self, toss: &Coin) -> Long {
        let (mut out, place) = (self.ym.clone(), self.setting.place);
        let mut projector = Projector::new(toss, 0);
        projector.add(&self.phases);
        projector.finish(&mut out[..ROWS]);
        projector = Projector::new(toss, 1);
        projector.add(&self.own.sk);
        projector.add(&self.own.uk);
        projector.add(&self.e0);
        projector.add(&self.e1);
        projector.finish(&mut out[ROWS..2 * ROWS]);
        projector = Projector::new(toss, 2);
        projector.skip(2 * LENGTHS[0] * place);
        projector.add(&self.own.rk[place]);
        projector.add(&self.errors[0]);
        projector.skip(2 * LENGTHS[0] * (self.setting.parties.len() - 1 - place));
        projector.add(&self.errors[1]);
        projector.finish(&mut out[2 * ROWS..]);
        out
    }

    /// The links of projection i on the party's own values and on the secret side of the masks.
    fn link_own(&self, crs: &Crs, links: &Links, negated: &Fields, i: usize) -> Vec<Residues> {
        let (mut pass, modulus, place) = (links.pass(i, 2), LINK_MODULI[i], self.setting.place);
        pass.add(0, &self.committed, ROWS * i);
        pass.add(1, &negated.cm, ROWS * i);
        if i == 0 {
            let minus_sk = Factor::new(N, &less(Secret::new(vec![0; N]), &self.masks.sk), MASK_BITS);
            for k in 0..self.ct.len() {
                pass_both(&mut pass, 0, &self.phases[N * k..N * (k + 1)], &crs.a(k).times(&minus_sk));
            }
        } else if i == 1 {
            pass_both(&mut pass, 1, &self.own.sk, &Residues::of(modulus, &self.masks.sk));
            pass_both(&mut pass, 1, &self.own.uk, &Residues::of(modulus, &self.masks.uk));
            pass_both(&mut pass, 1, &self.e0, &negated.ka);
            pass_both(&mut pass, 1, &self.e1, &negated.kb);
        } else {
            pass.skip(2 * LENGTHS[0] * place);
            pass_both(&mut pass, 2, &self.own.rk[place], &Residues::of(modulus, &self.masks.rk[place]));
            pass_both(&mut pass, 2, &self.errors[0], &negated.ua[place]);
            pass.skip(2 * LENGTHS[0] * (self.setting.parties.len() - 1 - place));
            pass_both(&mut pass, 2, &self.errors[1], &negated.ub);
        }
        pass.finish()
    }

    /// The links of projection i on the responses z and on ch times the fields less their maps on z.
    fn link_responses(
        &self,
        crs: &Crs,
        links: &Links,
        ch: &Challenge,
        z: &Values,
        beyond: &Fields,
        i: usize,
    ) -> Vec<Residues> {
        let mut pass = links.pass(i, 1);
        pass.add(0, &beyond.cm, ROWS * i);
        if i == 0 {
            let sk = Factor::new(N, &z.sk, z.bits);
            for k in 0..self.ct.len() {
                let mut phase = ch.times_residues(&self.ct[k], N);
                phase.sub(&crs.a(k).times(&sk));
                pass_residues(&mut pass, 0, &phase);
            }
        } else if i == 1 {
            pass_integers(&mut pass, 1, &z.sk);
            pass_integers(&mut pass, 1, &z.uk);
            pass_residues(&mut pass, 1, &beyond.ka);
            pass_residues(&mut pass, 1, &beyond.kb);
        } else {
            for place in 0..z.rk.len() {
                pass_integers(&mut pass, 2, &z.rk[place]);
                pass_residues(&mut pass, 2, &beyond.ua[place]);
            }
            pass_residues(&mut pass, 2, &beyond.ub);
        }
        pass.finish()
    }

    /// E5 on the relations. It gives all responses, and ch times the fields less their maps on these.
    fn relations(
        &self,
        crs: &Crs,
        ch: &Challenge,
        landed: &Landed,
        at: usize,
    ) -> Result<(Values, Fields), Abort> {
        let (parties, form, mut z) = (self.setting.parties.len(), landed.forms(at + 1)[0], Values::default());
        let (ck, mut holds) = read_response(form, landed.common(at + 1), parties);
        for place in 0..parties {
            let listed = Vector::integers(LENGTHS[0], RESPONSE_BITS);
            let (rk, short) = read_response(listed, landed.entry(at, place), 1);
            z.rk.push(rk);
            holds &= short;
        }
        // Factor takes the responses within 2^(bits - 1), which E5's bound on them gives, so they pass it first.
        check(Abort::Response, holds)?;
        (z.ck, z.bits) = (ck, form.bits - 1);
        let (mut beyond, bound) = (self.sums.times(ch), RESPONSE_BOUND.mul_u64(parties as u64));
        beyond.sub_open_terms(&self.setting, crs, &z);
        for place in 0..parties {
            holds &= relation(&self.moves[place], &beyond.ua[place], THETA, I192::ZERO, RESPONSE_BOUND).1;
        }
        let (pack, ub) = relation(&self.moves[parties], &beyond.ub, THETA, bound, bound);
        let (_, ca) = relation(&self.moves[parties + 1], &beyond.ca, THETA, I192::ZERO, bound);
        let (cn, cb) = relation(&self.moves[parties + 2], &beyond.cb, THETA, bound, bound);
        check(Abort::Response, holds && ub && ca && cb)?;
        ((z.sk, z.uk), z.cn) = (unpack(&pack), Secret::new(cn));
        let (mut ko, key) = (ch.times_residues(&self.ko, N), KEY_RESPONSE_BOUND.mul_u64(parties as u64));
        ko.sub(&key_terms(&self.sums.ka, &self.sums.kb, &z));
        let (lk, holds) = relation(&self.moves[parties + 3], &ko, UPSILON, key, key);
        check(Abort::Response, holds)?;
        z.lk = Secret::new(lk);
        beyond.sub_gap_terms(crs, &z);
        Ok((z, beyond))
    }
}

impl Engine for Lattice {
    fn fields(step: Step, layout: &Layout, parties: usize) -> Vec<Field> {
        let (listed, mut fields) = (Field::new(Route::Listed, &Modulus::Q3.vectors(LENGTHS[0])), Vec::new());
        match step {
            Step::Upload => {
                fields.push(listed);
                for _ in 0..layout.ciphertexts() {
                    fields.push(summed(Modulus::Rest, N));
                }
                fields.push(summed(Modulus::Q2, N));
                fields.push(summed(Modulus::Q2, N));
                for i in 1..4 {
                    fields.push(summed(Modulus::Q3, LENGTHS[i]));
                }
                fields.push(summed(Modulus::Q1, LOW * BASE));
            }
            Step::JointKey => fields.push(Field::new(Route::Summed, &[cut_form(KEY_CUT)])),
            Step::Multiply => {
                fields.push(products_field(layout, parties, multiply::form(parties)));
                for i in 0..3 {
                    fields.push(Field::new(Route::Summed, &[project::form(i)]));
                }
            }
            Step::Commit => {
                push_claims(&mut fields);
                fields.push(listed);
                for i in 1..4 {
                    fields.push(summed(Modulus::Q3, LENGTHS[i]));
                }
                fields.push(Field::new(Route::Summed, &[cut_form(KEY_MASK_CUT)]));
                push_claims(&mut fields);
            }
            Step::Respond => {
                fields.push(Field::new(Route::Listed, &[Vector::integers(LENGTHS[0], RESPONSE_BITS)]));
                fields.push(Field::new(Route::Summed, &[Vector::integers(N, RESPONSE_BITS)]));
            }
        }
        fields
    }

    fn upload(crs: &Crs, setting: Setting, draws: Draws) -> (Self, Data, Secret<Vec<Fp>>) {
        let ((own, errors), place, count) =
            (draw(&setting, &draws, false), setting.place, setting.layout.ciphertexts());
        let (e0, e1, mut ym) = (small(&draws, "e0", 0, N), small(&draws, "e1", 0, N), Long::default());
        for i in 0..3 {
            ym.extend_from_slice(&wide(&draws, "ym", i, PROJECTION_MASKS[i], ROWS));
        }
        let (iv, lm) = openings::masks(&draws);
        let (committed, negated) = (committed(&draws, &ym, &lm), Fields::negated_maps(&setting, crs, &own));
        let mut data = vec![sent(&negated.ua[place], &Residues::of(Modulus::Q3, &errors[0]))];
        let (mut phases, sk) =
            (Secret::new(Vec::with_capacity(N * count)), Factor::new(N, &own.sk, own.bits));
        let mut shares = Secret::new(Vec::with_capacity(N * count));
        for k in 0..count {
            let (phase, bytes) = encrypt(crs, &draws, &sk, k);
            data.push(bytes);
            shares.extend_from_slice(&slots(&phase));
            phases.extend_from_slice(&phase);
        }
        data.push(sent(&negated.ka, &Residues::of(Modulus::Q2, &e0)));
        data.push(sent(&negated.kb, &Residues::of(Modulus::Q2, &e1)));
        data.push(sent(&negated.ub, &Residues::of(Modulus::Q3, &errors[1])));
        data.push(sent(&negated.ca, &Residues::of(Modulus::Q3, &errors[2])));
        data.push(sent(&negated.cb, &Residues::of(Modulus::Q3, &errors[3])));
        data.push(sent(&negated.cm, &committed));
        let engine = Self {
            setting,
            own,
            errors,
            e0,
            e1,
            phases,
            ym,
            committed,
            iv,
            os: Short::default(),
            on: Short::default(),
            iv_lk: Big::default(),
            iv_fk: Big::default(),
            masks: Values::default(),
            error_masks: [Short::default(), Short::default(), Short::default(), Short::default()],
            #[cfg(test)]
            widen: |_| (),
            sums: Fields::empty(),
            ct: Vec::new(),
            ko: Residues::empty(),
            ms: Vec::new(),
            toss: None,
            links: None,
            openings: None,
            challenge: None,
            claims: Vec::new(),
            moves: Vec::new(),
            claim_moves: Vec::new(),
        };
        (engine, data, shares)
    }

    fn joint_key(&mut self, landed: &Landed, at: usize, draws: Draws, pad: &KeyPad) -> Data {
        let count = self.setting.layout.ciphertexts();
        for k in 0..count {
            let (rest, mut ct) = (landed.common(at + 1 + k), Residues::zero(Modulus::Q1, N));
            let over_first = Residues::read(Modulus::Rest, N, rest);
            for g in 1..4 {
                ct.row_mut(g).copy_from_slice(over_first.row(g));
            }
            ct.scale(I192::from_i64(PRIMES[0].value as i64));
            self.ct.push(ct);
        }
        self.sums = Fields {
            ua: read_listed(landed, at),
            ka: Residues::read(Modulus::Q2, N, landed.common(at + count + 1)),
            kb: Residues::read(Modulus::Q2, N, landed.common(at + count + 2)),
            ub: Residues::read(Modulus::Q3, LENGTHS[1], landed.common(at + count + 3)),
            ca: Residues::read(Modulus::Q3, LENGTHS[2], landed.common(at + count + 4)),
            cb: Residues::read(Modulus::Q3, LENGTHS[3], landed.common(at + count + 5)),
            cm: Residues::read(Modulus::Q1, LOW * BASE, landed.common(at + count + 6)),
        };
        (self.os, self.on) = own_terms(&self.own, &self.e0, &self.e1);
        self.own.lk = less(narrow(&draws, "lk", 0, KEY, N), &self.os);
        let mut ko = key_step(&self.sums, &self.own, &less(narrow(&draws, "fk", 0, KEY, N), &self.on));
        ko.add(&pad.0);
        vec![cut(&ko, KEY_CUT)]
    }

    fn multiply(
        &mut self,
        crs: &Crs,
        landed: &Landed,
        at: usize,
        toss: &Coin,
        draws: Draws,
    ) -> Result<(Data, Secret<Vec<Fp>>), Abort> {
        self.ko = uncut(KEY_CUT, landed.forms(at)[0], landed.common(at));
        let bound = key_bound(self.setting.parties.len());
        let (ms, holds) = split(&self.ko, UPSILON, bound, bound);
        check(Abort::JointKey, holds)?;
        let projections = project::write(&self.projections(toss))?;
        let added = if self.setting.place == 0 { ms.clone() } else { vec![0; N] };
        let pairs = Pairs::new(self.setting.place, &self.own.sk, &less(Secret::new(added), &self.own.lk));
        let (products, shares) = multiply::send(&self.setting, crs, &draws, &self.ct, &self.phases, pairs);
        let mut data = vec![products];
        for i in 0..3 {
            data.push(projections[i].clone());
        }
        (self.ms, self.toss, self.ym) = (ms, Some(Box::new(toss.clone())), Long::default());
        Ok((data, shares))
    }

    fn slots(parties: usize, sums: &[u64]) -> Vec<Fp> {
        multiply::decode(parties, sums)
    }

    fn projected(&mut self, landed: &Landed, at: usize) -> Result<(), Abort> {
        let (parties, mut projections) = (self.setting.parties.len(), Vec::new());
        for i in 0..3 {
            project::read(
                i,
                landed.forms(at + 1 + i)[0],
                landed.common(at + 1 + i),
                parties,
                &mut projections,
            );
        }
        self.links = Some(Box::new(Links::new(*due(self.toss.take())?, projections, parties)?));
        Ok(())
    }

    fn commit(&mut self, crs: &Crs, toss: &Coin, program: &Program, draws: Draws) -> Result<Data, Abort> {
        let (mut links, place) = (*due(self.links.take())?, self.setting.place);
        links.weigh(toss);
        let (openings, od) =
            Openings::new(&self.setting, crs, toss, program, &self.ct, &self.ms, &self.phases);
        openings::test_own(&self.iv, &od)?;
        (self.masks, self.error_masks) = draw(&self.setting, &draws, true);
        self.iv_lk = interval(&draws, "lk", 1, KEY_INTERVAL, N);
        self.iv_fk = interval(&draws, "fk", 1, KEY_INTERVAL, N);
        self.masks.lk = plus_interval(narrow(&draws, "lk", 2, KEY_MASK, N), &self.iv_lk);
        let fk = plus_interval(narrow(&draws, "fk", 2, KEY_MASK, N), &self.iv_fk);
        #[cfg(test)]
        (self.widen)(&mut self.masks);
        let negated = Fields::negated_maps(&self.setting, crs, &self.masks);
        let (mut own, mut masked) = (Vec::new(), Vec::new());
        for i in 0..3 {
            let both = self.link_own(crs, &links, &negated, i);
            own.push(both[0].clone());
            masked.push(both[1].clone());
        }
        let claims = claims_of(&own, &openings.on(&self.own.lk, &self.own.sk), &self.committed);
        let moves = claims_of(&masked, &openings.on(&self.masks.lk, &self.masks.sk), &negated.cm);
        let mut data = Vec::new();
        for c in 0..CLAIMS {
            data.push(claims[c].write());
        }
        data.push(sent(&negated.ua[place], &Residues::of(Modulus::Q3, &self.error_masks[0])));
        data.push(sent(&negated.ub, &Residues::of(Modulus::Q3, &self.error_masks[1])));
        data.push(sent(&negated.ca, &Residues::of(Modulus::Q3, &self.error_masks[2])));
        data.push(sent(&negated.cb, &Residues::of(Modulus::Q3, &self.error_masks[3])));
        data.push(cut(&key_step(&self.sums, &self.masks, &fk), KEY_MASK_CUT));
        for c in 0..CLAIMS {
            data.push(moves[c].write());
        }
        (self.links, self.openings, self.phases) =
            (Some(Box::new(links)), Some(Box::new(openings)), Short::default());
        Ok(data)
    }

    fn respond(&mut self, landed: &Landed, at: usize, toss: &Coin) -> Result<Data, Abort> {
        let (ch, place) = (Challenge::new(toss), self.setting.place);
        self.claims = read_claims(landed, at);
        self.moves = read_listed(landed, at + CLAIMS);
        for i in 1..4 {
            self.moves.push(Residues::read(Modulus::Q3, LENGTHS[i], landed.common(at + CLAIMS + i)));
        }
        self.moves.push(uncut(
            KEY_MASK_CUT,
            landed.forms(at + CLAIMS + 4)[0],
            landed.common(at + CLAIMS + 4),
        ));
        self.claim_moves = read_claims(landed, at + CLAIMS + 5);
        let (rk, rk_outside) = response(&ch, &self.own.rk[place], &self.masks.rk[place], ESCROW);
        let (ck, ck_outside) = response(&ch, &self.own.ck, &self.masks.ck, N);
        let mut outside = leaves(&ch, &self.iv_lk, &self.os) | leaves(&ch, &self.iv_fk, &self.on);
        outside |= rk_outside | ck_outside | response(&ch, &self.own.cn, &self.masks.cn, BASE).1;
        outside |= response(&ch, &self.own.sk, &self.masks.sk, N).1
            | response(&ch, &self.own.uk, &self.masks.uk, N).1;
        for i in 0..4 {
            outside |= response(&ch, &self.errors[i], &self.error_masks[i], DEGREES[i]).1;
        }
        check(Abort::OwnResponse, ct::open(core::hint::black_box(outside)) == 0)?;
        self.challenge = Some(Box::new(ch));
        Ok(vec![write_response(&rk), write_response(&ck)])
    }

    fn check(mut self, crs: &Crs, landed: &Landed, at: usize) -> Result<(), Abort> {
        let (links, openings, ch) =
            (due(self.links.take())?, due(self.openings.take())?, *due(self.challenge.take())?);
        let (z, beyond) = self.relations(crs, &ch, landed, at)?;
        // A claim is linear over the base subring, so one pass gives ch times its public side plus its secret
        // side on z.
        let (mut linked, mut holds) = (Vec::new(), true);
        for i in 0..3 {
            linked.push(self.link_responses(crs, &links, &ch, &z, &beyond, i)[0].clone());
        }
        let maps = claims_of(&linked, &openings.on(&z.lk, &z.sk), &beyond.cm);
        for c in 0..CLAIMS {
            let mut left = ch.times_residues(&self.claims[c], BASE);
            left.add(&self.claim_moves[c]);
            holds &= left.same(&maps[c]);
        }
        check(Abort::Claim, holds)?;
        links.test(&self.claims)?;
        openings.test(&self.claims[LINKS..], self.setting.parties.len())
    }
}

// The build for long sessions does not export this engine.
#[cfg(feature = "carries")]
#[allow(dead_code)]
pub mod carried;
#[cfg(test)]
mod tests;
