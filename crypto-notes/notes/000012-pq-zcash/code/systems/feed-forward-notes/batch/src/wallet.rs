//! The wallet's side of a session: steps 1 to 8 of Section F.1.

use crate::field::*;
use crate::note::*;
use crate::oracle::*;
use crate::params::*;
use crate::relation::*;
use crate::seed_tree::*;
use crate::table::*;
use crate::transcript::*;
use crate::wire::*;

/// A payment with two inputs, named by family and note, and two outputs.
#[derive(Clone)]
pub struct Payment {
    pub inputs: [(usize, usize); 2],
    pub outputs: [(Invoice, u64); 2],
    pub exit: u64,
    pub memo: Vec<u8>,
}

#[derive(Clone)]
pub struct Input {
    pub note: Note,
    /// the number of its tree among the session's trees
    pub tree: usize,
    pub label: u8,
    pub corrections: [L; LANES],
    pub v: [L; LANES],
    /// the entries of F_l that fold with the note's, and the note's place among them
    neighbors: Vec<L>,
    place: usize,
}

#[derive(Clone)]
pub struct Spend {
    pub p: Params,
    pub prefix: Prefix,
    pub payment: Payment,
    /// family, copy and tree
    pub trees: Vec<(usize, usize, SeedTree)>,
    pub inputs: Vec<Input>,
    pub statement: Statement,
    pub sd: Digest,
    pub f: Vec<L>,
    pub f_prime: Vec<L>,
    pub f0: Vec<u64>,
    pub salts: Vec<[u64; 2]>,
    pub slot: usize,
    pub link: Link,
    pub linked: Option<Linked>,
    pub sent: Messages,
    /// the challenges that the wallet has answered
    pub heard: Challenges,
    pub round: usize,
    /// For tests: a cheat goes on with a false witness, and a wallet may leave before a round.
    pub honest: bool,
    pub leaves_at: usize,
}

pub fn set_digits(value: u64, wires: &mut [L]) {
    (0..DIGITS).for_each(|i| wires[i] = fp(if i + 1 < DIGITS { value >> (4 * i) & 15 } else { value >> (4 * i) }));
}

/// The coefficients in X of the extension of table at e + X e'. An honest wallet's e has only bits.
fn table_on_line(table: &[L], e: &[L], e_prime: &[L]) -> Vec<L> {
    let mut now = table.to_vec();
    for l in 0..e.len() {
        let w = l + 1;
        let mut next = vec![ZERO; now.len() / (2 * w) * (w + 1)];
        for (pair, out) in now.chunks_exact(2 * w).zip(next.chunks_exact_mut(w + 1)) {
            let ((a, b), mut carry) = (pair.split_at(w), ZERO);
            for j in 0..w {
                out[j] = carry
                    + match e[l] {
                        ZERO => a[j],
                        ONE => b[j],
                        x => a[j] + x * (b[j] - a[j]),
                    };
                carry = e_prime[l] * (b[j] - a[j]);
            }
            out[w] = carry;
        }
        now = next;
    }
    now
}

impl Spend {
    /// Fixes the statement and the witness, on the first unopened tree of each family.
    pub fn new(p: &Params, wallet: &mut Wallet, payment: Payment, prefix: Prefix, table: &Table) -> Spend {
        let mut coins = coins(&wallet.coins.words());
        let (mut trees, mut inputs) = (vec![], vec![]);
        for (family, n) in payment.inputs {
            let fam = &wallet.families[family];
            if !trees.iter().any(|t: &(usize, usize, SeedTree)| t.0 == family) {
                let (iv, root) = fam.trees[fam.opened];
                trees.push((family, fam.opened, SeedTree::from_root(iv, root)));
            }
            let (tree, label, note) = (trees.len() - 1, fam.labels[fam.opened][n], fam.notes[n].clone());
            let (corrections, v) = trees[tree].2.commit(label, &note.mu);
            inputs.push(Input { note, tree, label, corrections, v, neighbors: vec![], place: 0 });
        }
        let named = |i: &Input| (i.note.h, i.note.position[trees[i.tree].1], x_of(&i.note.h));
        let statement = Statement {
            sigma: coins.words(),
            inputs: [named(&inputs[0]), named(&inputs[1])],
            exit: payment.exit,
            memo: payment.memo.clone(),
        };
        // The zone, the pads and the masks omega keep their uniform values.
        let (mut f, masks) = (coins.exts(p.wires), statement.masks());
        for (i, input) in inputs.iter().enumerate() {
            let (w, (mut index, value)) = (p.input(i), input.note.credit.expect("a credited note"));
            f[w.v..w.mu].copy_from_slice(&input.v);
            f[w.mu..w.chi].copy_from_slice(&input.note.mu);
            f[w.chi..w.mask].copy_from_slice(&table.row(index, prefix.rows)[..3]);
            f[w.mask] = masks.input[i];
            for l in 0..FOLDS {
                f[w.beta + l] = fp((index % p.folds[l]) as u64);
                index /= p.folds[l];
            }
            (0..p.top_bits).for_each(|b| f[w.e + b] = fp((index >> b & 1) as u64));
            set_digits(value, &mut f[w.digits..]);
        }
        for (o, (invoice, value)) in payment.outputs.iter().enumerate() {
            set_digits(*value, &mut f[p.output(o)..]);
            (0..3).for_each(|c| f[p.output(o) + DIGITS + c] = invoice.alpha[c] + masks.output[o][c]);
        }
        Spend {
            p: p.clone(),
            prefix,
            payment,
            trees,
            inputs,
            sd: statement.digest(),
            statement,
            f,
            f_prime: coins.exts(p.wires),
            f0: (0..p.wires + p.multiplier).map(|_| coins.fp()).collect(),
            salts: (0..p.positions).map(|_| coins.words()).collect(),
            slot: 0,
            link: Link { r: coins.words(), ..Default::default() },
            linked: None,
            sent: Default::default(),
            heard: Default::default(),
            round: 0,
            honest: true,
            leaves_at: usize::MAX,
        }
    }

    /// Each round is answered once and in order.
    fn turn(&mut self, round: usize) -> Option<()> {
        (round == self.round && round < self.leaves_at).then(|| self.round += 1)
    }

    /// f_1, ..., f_4
    fn coordinates(&self) -> [Vec<u64>; 4] {
        let part = |v: &[L], c: usize| v.iter().map(|x| [x.0, x.1][c]).collect();
        [part(&self.f, 0), part(&self.f, 1), part(&self.f_prime, 0), part(&self.f_prime, 1)]
    }

    /// Step 1: the leaves.
    pub fn commit(&self) -> Vec<Digest> {
        let c = self.coordinates();
        let a = self.p.encoders[0].encode(&[&c[0], &c[1], &c[2], &c[3]]);
        let b = self.p.encoders[1].encode(&[&self.f0]);
        leaves(&self.sd, self.p.positions, |x| (x, ([a[0][x], a[1][x], a[2][x], a[3][x], b[0][x]], self.salts[x])))
    }

    /// Step 2: z = f_0 + sum of c_l f_l.
    pub fn test_degrees(&mut self, ch: &Challenges) -> Option<Vec<L>> {
        self.turn(0)?;
        self.heard.multipliers = ch.multipliers.clone();
        let f = self.coordinates();
        let coefficient = |i: usize| {
            let mut s = Sum::default();
            for j in (i + 1).saturating_sub(self.p.wires)..=i.min(self.p.multiplier) {
                (0..4).for_each(|l| s.mac(ch.multipliers[l][j], f[l][i - j]));
            }
            fp(add(s.value(), self.f0[i]))
        };
        self.sent[Z] = (0..self.f0.len()).map(coefficient).collect();
        Some(self.sent[Z].clone())
    }

    /// Step 3: the masked outputs, the wallet's own challenge and the fingerprints.
    pub fn link(&mut self, ch: &Challenges, slot: usize) -> Option<Link> {
        self.turn(1)?;
        (self.heard.st2, self.heard.chi, self.heard.rho0, self.slot) = (ch.st2, ch.chi, ch.rho0, slot);
        let masks = self.statement.masks();
        for (o, (invoice, value)) in self.payment.outputs.iter().enumerate() {
            let row = row_on(&invoice.alpha, *value, &ch.chi);
            let side = Side { tag: tag(&invoice.credit_key, &row), nonce: invoice.nonce };
            self.link.z[o] = std::array::from_fn(|c| row[3 + c] + masks.output[o][c]);
            self.link.side[o] = xor_side(&self.p, &side, &masks.side[o]);
        }
        self.link.grind(&self.p, ch, slot, &self.sd);
        let linked = self.link.challenge(&self.p, ch, slot, &self.sd).ok()?;
        for (i, input) in self.inputs.iter().enumerate() {
            let code = encode(&input.note.mu);
            let q: Vec<L> = (0..LANES).map(|j| input.v[j] + code[j] * linked.delta[j] as u64).collect();
            self.link.y[i] = linked.fingerprint(ch, &self.statement, i, masks.input[i], &q);
        }
        self.linked = Some(linked);
        Some(self.link.clone())
    }

    /// Step 4, for l = 0, 1, 2: the padded quotients. The wallet reads from the table only the
    /// rows that share the top bits of its own.
    pub fn fold(&mut self, ch: &Challenges, l: usize, table: &Table) -> Option<Vec<L>> {
        self.turn(2 + l)?;
        let (p, mut message) = (&self.p, vec![]);
        if l > 0 {
            self.heard.rho.push(ch.rho[l - 1]);
        }
        for (i, input) in self.inputs.iter_mut().enumerate() {
            if l == 0 {
                let index = input.note.credit?.0;
                input.place = index % p.block();
                let rows = (index - input.place..).take(p.block());
                input.neighbors = rows.map(|x| dot(&table.row(x, self.prefix.rows), &self.heard.rho0)).collect();
            } else {
                let weights = lagrange(p.folds[l - 1], ch.rho[l - 1]);
                input.neighbors = input.neighbors.chunks(weights.len()).map(|c| dot(c, &weights)).collect();
                input.place /= weights.len();
            }
            let beta = input.place % p.folds[l];
            let mut c = p.fold_coefficients[l].coefficients(&input.neighbors[input.place - beta..]);
            for j in (1..c.len() - 1).rev() {
                let carry = c[j + 1] * beta as u64;
                c[j] += carry;
            }
            message.extend(c[1..].iter().zip(&self.f[p.input(i).pads[l]..]).map(|(q, pad)| *q + *pad));
        }
        self.sent[1 + l] = message.clone();
        Some(message)
    }

    /// Step 5: Pi, after checking the aggregator's F_J against the wallet's sketch.
    pub fn combine(&mut self, ch: &Challenges, folded: &[L], sketch: &Sketch) -> Option<Vec<L>> {
        self.turn(2 + FOLDS)?;
        self.heard.rho.push(ch.rho[FOLDS - 1]);
        self.heard.lambda = ch.lambda.clone();
        let (p, ch) = (&self.p, &self.heard);
        if self.honest && !sketch.accepts(&sketch.fold(p, ch, self.prefix.rows), &[], folded) {
            return None;
        }
        let (relation, link) = (Relation::new(p, ch), &self.linked.as_ref()?.coefficients);
        let top = |v: &'_ [L], i: usize| v[p.input(i).e..][..p.top_bits].to_vec();
        let table: Vec<_> = (0..2).map(|i| table_on_line(folded, &top(&self.f, i), &top(&self.f_prime, i))).collect();
        // Gamma(f + x f') and the sum of x^j (omega_j + x omega'_j)
        let at = |x: u64| {
            let w: Vec<L> = self.f.iter().zip(&self.f_prime).map(|(a, b)| *a + *b * x).collect();
            let mut m = borrow(&self.sent);
            m[F_BAR] = &w;
            let lookups = ch.lambda[0] * horner(&table[0], fp(x)) + ch.lambda[1] * horner(&table[1], fp(x));
            let gamma = relation.gamma(&relation.read(m), link) + relation.public(&self.link) - lookups;
            (gamma, horner(&w[p.omega()..], fp(x)))
        };
        if self.honest && at(0).0 != ZERO {
            return None;
        }
        let values: Vec<L> = (1..=p.degree as u64).map(|x| (at(x), inv(x))).map(|((g, m), i)| g * i + m).collect();
        self.sent[PI] = p.pi_coefficients.coefficients(&values);
        Some(self.sent[PI].clone())
    }

    /// Step 6: f + zeta f'.
    pub fn show_wires(&mut self, ch: &Challenges) -> Option<Vec<L>> {
        self.turn(3 + FOLDS)?;
        self.heard.zeta = ch.zeta;
        self.sent[F_BAR] = self.f.iter().zip(&self.f_prime).map(|(a, b)| *a + ch.zeta * *b).collect();
        (ch.zeta != ZERO).then(|| self.sent[F_BAR].clone())
    }

    pub fn columns(&self, positions: &[usize]) -> Vec<Column> {
        let c = self.coordinates();
        let column = |&x: &usize| {
            let y = point(x, self.p.log_positions);
            ([&c[0], &c[1], &c[2], &c[3], &self.f0].map(|poly| horner_fp(poly, y)), self.salts[x])
        };
        positions.iter().map(column).collect()
    }

    /// Step 7: at most t columns.
    pub fn show_columns(&mut self, ch: &Challenges) -> Option<Vec<Column>> {
        self.turn(4 + FOLDS)?;
        self.heard.positions = ch.positions.clone();
        let allowed = ch.positions.len() <= self.p.shown && ch.positions.iter().all(|&x| x < self.p.positions);
        allowed.then(|| self.columns(&ch.positions))
    }

    /// The check of step 8, on the payee and the session part for this slot alone.
    pub fn check(&self, payee: &Digest, part: &[u8], height: usize) -> Res<()> {
        let p = &self.p;
        let linked = self.linked.as_ref().ok_or("no link")?;
        if self.slot >= p.slots() {
            return Err("no such slot");
        }
        if self.heard.positions.len() != p.shown || self.heard.positions.iter().any(|&x| x >= p.positions) {
            return Err("not the challenges that were answered");
        }
        let shown = self.columns(&self.heard.positions);
        let known = Known {
            set: &[self.slot],
            statements: vec![self.sd],
            messages: Some((0..MESSAGES).map(|o| vec![message_digest(o, &self.sent[o])]).collect()),
            links: &mut |_| Ok(vec![self.link.digest(p, linked)]),
            leaves: &|ch| leaves(&self.sd, p.shown, |i| (ch.positions[i], shown[i])).iter().map(|l| vec![*l]).collect(),
        };
        let mut r = Reader::new(part);
        let replayed = replay(p, &self.prefix, payee, known, &mut r)?;
        r.finish()?;
        if replayed.ch != self.heard {
            return Err("not the challenges that were answered");
        }
        if height > self.prefix.height + WINDOW / 2 {
            return Err("too late");
        }
        Ok(())
    }

    /// Step 8: checks the session, marks the trees and invoices, and releases the slot.
    pub fn release(&mut self, wallet: &mut Wallet, payee: &Digest, part: &[u8], height: usize) -> Res<Vec<u8>> {
        self.turn(5 + FOLDS).ok_or("out of turn")?;
        if self.honest {
            if self.p.checks(Check::StepEight) {
                self.check(payee, part, height)?;
            }
            if self.trees.iter().any(|t| wallet.families[t.0].opened != t.1) {
                return Err("tree already opened");
            }
            if self.inputs[0].note.h == self.inputs[1].note.h {
                return Err("one note twice");
            }
            let [a, b] = [0, 1].map(|o| self.payment.outputs[o].0.alpha);
            if a == b || wallet.paid.contains(&a) || wallet.paid.contains(&b) {
                return Err("invoice already paid");
            }
        }
        self.trees.iter().for_each(|t| wallet.families[t.0].opened = t.1 + 1);
        wallet.paid.extend(self.payment.outputs.iter().map(|o| o.0.alpha));
        Ok(self.opening(&self.linked.as_ref().unwrap().delta))
    }

    /// sigma, the exit, the message, the trees and the inputs
    pub fn opening(&self, delta: &Delta) -> Vec<u8> {
        let s = &self.statement;
        let mut b = vec![(self.trees.len() - 1) as u8 | (s.memo.len() as u8) << 1];
        b.extend([bytes(&s.sigma), &s.exit.to_le_bytes()[..7], &s.memo].concat());
        self.trees.iter().for_each(|t| b.extend(t.2.open(delta)));
        for (input, named) in self.inputs.iter().zip(&s.inputs) {
            b.push(input.label | named.1 << 4);
            b.extend(bytes(&input.corrections));
            b.extend(bytes(&input.note.copies.open(&[named.1 as usize])));
            if let Some(key) = &input.note.key {
                b.extend(bytes(&key.public()));
                b.extend(key.sign(&self.linked.as_ref().unwrap().ed));
            }
        }
        b
    }
}
