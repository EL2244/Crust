//! A table, a ledger and some wallets, wired together without a network.

use crate::aggregator::*;
use crate::field::*;
use crate::note::*;
use crate::oracle::*;
use crate::params::*;
use crate::table::*;
use crate::validator::*;
use crate::wallet::*;
use crate::wire::Res;
use rayon::prelude::*;

pub const PAYEE: Digest = [5; 4];
/// The values of the two notes that fund a wallet.
pub const FUNDS: [u64; 2] = [1000, 234_567];

pub struct World {
    pub table: Table,
    /// what was posted beside the rows after the synthetic ones
    pub sides: Vec<Side>,
    pub ledger: Ledger,
    /// The wallets share one sketch, with blocks of the shape's length.
    pub sketch: Sketch,
    pub wallets: Vec<Wallet>,
    pub coins: Answer,
}

impl World {
    /// Starts from synthetic rows, 512 to a batch.
    pub fn new(allowed: Vec<Params>, rows: usize) -> World {
        let (p, mut coins) = (&allowed[0], coins(&[7; 4]));
        let synthetic = |i: usize| {
            let mut s = 2 * i as u64 + 1;
            [(); 3].map(|_| {
                let a = mul(s, 0x9e37_79b9_7f4a_7c15);
                s = mul(a ^ 1, a);
                L(a, s)
            })
        };
        let mut table = Table { chi: (0..rows.div_ceil(512)).map(|_| coins.triple()).collect(), ..Default::default() };
        table.z.reserve(rows + (1 << 16));
        table.z.par_extend((0..rows).into_par_iter().map(synthetic));
        table.chi_of = (0..rows).map(|i| (i / 512) as u32).collect();
        let log_block = p.block().ilog2() as usize;
        let mut sketch = |log_len| Sketch::new(&coins.words(), log_len, log_block + p.top_bits, &table);
        let (validator, wallet) = (sketch(log_block + p.contracted), sketch(log_block));
        let ledger = Ledger::new(allowed, validator, &table);
        World { table, sides: vec![], ledger, sketch: wallet, wallets: vec![], coins }
    }

    pub fn new_wallets(&mut self, n: usize) {
        self.wallets = (0..n).map(|_| Wallet::new(self.coins.words(), coins(&self.coins.words()))).collect();
    }

    pub fn append(&mut self, rows: &[Row], sides: &[Side]) -> usize {
        rows.iter().for_each(|r| self.table.push(r));
        self.sides.extend(sides);
        self.sketch.append(rows, self.ledger.oldest());
        self.table.len() - rows.len()
    }

    pub fn empty_blocks(&mut self, n: usize) {
        (0..n).for_each(|_| self.ledger.block(&[]));
    }

    /// Every wallet makes two notes, on one tree or two, and a mint pays them.
    pub fn fund(&mut self, one_tree: bool) -> Vec<[(usize, usize); 2]> {
        let seeded = self.ledger.allowed[0].seeded;
        let issue = |w: &mut Wallet| match one_tree {
            true => [w.issue(false, 2); 2].into_iter().zip(0..).collect::<Vec<_>>().try_into().unwrap(),
            false => [(w.issue(seeded, 1), 0), (w.issue(seeded, 1), 0)],
        };
        let notes: Vec<[(usize, usize); 2]> = self.wallets.par_iter_mut().map(issue).collect();
        let invoices: Vec<Invoice> = (0..2 * notes.len()).map(|i| self.invoice(i / 2, notes[i / 2][i % 2])).collect();
        let mints: Vec<_> = invoices.iter().enumerate().map(|(i, v)| (v.alpha, FUNDS[i % 2])).collect();
        let rows = self.ledger.mint(&mints).unwrap();
        let side = |(v, row): (&Invoice, &Row)| Side { tag: tag(&v.credit_key, row), nonce: v.nonce };
        let sides: Vec<Side> = invoices.iter().zip(&rows).map(side).collect();
        let first = self.append(&rows, &sides);
        (0..rows.len()).for_each(|i| self.wallets[i / 2].receive(first + i, &rows[i], &sides[i]));
        notes
    }

    pub fn invoice(&self, wallet: usize, (family, note): (usize, usize)) -> Invoice {
        self.wallets[wallet].families[family].notes[note].invoice.clone()
    }

    /// A payment to two invoices of strangers.
    pub fn payment(&mut self, inputs: [(usize, usize); 2], values: [u64; 2], exit: u64) -> Payment {
        let c = &mut self.coins;
        let outputs = values.map(|v| (Invoice { alpha: c.triple(), credit_key: c.words(), nonce: c.words() }, v));
        Payment { inputs, outputs, exit, memo: vec![] }
    }

    pub fn spend(&mut self, number: usize, wallet: usize, payment: Payment) -> Spend {
        Spend::new(&self.ledger.allowed[number], &mut self.wallets[wallet], payment, self.ledger.tip(), &self.table)
    }

    pub fn run(&self, spends: &mut [Spend], adversary: Adversary) -> Batch {
        Batch::run(&spends[0].p.clone(), PAYEE, &self.table, &self.sketch, spends, adversary)
    }

    /// Step 8 for the spend's slot, which belongs to the given wallet.
    pub fn release(&mut self, batch: &Batch, spend: &mut Spend, wallet: usize) -> Res<Vec<u8>> {
        let part = batch.part(&[spend.slot], true);
        spend.release(&mut self.wallets[wallet], &PAYEE, &part, self.ledger.tip().height)
    }

    /// An honest aggregator asks the slots that pass its check, and keeps the releases that match.
    pub fn releases(&mut self, batch: &Batch, spends: &mut [Spend]) -> Vec<(usize, Vec<u8>)> {
        let mut one = |i: usize| {
            batch.admits(i).ok()?;
            let release = self.release(batch, &mut spends[i], i).ok()?;
            batch.accepts(i, &release).is_ok().then_some((i, release))
        };
        (0..batch.p.slots()).filter_map(&mut one).collect()
    }

    /// Posts, and offers the new rows to all wallets.
    pub fn post(&mut self, posting: &[u8]) -> Res<Effect> {
        let effect = self.ledger.post(posting)?;
        let first = self.append(&effect.rows, &effect.sides);
        for (i, (row, side)) in effect.rows.iter().zip(&effect.sides).enumerate() {
            self.wallets.iter_mut().for_each(|w| w.receive(first + i, row, side));
        }
        Ok(effect)
    }
}
