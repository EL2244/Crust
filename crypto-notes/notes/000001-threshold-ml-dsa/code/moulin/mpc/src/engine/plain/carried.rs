//! The plain engine on the wire form of carries, for fast tests of this form. All parties can compute all digits, and
//! place 0 holds each product plus what its carry takes away.
use super::*;
use crate::carries;
use crate::engine::Carried;

/// The insecure engine with carries, at one party.
pub struct PlainCarried(Plain);

/// The digit of a place at coefficient k. Any public rule serves, and this one makes the carries vary with k.
fn digit(place: usize, k: usize, parties: usize) -> usize {
    (k * k / 7 + (k + 3) * place) % parties
}

impl Engine for PlainCarried {
    const CARRIES: bool = true;

    fn fields(step: Step, layout: &Layout, parties: usize) -> Vec<Field> {
        match step {
            Step::Multiply => vec![carries::field(layout, parties)],
            _ => Plain::fields(step, layout, parties),
        }
    }

    fn upload(crs: &Crs, setting: Setting, draws: Draws) -> (Self, Data, Secret<Vec<Fp>>) {
        let (engine, data, shares) = Plain::upload(crs, setting, draws);
        (Self(engine), data, shares)
    }

    fn joint_key(&mut self, landed: &Landed, at: usize, draws: Draws, pad: &KeyPad) -> Data {
        self.0.joint_key(landed, at, draws, pad)
    }

    fn multiply(
        &mut self,
        _: &Crs,
        _: &Landed,
        _: usize,
        _: &Coin,
        _: Draws,
    ) -> Result<(Data, Secret<Vec<Fp>>), Abort> {
        let setting = &self.0.setting;
        let (products, parties) = (setting.layout.products(), setting.parties.len());
        let (mut digits, mut carried) = (Vec::new(), Vec::new());
        for k in 0..products.len() {
            digits.push(digit(setting.place, k, parties) as u8);
            let sum: usize = (0..parties).map(|place| digit(place, k, parties)).sum();
            carried.push(sum.div_ceil(parties) as u64);
        }
        let mut shares = Secret::new(vec![Fp::ZERO; products.len()]);
        if setting.place == 0 {
            let wrapped = Self::slots(parties, &carried);
            for k in 0..products.len() {
                shares[k] = self.0.values[products.start + k] + wrapped[k];
            }
        }
        let mut field = Vec::new();
        carries::write(&mut field, &digits, parties);
        Ok((vec![field], shares))
    }

    fn slots(parties: usize, carries: &[u64]) -> Vec<Fp> {
        Carried::slots(parties, carries)
    }

    fn projected(&mut self, _: &Landed, _: usize) -> Result<(), Abort> {
        Ok(())
    }

    fn commit(&mut self, crs: &Crs, toss: &Coin, program: &Program, draws: Draws) -> Result<Data, Abort> {
        self.0.commit(crs, toss, program, draws)
    }

    fn respond(&mut self, landed: &Landed, at: usize, toss: &Coin) -> Result<Data, Abort> {
        self.0.respond(landed, at, toss)
    }

    fn check(self, crs: &Crs, landed: &Landed, at: usize) -> Result<(), Abort> {
        self.0.check(crs, landed, at)
    }
}
