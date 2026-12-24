//! Substitutes for harness::seed, with each seed following from the secret input of the operation.
#[derive(Clone, Copy)]
pub struct Seeds(pub [u8; 32]);

impl Seeds {
    pub fn get<const N: usize>(self, purpose: &str, party: usize, counter: u64) -> [u8; N] {
        let mut seed = [0; N];
        let parts = [&self.0, purpose.as_bytes(), &party.to_le_bytes(), &counter.to_le_bytes()];
        seed_engine::hash::oracle("ct", &parts).squeeze(&mut seed);
        seed
    }
}
