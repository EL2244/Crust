//! A worked example in the form that all crates here take. The protocol is the plainest one: each signer
//! signs alone under its own key, and the coordinator lists T signatures.
//!
//! `cargo run -p harness --example list` runs the demo, and `-- rows` prints benchmark rows.
use harness::meter::all;
use harness::seed::Seeds;
use harness::stock::{self, Set, Signer};
use harness::{Meter, Phase, Row, Setting, To, bench};

/// The library part: parties and a coordinator that map bytes to bytes.
mod protocol {
    use super::*;

    #[derive(Debug)]
    pub enum Abort {
        NoKey,
        TooLong,
        BadSignature,
    }

    pub struct Party(Option<Signer>);

    impl Party {
        pub fn new() -> Party {
            Party(None)
        }

        pub fn keygen(&mut self, seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
            Ok(self.0.insert(Signer::from_seed(Set::MlDsa65, seed)).public_key())
        }

        pub fn sign(&mut self, message: &[u8]) -> Result<Vec<u8>, Abort> {
            match &self.0 {
                Some(key) if message.len() <= 1024 => Ok(key.sign(b"", message)),
                Some(_) => Err(Abort::TooLong),
                None => Err(Abort::NoKey),
            }
        }
    }

    pub fn collect(
        keys: &[Vec<u8>],
        ids: &[usize],
        message: &[u8],
        sigs: &[Vec<u8>],
    ) -> Result<Vec<u8>, Abort> {
        let good = ids.iter().zip(sigs).all(|(&i, sig)| stock::ml_dsa(&keys[i], b"", message, sig));
        if good { Ok(sigs.concat()) } else { Err(Abort::BadSignature) }
    }
}

/// One run from fresh keys. Demo, tests and benchmark share such a function.
fn run(meter: &mut Meter, t: usize, n: usize, signatures: u64, seeds: Seeds) -> Result<usize, String> {
    let everyone: Vec<usize> = (0..n).collect();
    let mut parties: Vec<_> = (0..n).map(|_| protocol::Party::new()).collect();
    meter.begin(Phase::Keygen);
    let keys =
        meter.round(&everyone, &mut parties, To::All(&[]), |i, p, _| p.keygen(&seeds.get("key", i, 0)));
    let keys = all(keys).map_err(|e| format!("{e:?}"))?;
    meter.store(32);
    let mut size = 0;
    for count in 0..signatures {
        let (message, signers) = (count.to_le_bytes(), &everyone[..t]);
        meter.begin(Phase::Online);
        let sigs = meter.round(signers, &mut parties, To::All(&message), |_, p, m| p.sign(m));
        let sigs = all(sigs).map_err(|e| format!("{e:?}"))?;
        let list = meter.coordinator(|| protocol::collect(&keys, signers, &message, &sigs));
        size = list.map_err(|e| format!("{e:?}"))?.len();
        for (&i, sig) in signers.iter().zip(&sigs) {
            stock::assert_verifies(&keys[i], b"", &message, sig);
        }
        meter.signed();
    }
    Ok(size)
}

fn main() {
    if !std::env::args().any(|a| a == "rows") {
        let size = run(&mut Meter::new(3), 2, 3, 1, Seeds::Fresh).unwrap();
        println!("Two of three parties signed, and stock verifiers accept the list of {size} bytes.");
        let mut meter = Meter::new(3);
        meter.tamper(|hop, mut message| {
            if hop.phase == Phase::Online && hop.from_party && hop.party == 1 {
                message[0] ^= 1;
            }
            Some(message)
        });
        let refusal = run(&mut meter, 2, 3, 1, Seeds::Fixed("example")).unwrap_err();
        println!("With one reply altered, the coordinator stops: {refusal}.");
        return;
    }
    let (repeats, signatures) = if bench::quick() { (1, 2) } else { (5, 20) };
    for (t, n) in bench::cells(&bench::CELLS) {
        let setting = Setting::new(t, n, t - 1);
        let mut meters: Vec<_> = (0..repeats).map(|_| Meter::new(n)).collect();
        let mut size = 0;
        for (repeat, meter) in meters.iter_mut().enumerate() {
            size = run(meter, t, n, signatures, Seeds::Run(repeat as u64)).unwrap();
        }
        bench::report("example-list", &setting, &meters);
        Row::exact("example-list", &setting, "verify-bytes", size, "B").print();
    }
}
