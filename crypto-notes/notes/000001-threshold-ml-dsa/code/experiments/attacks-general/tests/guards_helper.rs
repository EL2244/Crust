//! Faults at a helper of a repair in Rime (specs/rime-variants.md, section 4), on the compiled crate at 2 of 3.
//! Party 1 helps the new device of party 2, both honest, on a true confirmation. Party 3 is corrupt and lacks the seed
//! of one piece. The adversary sees each parcel, asks for it again on this one confirmation as often as it likes, aims
//! faults at places that it knows, and in some rows cuts the power of the helper. It has the key if its own device of
//! party 1 signs beside party 3 for the stock verifiers. The test (V27) has two parts: a second forming of the parcel,
//! and then the mac of the seeds. The host with its mark is a model, and so are the three wordings of its duty that
//! leave a case out.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[allow(dead_code)]
#[path = "../../../rime/tests/common/mod.rs"]
mod common;
#[path = "guards/strike.rs"]
mod strike;

use attacks_general::report;
use harness::seed::Seeds;
use harness::{Meter, stock};
use kem::Set::MlKem1024;
use mldsa::Xof;
use rime::{Abort, Signer, Suite};
use std::ops::Range;
use strike::{END, Place, apart, struck};

#[global_allocator]
static ALLOCATOR: strike::Paged = strike::Paged;

const CT: usize = 1568;
/// A copy of 64 bytes or fewer ends within this many instructions.
const SPAN: usize = 64;

fn hk(tag: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut head = format!("rime/keygen/{tag}").into_bytes();
    head.resize(64, 0);
    let mut sponge = Xof::shake256().with(&head);
    for part in parts {
        sponge.absorb(&(part.len() as u64).to_le_bytes());
        sponge.absorb(part);
    }
    let mut out = vec![0; len];
    sponge.finish().squeeze(&mut out);
    out
}

fn wrap(key: &[u8], gid: &[u8], i: u16, p: u16, ct: &[u8], x: &[u8]) -> Vec<u8> {
    let seed = hk("wrap", &[key, gid, &i.to_le_bytes(), &p.to_le_bytes(), ct], 64);
    hk("pad", &[&seed], x.len()).iter().zip(x).map(|(a, b)| a ^ b).collect()
}

fn keys() -> (Vec<u8>, Vec<common::Party>) {
    common::keygen(&mut Meter::new(3), Suite::Seeded65, false, 2, 3, Seeds::Fixed("helper")).unwrap()
}

/// The public data, party 3 and a device of the adversary.
struct Adversary {
    description: Vec<u8>,
    data: Vec<u8>,
    gid: [u8; 64],
    parties: Vec<common::Party>,
    device: [u8; 32],
    ek: Vec<u8>,
}

impl Adversary {
    /// The seed in a parcel of party 1 for party 2, if the coins of its ciphertext are these.
    fn on_coins(&self, parcel: &[u8], ek: &[u8], coins: &[u8]) -> Option<Vec<u8>> {
        let (ct, key) = kem::encapsulate(MlKem1024, ek, coins[..32].try_into().unwrap())?;
        (ct == parcel[2..2 + CT]).then(|| wrap(&key[..], &self.gid, 1, 2, &ct, &parcel[2 + CT..]))
    }

    /// The two readings of one parcel: on a seed of zeros, and under a key of zeros, where v shows the coins.
    fn read(&self, parcel: &[u8], ek: &[u8]) -> Option<Vec<u8>> {
        let coins = hk("repair", &[&[0; 32], &self.gid, &[1, 0], &[2, 0], ek], 64);
        let v = &parcel[2 + CT - 160..2 + CT];
        let five = |j: usize| (0..5).map(|b| (v[(5 * j + b) / 8] >> ((5 * j + b) % 8) & 1) << b).sum::<u8>();
        let byte = |i: usize| (0..8).map(|b| u8::from((8..24).contains(&five(8 * i + b))) << b).sum::<u8>();
        let shown: Vec<u8> = (0..32).map(byte).collect();
        self.on_coins(parcel, ek, &coins).or_else(|| self.on_coins(parcel, &[0; CT], &shown))
    }

    /// Whether this seed of the missing piece makes the device a party 1 that signs beside party 3.
    fn forges(&mut self, seed: &[u8]) -> bool {
        let own = self.parties[2].signer.as_ref().unwrap().repair_parcel(&self.gid, 1, &self.ek).unwrap();
        let (ct, key) = kem::encapsulate(MlKem1024, &self.ek, &[5; 32]).unwrap();
        let made = [&[2, 0], &ct[..], &wrap(&key[..], &self.gid, 2, 1, &ct, seed)].concat();
        let (d, data) = (&self.description, &self.data);
        let Ok(boxed) = Signer::take_parcels(&self.device, d, data, &self.gid, 1, &[own, made]) else {
            return false;
        };
        self.parties[0].signer = Some(Signer::recover_repaired(&self.device, d, data, 1, &boxed).unwrap());
        let seeds = Seeds::Fixed("forgery");
        let made = common::sign_made(&mut Meter::new(3), data, &mut self.parties, &[0, 2], 1, seeds).unwrap();
        self.parties[0].signer = None;
        stock::verifies(&made.pk, b"", &made.message, &made.signature)
    }
}

/// Party 1, with the places of its own seed and of the seed that party 3 lacks, and the key of the new device.
struct Helper {
    signer: Signer,
    seed: Place,
    hidden: Place,
    ek: Vec<u8>,
}

fn stage() -> (Helper, Adversary) {
    let (data, mut parties) = keys();
    let description = parties[0].description.clone();
    let acks: Vec<_> =
        parties.iter().map(|p| p.signer.as_ref().unwrap().acknowledge(&[1; 32]).unwrap()).collect();
    let confirmed = rime::confirm(&description, &data, &acks).unwrap();
    let (gid, ek) = rime::repair_key(&[8; 32], &description, &confirmed, 2).unwrap();
    let own = parties[0].seed;
    let signer = apart(|| Signer::recover(&own, &description, &data).unwrap());
    let mac = |seeds: &[u8]| hk("mac", &[&own, &gid, &[1, 0], seeds], 64);
    let seed = Place::block(32, |b| b == own);
    let hidden = Place::block(64, |b| data.windows(64).any(|w| w == mac(b))).part(32..64);
    for honest in &mut parties[..2] {
        (honest.seed, honest.signer) = ([0; 32], None);
    }
    let device = [9; 32];
    let theirs = rime::repair_key(&device, &description, &confirmed, 1).unwrap().1;
    (Helper { signer, seed, hidden, ek }, Adversary { description, data, gid, parties, device, ek: theirs })
}

fn verdict(parcel: &Result<Vec<u8>, Abort>) -> &'static str {
    if parcel.is_ok() { "the parcel leaves" } else { "refused" }
}

#[test]
fn one_fault_at_a_helper() {
    let _alone = strike::alone();
    let (helper, mut adversary) = stage();
    let mut play = |name: &str, reads: Range<usize>, ek: &[u8], expected: bool| {
        let call = || helper.signer.repair_parcel(&adversary.gid, 2, ek);
        let (parcel, count) = struck(helper.seed, &[0; 32], reads, SPAN, call);
        let seed = parcel.as_ref().ok().and_then(|parcel| adversary.read(parcel, &helper.ek));
        let key = seed.is_some_and(|seed| adversary.forges(&seed));
        report(name, key, expected, &format!("{}, {count} reads of the own seed", verdict(&parcel)));
    };
    play("control, no fault", 0..0, &helper.ek, false);
    play("the own seed reads as zeros in the first forming", 1..2, &helper.ek, false);
    play("the own seed reads as zeros in the second forming", 2..3, &helper.ek, false);
    play("the own seed reads as zeros to the end of the call", 1..END, &helper.ek, false);
    play("the own seed reads as zeros in both formings, and is whole after them", 1..3, &helper.ek, true);
    play("the key of the device turns to zeros after the confirmation", 0..0, &[0; CT], false);
}

/// How a host words the duty to stop after a failed test.
#[derive(Clone, Copy, PartialEq)]
enum Duty {
    /// It refuses where the mark stands and else writes it before the call. Only this call takes it back.
    Printed,
    /// It writes the mark after the failure.
    After,
    /// It does not say that a mark which stands bars a call.
    NoBar,
    /// It takes the mark back after any refusal but that of the test, its own among them.
    AnyRefusal,
}

struct Host {
    duty: Duty,
    mark: bool,
}

impl Host {
    /// One request. Under cut the power fails once the call has ended with no parcel, and the host starts again.
    fn help(&mut self, call: impl FnOnce() -> Result<Vec<u8>, Abort>, cut: bool) -> Option<Vec<u8>> {
        if self.mark && self.duty != Duty::NoBar {
            self.mark = self.duty != Duty::AnyRefusal;
            return None;
        }
        self.mark = self.duty != Duty::After;
        let parcel = call();
        if parcel.is_ok() || !cut {
            self.mark = parcel == Err(Abort::Nobody);
        }
        parcel.ok()
    }
}

#[test]
fn faults_on_single_bits_beside_a_host_that_stops() {
    let _alone = strike::alone();
    let (helper, mut adversary) = stage();
    let mut play = |name: &str, duty: Duty, until: usize, cut: bool, cleared: bool, expected: bool| {
        let (mut host, mut guess, mut bits, mut refused) = (Host { duty, mark: false }, [0u8; 32], 0, 0);
        let call = || helper.signer.repair_parcel(&adversary.gid, 2, &helper.ek);
        let sound = host.help(call, cut);
        while bits < 256 {
            // The fault clears one bit from the first read on. A bit that was set changes or stops the parcel.
            let mut bytes = helper.hidden.bytes();
            bytes[bits / 8] &= !(1 << (bits % 8));
            let parcel = host.help(|| struck(helper.hidden, &bytes, 1..until, SPAN, call).0, cut);
            guess[bits / 8] |= u8::from(parcel != sound) << (bits % 8);
            (bits, refused) = (bits + 1, refused + usize::from(parcel.is_none()));
            host.mark &= !cleared;
            if parcel != sound && host.help(call, cut).or_else(|| host.help(call, cut)).is_none() {
                break;
            }
        }
        let lasts =
            if until == END { "faults to the end of each call" } else { "faults over both formings alone" };
        report(
            &format!("{lasts}, {name}"),
            adversary.forges(&guess),
            expected,
            &format!("{bits} of 256 bits read, {refused} refused"),
        );
    };
    play("the duty as printed", Duty::Printed, END, true, false, false);
    play(
        "the mark is written after the failure, and the power fails first",
        Duty::After,
        END,
        true,
        false,
        true,
    );
    play("control, the power stays", Duty::After, END, false, false, false);
    play("a mark that stands bars no call", Duty::NoBar, END, false, false, true);
    play("each refusal takes the mark back", Duty::AnyRefusal, END, false, false, true);
    play("the duty as printed, and a person clears each mark", Duty::Printed, END, false, true, true);
    play("the duty as printed", Duty::Printed, 3, false, false, true);
}
