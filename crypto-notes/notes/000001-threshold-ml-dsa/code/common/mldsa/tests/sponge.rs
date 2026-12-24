//! The sponge against published answers and another library.
mod common;
use common::{Coins, hex};
use mldsa::Xof;
use sha3::Digest;

fn first(x: Xof, n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    x.finish().squeeze(&mut out);
    out
}

/// The digests come from Python's hashlib (vectors/sponge.py), over inputs of 0 to 399 bytes and outputs 200 bytes longer.
#[test]
fn shake_meets_another_library() {
    for (make, want) in [
        (Xof::shake128 as fn() -> Xof, "ad13fb819406c47a4861b6914892d1af818d72deac4cc42cc066cfb155d1dd96"),
        (Xof::shake256, "6f02934042cfb2069b407741c28112c01fbfb036495137e6250295dffd4e2989"),
    ] {
        let mut all = Xof::sha3_256();
        for n in 0..400usize {
            let m: Vec<u8> = (0..n).map(|i| (7 * i + n) as u8).collect();
            all.absorb(&first(make().with(&m), n + 200));
        }
        assert_eq!(all.digest32().to_vec(), hex(want));
    }
}

#[test]
fn sha3_meets_another_library() {
    let mut coins = Coins::new("test/sha3");
    for n in 0..400 {
        let m = coins.bytes(n);
        assert_eq!(Xof::sha3_256().with(&m).digest32()[..], sha3::Sha3_256::digest(&m)[..]);
        assert_eq!(Xof::sha3_512().with(&m).digest64()[..], sha3::Sha3_512::digest(&m)[..]);
    }
}

#[test]
fn any_split_of_input_and_output_gives_the_same_bytes() {
    let mut coins = Coins::new("test/split");
    for _ in 0..300 {
        let n = coins.below(700) as usize;
        let m = coins.bytes(n);
        let whole = first(Xof::shake256().with(&m), 500);
        let mut x = Xof::shake256();
        let mut at = 0;
        while at < n {
            let step = (coins.below(40) as usize).min(n - at);
            x.absorb(&m[at..at + step]);
            at += step;
        }
        let mut s = x.finish();
        let mut out = Vec::new();
        while out.len() < 500 {
            if coins.below(3) == 0 {
                out.push(s.byte());
            } else {
                let mut part = vec![0; (coins.below(150) as usize).min(500 - out.len())];
                s.squeeze(&mut part);
                out.extend(part);
            }
        }
        assert_eq!(out, whole);
    }
}

/// NIST's samples for SP 800-185 (cSHAKE256 sample 3, KMACXOF256 sample 4) and RFC 9861's first vectors.
#[test]
fn derived_functions_meet_published_samples() {
    let x = Xof::labelled(b"Email Signature").with(&[0, 1, 2, 3]);
    assert_eq!(
        first(x, 64),
        hex("d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd1\
             64020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c")
    );
    let key: Vec<u8> = (0x40..0x60).collect();
    let mut out = [0; 64];
    Xof::kmac256(&key, b"My Tagged Application").with(&[0, 1, 2, 3]).finish_kmac_xof().squeeze(&mut out);
    assert_eq!(
        out.to_vec(),
        hex("1755133f1534752aad0748f2c706fb5c784512cab835cd15676b16c0c6647fa9\
             6faa7af634a0bf8ff6df39374fa00fad9a39e322a7c92065a64eb1fb0801eb2b")
    );
    assert_eq!(
        first(Xof::turbo_shake128(0x1f), 32),
        hex("1e415f1c5983aff2169217277d17bb538cd945a397ddec541f1ce41af2c1b74c")
    );
    assert_eq!(
        first(Xof::turbo_shake256(0x1f), 64),
        hex("367a329dafea871c7802ec67f905ae13c57695dc2c6663c61035f59a18f8e7db\
             11edc0e12e91ea60eb6b32df06dd7f002fbafabb6e13ec1cc20d995547600db0")
    );
    assert_eq!(first(Xof::cshake256(b"", b"").with(b"a"), 32), first(Xof::shake256().with(b"a"), 32));
}

#[test]
fn long_strings_are_framed_with_longer_lengths() {
    for (x, want) in [(0u64, "0100"), (255, "01ff"), (256, "020100"), (u64::MAX, "08ffffffffffffffff")] {
        let mut a = Xof::shake256();
        a.absorb_number(x);
        assert_eq!(a.digest32(), Xof::shake256().with(&hex(want)).digest32());
    }
}

/// Strings of 0 to 299 bytes meet each end of a block in bytepad. The digest comes from vectors/sponge.py, which is
/// written from SP 800-185.
#[test]
fn padded_strings_of_each_length_meet_a_second_program() {
    let mut all = Xof::sha3_256();
    for n in 0..300usize {
        let s = vec![n as u8; n];
        all.absorb(&first(Xof::cshake256(b"N", &s).with(b"x"), 32));
        let mut out = [0; 32];
        Xof::kmac256(&s, b"S").with(b"x").finish_kmac_xof().squeeze(&mut out);
        all.absorb(&out);
    }
    assert_eq!(
        all.digest32().to_vec(),
        hex("bc5006d4bf4e14e3cd4a2fa142322826d2ca623a0cd7c565227ba6587159def7")
    );
}

#[test]
#[should_panic]
fn the_empty_label_is_refused() {
    Xof::labelled(b"");
}
