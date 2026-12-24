//! Two guards of glaze-joined on the bytes of a deal, on the crate as built (row 207, 5 of 5, ML-DSA-87).
//! The deal refuses bytes that are all zero, as a failed source may leave them. The dealer's host hashes the bytes
//! with its name and the holders, so that a repeat hands no piece to another holder. A third duty has the host test
//! the bytes of the source before the hash. The host is a model. The adversary knows the names and deals again on a
//! guess of the bytes.
use attacks_general::report;
use glaze::fips::{Public, challenge, decompose, mu};
use glaze_joined::keys::{self, Entry, List};
use harness::stock;
use mldsa::Xof;

const NEVER: &[u8] = b"nobody approved this";

type Deal = (Public, Vec<Vec<Entry>>);

fn hashed(source: &[u8; 32], dealer: u8, holders: &str) -> [u8; 32] {
    Xof::shake256().with(source).with(&[dealer]).with(holders.as_bytes()).digest32()
}

/// A dealer's host, with or without the hash and the test before it.
fn deal(source: &[u8; 32], dealer: u8, holders: &str, hash: bool, test: bool) -> Option<Deal> {
    if test && keys::blank(source) {
        return None;
    }
    let bytes = if hash { hashed(source, dealer, holders) } else { *source };
    keys::deal(&List::new(&[207], &[]).unwrap(), &bytes).ok()
}

/// Whether the sum of the shares in a deal of the adversary signs under the public key of the true one.
fn forges(key: &Public, theirs: &Deal) -> bool {
    let s1 = |r: usize, i: usize| theirs.1[0].iter().map(|e| e.share[r][i]).sum::<i64>();
    let mut stream = Xof::shake256().with(b"nonce").finish();
    (0..300).any(|_| {
        let mut y = vec![[0i64; 256]; 15];
        for v in y[..7].as_flattened_mut() {
            *v = i64::from(i16::from_le_bytes([stream.byte(), stream.byte()])) * 8;
        }
        let w1: Vec<_> = key.image(&y).iter().map(|w| decompose(key.format, w).0).collect();
        let (c_tilde, c) = challenge(key.format, &mu(key, NEVER), &w1);
        for (j, sign) in c.iter().enumerate().filter(|x| *x.1 != 0) {
            for (r, i) in (0..7).flat_map(|r| (0..256).map(move |i| (r, i))) {
                y[r][(i + j) % 256] += sign * s1(r, i) * if i + j < 256 { 1 } else { -1 };
            }
        }
        key.finish(&c_tilde, &y[..7], &w1).is_some_and(|sig| stock::verifies(&key.pk, b"", NEVER, &sig))
    })
}

/// Eight dealers on one source. It counts the deals, and those under which a deal on zeros signs.
fn guessed(play: &str, source: [u8; 32], hash: bool, test: bool, expected: bool) {
    let dealt: Vec<_> = (0..8).filter_map(|d| Some((d, deal(&source, d, "abcde", hash, test)?))).collect();
    let signs = |(d, real): &&(u8, Deal)| {
        deal(&[0; 32], *d, "abcde", true, false).is_some_and(|g| forges(&real.0, &g))
    };
    let forged = dealt.iter().filter(signs).count();
    report(play, forged > 0, expected, &format!("{} of 8 deals end, {forged} forgeries", dealt.len()));
}

#[test]
fn a_source_that_gives_zeros() {
    guessed("zeros, the test of the deal alone", [0; 32], false, false, false);
    guessed("zeros, the test of the deal behind the hash", [0; 32], true, false, true);
    guessed("zeros, with the test before the hash", [0; 32], true, true, false);
    guessed("control, secret bytes behind the hash", [77; 32], true, false, false);
}

#[test]
fn a_source_that_repeats() {
    for (play, hash, expected) in
        [("a repeat for other holders, no hash", false, true), ("the same, hashed", true, false)]
    {
        let passes = |x: &u8| ["abcde", "vwxyz"].iter().all(|h| deal(&[*x; 32], 0, h, hash, true).is_some());
        let source = [(1..).find(passes).unwrap(); 32];
        let [first, second] =
            ["abcde", "vwxyz"].map(|holders| deal(&source, 0, holders, hash, true).unwrap());
        let keys = if first.0.pk == second.0.pk { "one key for both sets of holders" } else { "two keys" };
        report(play, forges(&first.0, &second), expected, keys);
    }
}
