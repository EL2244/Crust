//! What a group derives from its record: the low part of t, whatever low part the record writes, and mu.
use super::*;

/// A key whose t1 is zero but at coefficient 0, and low bytes whose t0 is zero but at coefficient 0.
fn parts(t1: u32, t0: i32) -> (Vec<u8>, Vec<u8>) {
    let (mut pk, mut low) = (vec![0; KEY], vec![0; LOW]);
    let mut high = [0; 256];
    high[0] = t1;
    encode::pack(&high, 10, &mut pk, 32);
    for l in 0..K {
        let mut v = [4096; 256];
        if l == 0 {
            v[0] = (4096 - t0) as u32;
        }
        encode::pack(&v, 13, &mut low, 416 * l);
    }
    (pk, low)
}

#[test]
fn a_record_reads_as_the_low_part_of_its_t() {
    // t1 = 0 and t0 = -8 write t = q - 8, whose Power2Round is t1 = 1023 and t0 = -7.
    let (pk, low) = parts(0, -8);
    let (canonical_pk, canonical_low) = parts(1023, -7);
    assert_eq!(low_part(&pk, &low)[0][0], -7);
    assert_eq!(low_part(&pk, &low), low_part(&canonical_pk, &canonical_low));
    // The control: a record in canonical form reads as it is written.
    let (pk, low) = parts(5, -8);
    assert_eq!(low_part(&pk, &low)[0][0], -8);
}

#[test]
fn mu_is_that_of_fips_204() {
    let (pk, low) = parts(5, -8);
    let record = [&[2, 3, 5], &pk[..], &low[..], &[0; 32 * 5]].concat();
    let g = Group::read(&record).unwrap();
    assert_eq!(g.key.tr, mldsa::hash::tr(&pk));
    for (ctx, msg) in [(&b""[..], &b""[..]), (b"ctx", b"message"), (&[7; 255], &[9; 1000])] {
        assert_eq!(g.mu(ctx, msg).ok(), mldsa::hash::mu(&g.key.tr, ctx, msg));
    }
    assert_eq!(g.mu(&[7; 256], b"message"), Err(Abort::Refused));
    // The control: the context does not pass for a part of the message.
    assert_ne!(g.mu(b"ctx", b"message"), g.mu(b"", b"ctxmessage"));
}
