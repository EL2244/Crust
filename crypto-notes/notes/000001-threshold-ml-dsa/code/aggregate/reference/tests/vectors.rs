//! The known answers of the three specifications, and Open on the headers of the vectors.
mod common;
use aggregate_reference::code::{over, subspace};
use aggregate_reference::field::{E2, E4, EMB_A, EMB_B, Field, K, cantor_basis, emb, lam};
use aggregate_reference::message::{code, digest, mm, msg, table};

/// The salt of the known answers: the bytes 0 to 55, with the low five bits of word 5 cleared.
fn salt() -> [u64; 7] {
    let mut s = [0u64; 7];
    for i in 0..7 {
        let b: Vec<u8> = (8 * i as u8..8 * i as u8 + 8).collect();
        s[i] = u64::from_le_bytes(b.try_into().unwrap());
    }
    aggregate_reference::register::salt_words(&s)
}

/// A digest's first eight bytes, as the answers print them.
fn head(d: &[u64]) -> String {
    d[0].to_le_bytes().iter().map(|b| format!("{b:02x}")).collect()
}

/// The messages A (five bytes) and B (71 bytes) of the scheme's answers.
fn a_and_b() -> (Vec<u8>, Vec<u8>) {
    let a = vec![0x00, 0x02, 0x61, 0x62, 0x78];
    let mut b = vec![0u8; 71];
    for i in 2..71 {
        b[i] = (i - 1) as u8;
    }
    (a, b)
}

#[test]
fn cantor_basis_answers() {
    let cb = cantor_basis();
    assert_eq!(cb[0], K(1));
    assert_eq!(cb[1], K(0x19c9369f278adc02));
    assert_eq!(cb[8], K(0x4087b8cbb37a32ec));
    assert_ne!(cb[8], K(0x4087b8cbb37a32ed), "control");
}

#[test]
fn embedding_answers() {
    let y = E4([K(0), K(1), K(0), K(0)]);
    let (a, b) = (E2::from_words(&EMB_A), E2::from_words(&EMB_B));
    assert_eq!(y * y, emb(a) * y + emb(b));
    assert_ne!(y * y, emb(b) * y + emb(a), "control");
    let (z, e, rho) = (E2([K(5), K(9)]), E4([K(3), K(7), K(11), K(13)]), E2([K(17), K(19)]));
    assert_eq!(lam(rho, emb(z) * e), z * lam(rho, e));
    assert_ne!(lam(rho, emb(z) * e), lam(rho, e), "control");
}

#[test]
fn inverse_and_root() {
    let x = E4([K(3), K(7), K(11), K(13)]);
    assert_eq!(x * x.inverse(), E4::ONE);
    assert_eq!(x.sqrt() * x.sqrt(), x);
}

#[test]
fn message_digests() {
    let zero = [0u8, 0];
    let many: Vec<&[u8]> = vec![&zero; 683];
    assert_eq!(head(&digest(&salt(), &many)), "c829fd6f617bd9ee");
    let (a, b) = a_and_b();
    let four: Vec<&[u8]> = vec![&a, &a, &b, &a];
    assert_eq!(code(&four).len(), 14);
    assert_eq!(head(&digest(&salt(), &four)), "fe025046e7f6f566");
    assert_ne!(head(&digest(&[0; 7], &four)), "fe025046e7f6f566", "control: no salt");
}

#[test]
fn over_answer() {
    let o = [E2([K(1), K(2)]), E2([K(3), K(4)]), E2([K(5), K(6)])];
    let v = over(&o, &subspace(E2([K(7), K(8)]), 3));
    assert_eq!(v, E2([K(0x00000213a211be94), K(0x00000568c20ad774)]));
}

/// The element whose limbs are 4 i + first to 4 i + first + 3.
fn limbs(i: usize, first: u64) -> E4 {
    let b = 4 * i as u64 + first;
    E4([K(b), K(b + 1), K(b + 2), K(b + 3)])
}

#[test]
fn mm_answer() {
    let (a, b) = a_and_b();
    let t = table(8, &[&a, &a, &b, &a]);
    // The answer takes nu = 8: zo has 8 coordinates, and (b, cr, idx) start at limb 82.
    let zo: Vec<E4> = (0..8).map(|i| limbs(i, 2)).collect();
    let rest: Vec<E4> = (0..20).map(|i| limbs(i, 82)).collect();
    assert_eq!(mm(&zo, &rest[..6], rest[6], &rest[7..20], &t).0[0], K(0x938fe11268377fae));
}

#[test]
fn msg_answer() {
    let (big_mu, big_mr, cz) = (20, 19, 19);
    let mut a: Vec<E4> = (0..big_mu + big_mr + 6).map(|i| limbs(i, 2)).collect();
    for i in cz..big_mu {
        a[i] = E4::ZERO;
    }
    for i in big_mu + 18..big_mu + big_mr {
        a[i] = E4::ZERO;
    }
    a[big_mu + big_mr + 5] = E4::ONE;
    let zero = [0u8, 0];
    let t = table(10, &vec![&zero[..]; 683]);
    assert_eq!(msg(&a, big_mu, big_mr, 10, &[t]).0[0], K(0xf0848343114ec2d6));
}

#[test]
fn keccak_constants_follow_fips_202() {
    use aggregate_reference::inner_hash::{RC, RHO, p12};
    // rho's offsets by the walk of Algorithm 2, and iota's constants by the LFSR of Algorithm 5.
    let (mut x, mut y) = (1, 0);
    for t in 0..24 {
        assert_eq!(RHO[x + 5 * y], ((t + 1) * (t + 2) / 2) % 64);
        (x, y) = (y, (2 * x + 3 * y) % 5);
    }
    let mut state = 1u32;
    for round in 0..24 {
        let mut rc = 0u64;
        for j in 0..7 {
            rc |= ((state & 1) as u64) << ((1 << j) - 1);
            state = (state << 1) ^ ((state >> 7) * 0x171);
        }
        assert_eq!(RC[round], rc);
    }
    // Rounds 12 to 23 built from these constants equal p12.
    let mut a = [0u64; 25];
    for l in 0..25 {
        a[l] = 0x9e3779b97f4a7c15u64.wrapping_mul(l as u64 + 1);
    }
    let mut b = a;
    p12(&mut b);
    for r in 12..24 {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        let mut t = [0u64; 25];
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                t[y + 5 * ((2 * x + 3 * y) % 5)] = (a[x + 5 * y] ^ d).rotate_left(RHO[x + 5 * y] as u32);
            }
        }
        for y in 0..5 {
            for x in 0..5 {
                a[x + 5 * y] = t[x + 5 * y] ^ (!t[(x + 1) % 5 + 5 * y] & t[(x + 2) % 5 + 5 * y]);
            }
        }
        a[0] ^= RC[r];
    }
    assert_eq!(a, b);
}

#[test]
fn headers_open_under_their_identifiers() {
    use aggregate_reference::Refusal;
    use aggregate_reference::register::{identifier, open};
    for (name, n) in [("256", 256), ("1024", 1024), ("16128", 16_128), ("253", 253)] {
        let (header, id) = (common::file("header", name), common::file("id", name).try_into().unwrap());
        assert_eq!(open(&header, &id).unwrap().keys(), n);
        // Each refusal of Open, beside the header that passes.
        let mut changed = header.clone();
        changed[70] ^= 1;
        assert_eq!(open(&changed, &id).err(), Some(Refusal::WrongId));
        changed = header.clone();
        changed[0] ^= 2;
        assert_eq!(open(&changed, &id).err(), Some(Refusal::UnknownVersion));
        let short = &header[..header.len() - 8];
        assert_eq!(open(short, &identifier(short)).err(), Some(Refusal::Malformed));
        assert_eq!(open(&header[..header.len() - 1], &id).err(), Some(Refusal::Malformed));
    }
}

/// Step 4 of Open and the bound of step 1, each beside a header that passes.
#[test]
fn each_malformed_header() {
    use aggregate_reference::Refusal::Malformed;
    use common::{header_bytes, opened};
    let bad = |bytes: &[u8]| opened(bytes).err() == Some(Malformed);
    assert!(opened(&header_bytes(1, &[])).is_ok() && opened(&header_bytes(16_128, &[])).is_ok());
    assert!(bad(&[]) && bad(&header_bytes(0, &[])) && bad(&header_bytes(16_129, &[])));
    for bit in 9..32 {
        let mut b = header_bytes(3, &[]);
        b[bit / 8] |= 1 << (bit % 8);
        assert!(bad(&b), "bit {bit}");
    }
    assert!(opened(&header_bytes(3, &[1, 1, 2])).is_ok());
    assert!(bad(&header_bytes(3, &[1, 1, 1])), "u = 0 with all weights 1");
    assert!(bad(&header_bytes(3, &[1, 0, 2])), "a zero weight");
    assert!(
        bad(&header_bytes(3, &[1, 2])) && bad(&header_bytes(3, &[1, 2, 3, 4])),
        "another count of weights"
    );
    assert!(bad(&[header_bytes(3, &[]), vec![1; 8]].concat()), "a word after a header with u = 1");
    assert!(opened(&header_bytes(2, &[1 << 63, (1 << 63) - 1])).is_ok());
    assert!(bad(&header_bytes(2, &[1 << 63, 1 << 63])), "a total of 2^64");
    // Past 8 (15 + 2^16) bytes the length refuses before the first byte is read.
    let long = |words: usize| opened(&vec![0; 8 * words]).err();
    assert_eq!(long(15 + (1 << 16)), Some(aggregate_reference::Refusal::UnknownVersion));
    assert_eq!(long(16 + (1 << 16)), Some(Malformed));
}

/// The pinned keys, vk and digests are those that the specifications print.
#[test]
fn pins_are_those_of_the_specifications() {
    use aggregate_reference::constants::{SYSTEM_BYTES, inner, system};
    let tools = include_str!("../../../../specs/aggregate-proof-system.md");
    let proof = include_str!("../../../../specs/aggregate-inner-proof.md");
    let text = |w: [u64; 7]| w.map(|x| format!("{x:016x}")).join(" ");
    for b in SYSTEM_BYTES {
        assert!(tools.contains(&format!("\n{b}: {}\n", text(system(b).unwrap().key))), "system {b}");
    }
    for nu in [8, 10, 12] {
        let p = inner(nu).unwrap();
        let words: Vec<&str> =
            proof.split(&format!("\nnu = {nu}\n")).nth(1).unwrap().split_whitespace().collect();
        assert_eq!(words[1..8].join(" "), text(p.vk));
        assert_eq!([words[11], words[15], words[17]], p.files);
    }
    assert!(!tools.contains(&format!("\n16: {}\n", text(system(18).unwrap().key))), "control");
}
