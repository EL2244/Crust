//! A first signer that runs twice beside an honest second signer and an honest dealer. The second process starts on
//! the same share and draws, and takes the recorded messages, so it holds what a copy would. Each process then has
//! the free nonces prepared again, on the crate's own plan. If the second signer answered both attempts on a nonce,
//! the two opens would differ by a multiple of piece A of s1, in clear. It refuses the second start.
mod common;

use harness::Meter;
use harness::seed::Seeds;
use nunatak::party::{Party, Signed};
use nunatak::{Abort, Roles};

const Q: u64 = 8380417;
const OPEN: u8 = 1;

/// A batch between the first signers in group, which take the same messages, the second signer and the dealer.
fn batch(group: &mut [&mut Party], second: &mut Party, dealer: &Party, roles: Roles, count: usize, draw: u8) {
    let each = |group: &mut [&mut Party], call: &dyn Fn(&mut Party) -> Option<Vec<u8>>| {
        let replies: Vec<Option<Vec<u8>>> = group.iter_mut().map(|p| call(p)).collect();
        assert!(replies.iter().all(|r| *r == replies[0]), "equal inputs give equal messages");
        replies[0].clone()
    };
    let m0 = each(group, &|p| {
        let plan = p.plan(roles, count);
        p.begin(plan, &[draw; 32], draw as u64).ok()
    });
    let n2 = second.join(roles, &m0.unwrap(), &[draw ^ 0x80; 32], draw as u64).unwrap();
    let rq = each(group, &|p| p.ask(&n2).ok()).unwrap();
    let reply = dealer.deal(roles, &rq).unwrap();
    let mut m = each(group, &|p| p.dealt(&reply).ok()).unwrap();
    loop {
        if !group[0].awaits_reply() {
            second.exchange(&m).unwrap();
            return;
        }
        let back = second.exchange(&m).unwrap().unwrap();
        match each(group, &|p| p.exchange(&back).unwrap()) {
            Some(next) => m = next,
            None => return,
        }
    }
}

/// The items of a frame with no start, as kind, position and message.
fn items(frame: &[u8]) -> Vec<(u8, u32, Vec<u8>)> {
    let number = |at: usize| u32::from_le_bytes(frame[at..at + 4].try_into().unwrap());
    let (mut at, mut out) = (5, Vec::new());
    for _ in 0..number(1) {
        let length = number(at + 5) as usize;
        out.push((frame[at], number(at + 1), frame[at + 9..at + 9 + length].to_vec()));
        at += 9 + length;
    }
    out
}

/// A frame of these items, with each position moved by shift. Headers carry no MAC.
fn frame(list: &[(u8, u32, Vec<u8>)], shift: i64) -> Vec<u8> {
    let mut out = vec![0];
    out.extend((list.len() as u32).to_le_bytes());
    for (kind, position, message) in list {
        out.push(*kind);
        out.extend(((*position as i64 + shift) as u32).to_le_bytes());
        out.extend((message.len() as u32).to_le_bytes());
        out.extend(message);
    }
    out
}

/// psi_A of a message 3: 1,280 values of 23 bits after the 4,416 bytes of psi'_A.
fn psi(message: &[u8]) -> Vec<u64> {
    let bit = |i: usize| ((message[4416 + i / 8] >> (i % 8)) & 1) as u64;
    (0..1280).map(|i| (0..23).map(|b| bit(23 * i + b) << b).sum()).collect()
}

/// The product in Z_q[X]/(X^256 + 1).
fn times(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0; 256];
    for i in 0..256 {
        for j in 0..256 {
            let v = a[i] * b[j] % Q;
            let k = (i + j) % 256;
            out[k] = if i + j < 256 { (out[k] + v) % Q } else { (out[k] + Q - v) % Q };
        }
    }
    out
}

/// Whether x - y is not zero and is one ring element times the five polynomials of piece.
fn multiple(x: &[u64], y: &[u64], piece: &[u64]) -> bool {
    let d: Vec<u64> = x.iter().zip(y).map(|(a, b)| (a + Q - b) % Q).collect();
    let part = |v: &[u64], p: usize| v[256 * p..256 * (p + 1)].to_vec();
    let cross = |p| times(&part(&d, p), &part(piece, 0)) == times(&part(&d, 0), &part(piece, p));
    d.iter().any(|&v| v != 0) && (1..5).all(cross)
}

/// The values psi_A of the opens that a process sends on these answers.
fn opens(process: &mut Party, answers: &[u8]) -> Vec<Vec<u64>> {
    let Ok(Signed::Send(m)) = process.signing(answers) else { panic!("a frame of closes and opens") };
    items(&m).iter().filter(|i| i.0 == OPEN).map(|i| psi(&i.2)).collect()
}

#[test]
fn two_processes_of_the_first_signer_open_no_nonce_twice() {
    let roles = Roles::new(2, 0, 1).unwrap();
    let shares = common::imported(&mut Meter::new(3), Seeds::Fixed("twins")).1.unwrap();
    let piece: Vec<u64> = shares[0].s1()[roles.a()].iter().map(|&v| v as u64).collect();
    // The starts of the second process go on in the session or begin a new one. In the control it takes fresh nonces.
    for (byte, fresh) in [(0, false), (1, false), (0, true)] {
        let start = |i: usize| Party::from_share(&shares[i]).unwrap();
        let (mut one, mut two, mut second, dealer) = (start(0), start(0), start(1), start(2));

        // Both processes take one batch and one set of attempts. The nonces of the closed attempts stay free.
        batch(&mut [&mut one, &mut two], &mut second, &dealer, roles, 32, 1);
        let mut approval = second.approve(roles, b"", b"first").unwrap();
        let mut m = one.sign(roles, b"", b"first", 32).unwrap();
        assert_eq!(two.sign(roles, b"", b"first", 32).unwrap(), m);
        loop {
            let reply = second.cosign(&mut approval, &m).unwrap();
            let next = one.signing(&reply);
            assert_eq!(two.signing(&reply), next);
            match next {
                Ok(Signed::Send(next)) => m = next,
                _ => break,
            }
        }
        second.abandon();

        // From here on they run apart, on new draws.
        let free = one.plan(roles, 32).old.len();
        assert_eq!(one.plan(roles, free).old, two.plan(roles, free).old);
        if fresh {
            two.discard(roles);
        }
        batch(&mut [&mut one], &mut second, &dealer, roles, free, 2);
        batch(&mut [&mut two], &mut second, &dealer, roles, free, 3);
        let mut approval = second.approve(roles, b"", b"second").unwrap();
        let starts = one.sign(roles, b"", b"second", free).unwrap();
        let first = opens(&mut one, &second.cosign(&mut approval, &starts).unwrap());
        let mut starts = two.sign(roles, b"", b"second", free).unwrap();
        starts[0] = byte;
        let later = second.cosign(&mut approval, &starts);
        if let Ok(answers) = &later {
            let other = opens(&mut two, &frame(&items(answers), -(free as i64)));
            let pairs = first.iter().flat_map(|x| other.iter().map(move |y| (x, y)));
            assert!(!first.is_empty() && !other.is_empty());
            assert_eq!(pairs.filter(|(x, y)| multiple(x, y, &piece)).count(), 0, "nonces opened twice");
        }
        assert_eq!(later.err(), (!fresh).then_some(Abort::Used));
    }
    // The control: values that differ by a multiple of the piece.
    let twice: Vec<u64> = piece.iter().map(|v| 2 * v % Q).collect();
    assert!(multiple(&twice, &piece, &piece));
}
