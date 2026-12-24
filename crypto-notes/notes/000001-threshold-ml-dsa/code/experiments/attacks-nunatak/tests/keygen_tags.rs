//! The tags on the messages of key generation. The dealer is corrupt and runs the network. A change on the way is an
//! XOR on the padded body, which leaves the tag, and so the pad, as they were.
use attacks_nunatak::group::ROLES;
use attacks_nunatak::ring::{SET, centred, inverse_number, minus, pack, plus, unpack};
use attacks_nunatak::runs::{Opened, Sent, Setting};
use attacks_nunatak::wire::{self, Final, Pairs, Proof, final_bytes, final_of, public_piece};
use attacks_nunatak::{judge, report};
use harness::seed::Seeds;
use mldsa::Q;
use mldsa::sample::expand_a;
use nunatak::Abort;
use nunatak::field::{Field, Fq11};
use nunatak::keygen::{COEFFS, DEALT, S1_LEN, Share};

const D: usize = ROLES.dealer;
const E1: usize = ROLES.first;
const E2: usize = ROLES.second;

/// What the corrupt dealer does apart from the steps.
#[derive(Clone, Copy, PartialEq)]
enum Move {
    /// It deals o = 1/3 in each place and proves this by the steps.
    Thirds,
    /// The same, and it changes the finals that E1 and E2 swap.
    ThirdsAndFinals,
    /// It deals truly, flips one bit of d_1 and of d_2 on the way, and fits its own finals to those of the signers.
    Flips,
}

fn xor_at(message: &mut [u8], at: usize, old: &[u8], new: &[u8]) {
    (0..old.len()).for_each(|i| message[at + i] ^= old[i] ^ new[i]);
}

/// A final that passes beside the other verifier's, whatever the statement.
fn fitted(other: &Final) -> Final {
    [Fq11::zero(), other[1].neg(), other[2]]
}

/// The places (coefficient, bit) at which d_1 and d_2 have the same bit for all nine pairs of digits of piece C, so
/// that a flip in both moves piece C alike at both signers.
fn alike(u1: &[u32], sa: &[u32], u2: &[u32], sb: &[u32]) -> Vec<(usize, usize)> {
    let fits = |c: usize, bit: usize| {
        (0..9).all(|x| {
            let d = [(u1, sa), (u2, sb)].map(|(u, s)| wire::signer_value(u, s, c, x / 3, x % 3));
            (d[0] ^ d[1]) >> bit & 1 == 0 && d.iter().all(|d| d ^ 1 << bit < Q)
        })
    };
    (0..COEFFS).flat_map(|c| (0..23).map(move |bit| (c, bit))).filter(|&(c, bit)| fits(c, bit)).collect()
}

/// The dealer's messages and changes, round by round. It gives the shares of E1 and E2.
fn play(setting: &Setting, how: Move) -> Result<[Share; 2], Abort> {
    let Opened { heard, mut run, sent, .. } = setting.opened([(0, 0); 3]);
    run.remove(D);
    let pairs: Pairs = heard.pairs_of(&[(D, setting.own(D, 0))]);
    let (a, b) = (ROLES.a(), ROLES.b());
    let (xa, xb, o1) = (pairs.digits(a), pairs.digits(b), pairs.dealt(a));
    let o2 = match how {
        Move::Flips => wire::dealt_second(&xa, &xb, &o1),
        _ => minus(&[inverse_number(3); DEALT], &o1),
    };
    let (sa, sb, u1, u2) =
        (pairs.piece(a), pairs.piece(b), wire::dealt_factors(&o1), wire::dealt_factors(&o2));
    let own = Proof::new(&pairs, ROLES, 0);
    let (u, v) = (wire::bits_first(&xa), wire::bits_second(&xb));
    let (chain, levels) = own.prove(&u, &v, &pack(&o2, 23), None);
    let finals = [own.first(&u, &o1, &chain), own.second(&v, &o2, &chain, &levels)];
    let gap = finals[0][0].mul(finals[1][0]).sub(finals[0][1]).sub(finals[1][1]);
    // The flip moves a coefficient by 2^12. Both bodies start with the 512 bits of a digest of the dealing.
    let flip =
        alike(&u1, &sa, &u2, &sb).into_iter().find(|place| place.1 == 12).map(|(c, bit)| 512 + 23 * c + bit);
    let (mut chains, mut rho, mut t) = ([Vec::new(), Vec::new()], [0; 32], Vec::new());
    let network = |step: usize, sent: &mut Sent| {
        let from = |i: usize| pairs.opened(step, i, D, &sent[i][D]);
        let mut bodies = [Vec::new(), Vec::new()];
        let mut heads = Vec::new();
        match step {
            2 => {
                chains[0] = from(E1);
                bodies = [chain.clone(), [pack(&o2, 23), levels.clone()].concat()];
            }
            3 => {
                chains[1] = from(E2)[..384].to_vec();
                let end = Proof::new(&pairs, ROLES, 1).first(&u1, &sa, &chains[0]);
                let end = if how == Move::Flips { fitted(&final_of(&from(E2))) } else { end };
                (bodies[1], heads) = (final_bytes(&end), chains[0].clone());
            }
            4 => {
                let end = Proof::new(&pairs, ROLES, 2).first(&u2, &sb, &chains[1]);
                let end = if how == Move::Flips { fitted(&final_of(&from(E1))) } else { end };
                (bodies[0], heads) = (final_bytes(&end), chains[1].clone());
            }
            5 => {
                let third = from((D + 1) % 3);
                rho = std::array::from_fn(|i| pairs.rho(a)[i] ^ pairs.rho(b)[i] ^ third[i]);
            }
            6 => {
                let matrix = expand_a(SET, &rho);
                let (ta, tb) = (public_piece(&matrix, &sa), public_piece(&matrix, &sb));
                let both = |j: usize, t: &[u32]| {
                    [pairs.opening(D, j, 0, &pairs.rho(j)), pairs.opening(D, j, 1, &pack(t, 23))].concat()
                };
                bodies = [both(E1, &tb), both(E2, &ta)];
                t = plus(&ta, &tb);
            }
            7 => t = plus(&t, &unpack(&from((D + 1) % 3), 1536, 23)),
            8 => {
                bodies[0] = [pairs.echo(D, E1, &rho, &t, &sa), pairs.seal(b, &sb)].concat();
                bodies[1] = [pairs.echo(D, E2, &rho, &t, &sb), pairs.seal(a, &sa)].concat();
            }
            _ => (),
        }
        for (to, body) in [E1, E2].into_iter().zip(bodies).filter(|(_, body)| !body.is_empty()) {
            sent[D][to] = pairs.sealed(step, D, to, &heads, &body);
        }
        if how == Move::ThirdsAndFinals && step == 3 {
            for (from, to, end) in [(E1, E2, finals[0]), (E2, E1, finals[1])] {
                let at = sent[from][to].len() - 32 - 99;
                let new = [end[0], end[1].add(gap), end[2]];
                xor_at(&mut sent[from][to], at, &final_bytes(&end), &final_bytes(&new));
            }
        }
        if let (Move::Flips, 2 | 3, Some(bit)) = (how, step, flip) {
            let (from, to) = if step == 2 { (E1, E2) } else { (E2, E1) };
            sent[from][to][bit / 8] ^= 1 << (bit % 8);
        }
    };
    let [first, second, _] = run.rest(sent, network)?;
    Ok([first.unwrap()?, second.unwrap()?])
}

/// The key that the pieces of both signers sum to, if they hold one piece C and one public key.
fn kept(shares: &[Share; 2]) -> Vec<i32> {
    let whole = |s: &Share, j: usize| [&s.s1()[j][..], &s.s2()[j]].concat();
    assert!(whole(&shares[0], D) == whole(&shares[1], D) && shares[0].pk() == shares[1].pk());
    centred(&plus(&plus(&whole(&shares[0], E2), &whole(&shares[1], E1)), &whole(&shares[0], D)))
}

#[test]
fn a_corrupt_dealer_rewrites_messages_between_the_signers() {
    let setting = Setting::generation(ROLES, Seeds::Fixed("attacks-nunatak/keygen-tags"));
    for (name, how, expected) in [
        ("a false dealing alone", Move::Thirds, "stops with Proof"),
        ("a false dealing with both finals rewritten", Move::ThirdsAndFinals, "stops with Mac"),
        ("a bit of d_1 and d_2 flipped", Move::Flips, "stops with Mac"),
    ] {
        let outcome = match play(&setting, how) {
            Ok(shares) => {
                let key = kept(&shares);
                let zero = key.iter().filter(|&&x| x == 0).count();
                let long = key.iter().filter(|x| x.abs() > 4).count();
                let forged = judge::key(shares[0].pk(), Some(&[0; S1_LEN]));
                format!(
                    "both signers keep a key; zero {zero} of {COEFFS}, outside [-4, 4] {long}; s1 = 0 as a guess: {forged}"
                )
            }
            Err(why) => format!("stops with {why:?}"),
        };
        report(name, &outcome, expected);
    }
}
