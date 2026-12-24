//! Builds that differ in a number of the row, which only the crate itself can stage.
use crate::keygen::hello;
use crate::shape::EK_LEN;
use crate::{Abort, Group, Identity, Shape, Terms, label};
use mldsa::Set;
use nilas::list::List;
use nilas::params::Row;

/// Number k of the row, among those that the steps read.
fn change(row: &mut Row, k: usize) {
    match k {
        0..24 => [&mut row.s1, &mut row.s2, &mut row.y1, &mut row.y2][k / 6][k % 6] += 1,
        24 => row.w_bits += 1,
        25 => row.radius += 1,
        26 => row.budget += 1,
        _ => (),
    }
}

#[test]
fn the_rule_ends_with_the_constants_of_a_challenge() {
    let keys: Vec<_> = (0..4).map(|i| vec![i; 1952]).collect();
    let rule = Group::new(&[7; 32], &List::encode(Set::MlDsa65, 2, 9, &keys)).unwrap().rule();
    let numbers = [nilas::challenge::OFFSETS as u32, nilas::suite::TAU as u32, nilas::suite::WORST as u32];
    assert_eq!(rule[109..], numbers.map(u32::to_le_bytes).concat());
}

/// Party 4 runs another build, and the coordinator shows its join to dealer 1 all the same.
#[test]
fn a_dealer_refuses_the_join_of_another_build() {
    let ids: Vec<_> = (0..4).map(|i| Identity::from_seed(Set::MlDsa65, &[i; 32]).unwrap()).collect();
    let keys: Vec<_> = ids.iter().map(|id| id.public_key().to_vec()).collect();
    let group = || Group::new(&[7; 32], &List::encode(Set::MlDsa65, 2, 9, &keys)).unwrap();
    let shape = Shape { nonces: 1, spare_nonces: 0, spare_keys: 0 };
    let terms = Terms { not_before: 1, not_after: 2, note: Vec::new() };
    for k in 0..28 {
        let (ours, mut other) = (group(), group());
        change(&mut other.row, k);
        let build = |l: usize| if l == 4 { &other } else { &ours };
        let greet = |l: usize| hello(build(l), l, &[l as u8; 64], &[0; 32]).unwrap();
        let lives: Vec<u8> = (1..5).flat_map(|l| greet(l).1).collect();
        let join = |l: usize| {
            greet(l)
                .0
                .join(build(l), &ids[l - 1], shape, &terms, &lives, &[9; 64], &[0; 32], &[0; 32])
                .unwrap()
        };
        let mut request = vec![1; 4];
        for l in 2..5 {
            let reply = join(l).1;
            let mut digests: Vec<_> = reply.chunks(EK_LEN).take(3).map(label::key).collect();
            digests.insert(l - 1, [0; 64]);
            request.extend([&digests.concat(), &reply[..EK_LEN], &reply[3 * EK_LEN..]].concat());
        }
        let refusal = join(1).0.deal(&ours, &request, &[1; 64], &[0; 32], &[0; 32]).err();
        assert_eq!(refusal, (k < 27).then_some(Abort::Join), "number {k}");
    }
}
