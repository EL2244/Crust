//! The dealer's seed when the source of its bytes repeats or is known (section 4.3 of the specification), with the
//! seed taken as drawn and with the seed hashed with the key, the list and the count of deals.
mod signing;
use attacks_stateless::algebra::{forges, polys, sum};
use attacks_stateless::{report, roomy};
use nunatak_stateless::keys::{Keys, generate, import};
use nunatak_stateless::oracle::{prf, view};
use signing::stock;

/// The caller's seed: G' on the drawn bytes, the secret key of an import, the keys of links and the count of deals.
fn hashed(drawn: &[u8; 32], sk: &[u8], list: u8, count: u8) -> [u8; 32] {
    let input = [&drawn[..], &(sk.len() as u64).to_le_bytes(), sk, &[list; 4 * 32], &[count]].concat();
    view(b"deal-seed", &input)[..32].try_into().unwrap()
}

/// Whether number 0 of one dealing and number 1 of another forge under the first key.
fn one_of_each(one: &[u8], two: &[u8]) -> bool {
    let keys = [Keys::decode(one).unwrap(), Keys::decode(two).unwrap()];
    let all = [&keys[1].pieces[0][..], &keys[0].pieces[1], &keys[0].pieces[2], &keys[0].pieces[3]];
    forges(&keys[0].pk, &polys(&sum(&all))[..5])
}

#[test]
fn two_jobs_draw_on_a_source_that_repeats() {
    roomy(|| {
        for (name, seeds, as_built) in [
            ("the bytes as drawn", [[7; 32], [7; 32]], "one key true, forgery true"),
            (
                "hashed with the list",
                [1, 2].map(|l| hashed(&[7; 32], &[], l, 0)),
                "one key false, forgery false",
            ),
        ] {
            let [(pk, one), (other, two)] = seeds.map(|s| generate(&s).unwrap());
            let outcome = format!("one key {}, forgery {}", pk == other, one_of_each(&one[0], &two[1]));
            report(&format!("two jobs, two lists, {name}"), &outcome, as_built);
        }
    })
}

#[test]
fn an_import_on_known_bytes() {
    roomy(|| {
        let (pk, sk) = stock(0);
        for (name, seed, as_built) in [
            ("the bytes as drawn", [7; 32], "forgery by holders 0 to 2: [true, true, true]"),
            (
                "hashed with the key",
                hashed(&[7; 32], &sk, 1, 0),
                "forgery by holders 0 to 2: [false, false, false]",
            ),
        ] {
            let dealt = import(&sk, &seed).unwrap();
            let mut known = vec![0; 3 * 2816];
            nunatak::draw::uniform(&mut prf(&[7; 32], b"dealing", &mldsa::hash::tr(&pk)), &mut known);
            let won = [0, 1, 2].map(|i| {
                let last = Keys::decode(&dealt[i]).unwrap().pieces[3].clone();
                let all = [&known[..2816], &known[2816..5632], &known[5632..], &last[..]];
                forges(&pk, &polys(&sum(&all))[..5])
            });
            report(
                &format!("an import, no signature, {name}"),
                &format!("forgery by holders 0 to 2: {won:?}"),
                as_built,
            );
        }
    })
}
