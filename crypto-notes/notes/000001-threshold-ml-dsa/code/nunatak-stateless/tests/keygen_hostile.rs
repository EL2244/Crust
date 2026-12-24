//! Altered messages of key generation cause no panic and never two keys: the parties that end with keys hold the
//! same key and true key tags, and four of them sign with it. A run that ends with all four parties' keys, no
//! refusal and nobody named bears the change; any other end counts as refused.
mod common;

use common::{keygen_parties, run_keygen};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::stock::assert_verifies;
use nunatak_stateless::Abort;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::formatted;
use nunatak_stateless::reference::sign_in_clear;
use nunatak_stateless::tags;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(meter: &mut Meter, seeds: Seeds) -> Result<(), Abort> {
    let (purpose, mut parties) = keygen_parties(seeds);
    let g = run_keygen(meter, &purpose, &mut parties);
    let keys: Vec<Keys> = g.stored.iter().flatten().map(|b| Keys::decode(b).expect("stored keys")).collect();
    assert!(keys.iter().all(|k| (&k.pk, k.kd) == (&keys[0].pk, keys[0].kd)), "two keys from one purpose");
    for k in &keys {
        for giver in keys.iter().filter(|x| x.me != k.me) {
            for w in (0..4).filter(|&w| w != k.me && w != giver.me && !k.key_tags[w][giver.me].is_empty()) {
                let (chi, masks) = tags::lasting(&giver.seeds[k.me], &k.kd, k.rules, w);
                assert!(
                    k.key_tags[w][giver.me] == tags::key_tags(&chi, &masks, &k.pieces[w]),
                    "false key tags"
                );
            }
        }
    }
    let holders = keys.len();
    if let Ok(four) = Box::<[Keys; 4]>::try_from(keys) {
        let message = formatted(b"", b"message").expect("a short context");
        let (signature, ..) = sign_in_clear(&four, &message).expect("a true key");
        assert_verifies(&four[0].pk, b"", b"message", &signature);
    }
    let calm = holders == 4 && g.named == [false; 4] && g.refusals.is_empty();
    if calm { Ok(()) } else { Err(Abort::Order) }
}

#[test]
fn each_change_to_a_message_is_refused_or_borne() {
    campaign(|| Meter::new(4), run).assert_clean();
}
