//! One run for the check of secrets (code/ct.sh): the statement is public, and the witness, the radius, the salt and
//! both seeds are marked secret. At each level it commits to a block, makes a leaf and its digest, proves with and
//! without the cap of the block's tree, and meets each kind of refusal that reads a secret.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::World;
use ct::watch_stack;
use glaze_proof::{Fail, Fp, Params, Pre, Statement, Unfit};
use glaze_proof::{block_commit, block_commit_with_cap, leaf, leaf_digest, prove, prove_with_cap, verify};

type Change = fn(&mut Pre);

/// The entries fixed before the toss, after a change, marked secret.
fn marked(open: &Pre, change: Change) -> Pre {
    let mut pre = open.clone();
    change(&mut pre);
    (pre.a, pre.kappa, pre.e, pre.mu) = ct::secret((pre.a, pre.kappa, pre.e, pre.mu));
    (pre.index, pre.index_top) = ct::secret((pre.index, pre.index_top));
    pre
}

fn main() {
    // The report prints the numbers 4 and 5 as they are, and lower ones as phases of a protocol.
    for (level, p) in [(4, Params::level192()), (5, Params::level228())] {
        let world = World::new(p, 7);
        let (context, pre) = (&world.context, marked(&world.pre, |_| ()));
        let (radius, block, seed, salt) = ct::secret((world.radius, world.block_seed, world.seed, [9u8; 32]));
        let (digest, cap) =
            watch_stack((level, 0), || block_commit_with_cap(&p, context, &block, &pre.kappa))
                .expect("a block");
        let values = watch_stack((level, 1), || leaf(&p, context, &block, &pre)).expect("a leaf");
        let named = watch_stack((level, 2), || leaf_digest(&p, context, 5, &values, &salt[..p.salt_bytes]));
        ct::open_slice(&values);
        assert!(ct::open(digest) == world.block && values == world.opened && ct::open(named) != [0; 64]);
        let st = world.statement();
        let whole =
            watch_stack((level, 3), || prove(&p, &st, &pre, radius, &block, &seed)).expect("an honest proof");
        let capped = watch_stack((level, 4), || prove_with_cap(&p, &st, &pre, radius, &block, &seed, &cap))
            .expect("an honest proof");
        for proof in [whole, capped] {
            ct::open_slice(&proof);
            assert_eq!(verify(&p, &st, &proof), Ok(()));
        }
        // The refusals: an entry past its digits, another leaf, block or link, and each kind of range of the witness.
        let wide = marked(&world.pre, |x| (x.a[256], x.kappa[127]) = (1 << 12, 1 << 12));
        let range = Fail::Unfit(Unfit::Range);
        assert_eq!(watch_stack((level, 5), || block_commit(&p, context, &block, &wide.kappa)), Err(range));
        assert_eq!(watch_stack((level, 6), || leaf(&p, context, &block, &wide)).err(), Some(range));
        let refused = |step: usize, st: &Statement, pre: &Pre, radius: u32, why: Fail| {
            let made =
                watch_stack((level, step), || prove_with_cap(&p, st, pre, radius, &block, &seed, &cap));
            assert_eq!(made.err(), Some(why), "step {step}");
        };
        let (mut other, mut near) = (world.opened.clone(), world.block);
        (other[0], near[0]) = (other[0] + Fp::ONE, near[0] ^ 1);
        refused(7, &Statement { opened: &other, ..st }, &pre, radius, Fail::Leaf);
        refused(8, &Statement { block: &near, ..st }, &pre, radius, Fail::Leaf);
        let (long, past): (Change, Change) = (|x| x.a = [3000; 257], |x| x.index_top = 32);
        for (i, (change, why)) in [(long, Unfit::Range), (past, Unfit::Index)].into_iter().enumerate() {
            let pre = marked(&world.pre, change);
            let opened = leaf(&p, context, &block, &pre).expect("a leaf");
            ct::open_slice(&opened);
            refused(9 + i, &Statement { opened: &opened, ..st }, &pre, radius, Fail::Unfit(why));
        }
        refused(11, &st, &pre, ct::secret(1), Fail::Unfit(Unfit::Shell));
        refused(16, &st, &pre, ct::secret(world.high[world.shell] + 1), Fail::Unfit(Unfit::Shell));
        refused(12, &Statement { b_scaled: 1, ..st }, &pre, radius, Fail::Unfit(Unfit::Pad));
        // The last row follows the signs of a, so that the inner product passes its digits.
        let mut turned = vec![0; 256 * 257];
        turned.extend(world.pre.a.map(|x| x.signum() as i16 * i16::MAX));
        refused(13, &Statement { rotation: &turned, ..st }, &pre, radius, Fail::Unfit(Unfit::Cut));
        let far = st.sent + Fp::new(1 << 36);
        refused(14, &Statement { sent: far, ..st }, &pre, radius, Fail::Unfit(Unfit::Slack));
        refused(15, &Statement { links: [Fp::ONE; 4], ..st }, &pre, radius, Fail::Leaf);
    }
    println!("four proofs were checked, and 24 calls refused");
}
