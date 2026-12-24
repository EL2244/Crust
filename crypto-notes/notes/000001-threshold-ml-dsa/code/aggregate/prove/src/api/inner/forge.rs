//! An inner proof under a false digest.
use super::*;

impl Prover {
    /// Two layers: an inner proof of these signatures, by rising index in one shard, whose transcript holds this
    /// digest in place of the digest of their messages.
    pub fn forge(&mut self, signatures: &[Checked], digest: &[u64; HW]) -> InnerProof {
        let Self { key_list, shards, base, threads, .. } = self;
        let (c, full) = (key_list.header(), read::keys_a_shard(key_list.header()));
        let number = read::checked_index(&signatures[0]) / full;
        let shard = shards.iter().find(|s| s.number == number as usize).unwrap();
        let indices: Vec<usize> =
            signatures.iter().map(|v| (read::checked_index(v) % full) as usize).collect();
        let sigs: Vec<_> = signatures.iter().map(read::checked_signature).collect();
        let messages: Vec<Message> = signatures.iter().map(|v| read::checked_message(v).clone()).collect();
        let salt = salt_of(&read::sigma(c));
        base.set_each();
        base.set_salt(&salt);
        let make = || {
            let slots = slots_of(messages.iter());
            let made = prove_inner_each(base, &shard.key_table, &indices, &sigs, digest, &slots, 0).unwrap();
            let witness = InnerWitness { shard: shard.number, path: shard.path.clone(), ..made };
            let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
            let table = |slot: &[E], row: &[E]| {
                E(read::message_table_value(TWO_LAYER, &messages, &limbs(slot), &limbs(row)).unwrap())
            };
            let value = check_inner_each(base, &salt, digest, &witness, table).unwrap();
            Ok(InnerWitness { lanes: [&digest[..], &value.0].concat(), ..witness })
        };
        let witness = threads.call(|| (), |pool| pool.install(make)).unwrap();
        InnerProof { id: c.id(), messages, first: number * full, witness }
    }
}
