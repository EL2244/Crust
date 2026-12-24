//! The library from start to finish: three threads generate a 2-of-3 key and presign, and two of them sign.
//!
//! Run it with `cargo run --release -p tf-cli --example two_of_three`.

use faest::{EM_128F, Scheme, Variant};
use tf_core::alloc::WipingAllocator;
use tf_mpc::{Abb, Security};
use tf_net::{Net, Result, memory};
use tf_rep3::Rep3;
use tf_threshold::potluck::{self, Order};
use tf_threshold::{KeyShare, MemoryStore, PartySet, Request, keygen};

#[global_allocator]
static ALLOCATOR: WipingAllocator = WipingAllocator;

/// One party's secrets.
struct Party {
    key: KeyShare,
    store: MemoryStore,
}

/// Runs one MPC session among three threads and returns their results.
fn session<T: Send>(party: impl Fn(usize, &mut dyn Abb) -> Result<T> + Sync) -> Result<Vec<T>> {
    let run = |net: Net| party(net.me(), &mut Rep3::new(net, Security::Malicious128)?);
    memory::run(3, run).into_iter().collect()
}

fn main() -> Result<()> {
    let parties = session(|_, abb| {
        let key = keygen::generate(abb, Scheme { params: EM_128F, variant: Variant::Prime }, 2)?;
        // A real party saves `key.to_bytes()` before it confirms.
        keygen::confirm(abb.net(), &key)?;
        Ok(Party { store: MemoryStore::new(&key), key })
    })?;
    let public_key = parties[0].key.public_key();

    // Before the message is known. Every party gets the same public part, and passes it to the coordinator.
    let request = Request::new(PartySet::all(3), PartySet::all(3), 1);
    let batches = session(|me, abb| potluck::presign(abb, &parties[me].key, &parties[me].store, &request))?;
    let presignature = &batches[0][0];

    // Parties 0 and 2 sign. Real signers must first check the order under a rule against reuse: if another
    // quorum signs another message with this presignature, the key is lost.
    let (sid, message, quorum) = (presignature.sid(), b"hello", [0, 2]);
    let order = Order { sid, quorum: PartySet::new(quorum), message };
    let mut first = Vec::new();
    for i in quorum.map(usize::from) {
        first.push(potluck::round1(&parties[i].key, &parties[i].store, &order)?);
    }

    // The coordinator computes one ticket for each member of the pool, in order.
    let tickets = presignature.tickets(public_key, message, &first)?;
    let mut second = Vec::new();
    for i in quorum.map(usize::from) {
        second.push(potluck::round2(&parties[i].key, &parties[i].store, sid, message, &tickets[i])?);
    }
    let signature = presignature.combine(public_key, message, &tickets[0], &second)?;

    assert!(public_key.verify(message, &signature));
    println!("made a valid signature of {} bytes", signature.len());
    Ok(())
}
