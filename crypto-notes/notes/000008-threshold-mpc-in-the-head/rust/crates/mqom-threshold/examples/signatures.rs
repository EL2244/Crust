//! Writes threshold keys and signatures into a directory, for `scripts/reference.sh`, and prints
//! the size of what a signer stores.

#[path = "../tests/common/mod.rs"]
mod common;

use common::{REP3, SHAMIR, sign};
use mqom::Params;
use mqom_threshold::{PartySet, RoundPrice, Store};

fn main() -> std::io::Result<()> {
    let directory = std::env::args().nth(1).expect("usage: signatures DIRECTORY");
    let mut records = std::collections::BTreeSet::new();
    for params in Params::ALL {
        for (group, price) in [(REP3, RoundPrice::ZERO), (REP3, RoundPrice::HIGH), (SHAMIR, RoundPrice::LOW)]
        {
            let keys = group.generate(params);
            let prepared = group.presign(&keys, &group.request(1, price)).expect("an honest run");
            records.insert(prepared[0].store.read(prepared[0].batch[0].sid()).expect("a record").len());
            let quorum = PartySet::new((group.parties - group.threshold..group.parties).map(|i| i as u8));
            let message = tf_core::prg::os_random::<40>();
            let signature = sign(&keys, &prepared, 0, quorum, &message).expect("an honest run");
            let (t, n) = (group.threshold, group.parties);
            let stem = format!("{directory}/mqom-{}.{t}-of-{n}-price-{}", params.name(), price.0);
            std::fs::write(format!("{stem}.pk"), keys[0].public_key().to_bytes())?;
            std::fs::write(format!("{stem}.msg"), message)?;
            std::fs::write(format!("{stem}.sig"), signature)?;
        }
    }
    records.iter().for_each(|bytes| println!("a signer's record: {bytes} bytes"));
    Ok(())
}
