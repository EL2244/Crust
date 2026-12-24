//! Writes one calm view of the crate chain-locked for LockedRun.lean. locked-run.sh copies it into the tests of the crate
//! for one run.
mod four;
use chain_locked::{Outbox, locks::members};
use commonware_codec::Encode;
use commonware_cryptography::certificate::Scheme as _;
use commonware_parallel::Sequential;
use commonware_utils::test_rng;
use four::Four;

#[test]
fn record() {
    let four = Four::new();
    let mut out = String::new();
    let mut line = |name: &str, bytes: &[u8]| {
        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        out.push_str(&format!("{name} = {hex}\n"));
    };
    let (voters, table) = (four.parties[0].voters(), &four.dealt.table);
    let members = members(&four.dealt.setting, voters.committee(), voters.domain()).unwrap();
    let body = freshet::card::statement(&members, &table.tab, &table.terms);
    let two = voters.assemble(2, four.parties.iter().filter_map(|p| p.sign(&body))).unwrap();
    line("committee", &voters.committee().encode());
    line("domain", voters.domain());
    line("table", table.bytes());
    line("record", &four.card);
    line("running", &four.dealt.card());
    line("calls", &four.calls);
    line("card", &[&four.dealt.card()[..], &two].concat());
    line("head", &four.proposal.encode());
    four.dealt.holdings.iter().take(3).for_each(|holding| line("holding", holding));
    let schemes: Vec<_> = (0..3).map(|i| four.scheme(i, Outbox::new(false).0)).collect();
    for (k, subject) in four.subjects().into_iter().skip(1).enumerate() {
        let cast: Vec<_> = schemes.iter().map(|scheme| scheme.sign(subject).unwrap()).collect();
        cast.iter().for_each(|vote| line("vote", &vote.signature.get().unwrap().encode()));
        for scheme in &schemes {
            scheme.verify_attestations(&mut test_rng(), subject, cast.clone(), &Sequential);
        }
        line("certificate", &four.certificates[k]);
    }
    std::fs::write(std::env::var("LOCKED_RECORD").unwrap(), out).unwrap();
}
