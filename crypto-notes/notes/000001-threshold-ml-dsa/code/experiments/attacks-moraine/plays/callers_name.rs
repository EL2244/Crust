//! Registered flat form: a caller that trusts the name of a list in place of its identifier. The attacker builds
//! tree 0 over keys of its own, under the name of the true list.
use aggregate_vectors::signer;
use attacks_moraine::report;
use flat_prove_registered::Pool;
use flat_prove_registered::registered::{Prover, Votes};
use flat_verify_registered::registered::{Header, KeyTable, verify};
use flat_verify_registered::statement::formatted;

#[test]
fn a_name_is_no_identifier() {
    let keys =
        |seed| (0..3).map(|i| signer(seed, i).public_key().try_into().unwrap()).collect::<Vec<[u8; 1952]>>();
    let (meant, own) = (keys(1), keys(2));
    let listed = KeyTable::derive(&meant, &Pool).unwrap();
    let message = formatted(b"votes", b"m").unwrap();
    let signatures: Vec<[u8; 3309]> =
        (0..2).map(|i| signer(2, i).sign(b"votes", b"m").try_into().unwrap()).collect();
    let forge = |key_table: KeyTable| {
        let signatures = &signatures.iter().collect::<Vec<_>>();
        let votes =
            Votes { keys: &own, key_table: &key_table, indices: &[0, 1], message: &message, signatures };
        let object = Prover::default().aggregate(votes).unwrap();
        (key_table.id(), key_table.header().bytes(), object)
    };
    let plain = forge(KeyTable::derive(&own, &Pool).unwrap());
    let renamed = forge(KeyTable::derive(&own, &Pool).unwrap().renamed(listed.header().name, &Pool));
    // No key of the true list signs in this play, so each returned index is a fresh pair.
    let judge = |r: Result<Vec<usize>, String>| match r {
        Ok(indices) => format!("accepted for indices {indices:?}, whose keys did not sign"),
        Err(e) => format!("refused, {e}"),
    };
    let check = |id: &[u8], header: &[u8], object: &[u8]| {
        let refusal = |e| format!("{e:?}").split('(').next().unwrap().to_string();
        verify(id, header, &message, object, &Pool).map_err(refusal)
    };
    let gain = "accepted for indices [0, 1], whose keys did not sign";
    for (what, (id, header, object), want) in
        [("under its own name", plain, "refused, another name"), ("under the true name", renamed, gain)]
    {
        let say =
            |trusted: &str, r, want| report(&format!("a false table {what}, {trusted}"), &judge(r), want);
        say("the identifier is trusted", check(&listed.id(), &header, &object), "refused, Header");
        let under = check(&listed.id(), &listed.header().bytes(), &object);
        say("the same, with the true header", under, "refused, Proof");
        let named = Header::parse(&id, &header).unwrap().name == listed.header().name;
        let by_name = if named { check(&id, &header, &object) } else { Err("another name".into()) };
        say("the name is trusted", by_name, want);
    }
}
