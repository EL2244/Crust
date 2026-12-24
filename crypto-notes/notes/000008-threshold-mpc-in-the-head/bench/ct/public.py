"""The lists of public.py in note 000006, for this note: the entries that concern the MPC, and this note's own."""
MPC, OWN = ("tf-rep3", "tf-shamir", "tf-net"), "../../rust/crates/"

PLACES = [entry for entry in PLACES if entry[0].startswith(MPC)] + [
    (OWN + path, expression, "public(vec![{}])[0]")
    for path, expression in [
        # The input of the last challenge, which is part of the signature.
        ("mqom/src/presignature.rs", "self.public.prefix.signature_id(&self.hidden, message)"),
        # Whether a checksum or a MAC is right.
        ("mqom-threshold/src/key.rs", "ct::eq(sum, &checksum(params, body))"),
        ("mqom-threshold/src/record.rs", "ct::eq(checksum, &Self::checksum(sources, sid, body))"),
        ("mqom-threshold/src/sign.rs", "answer::authentic(&mac_key, &ticket.a, &digests.halves(), ticket.mac)"),
    ]
]
OUTCOMES = [entry for entry in OUTCOMES if entry[0].startswith(MPC)]
