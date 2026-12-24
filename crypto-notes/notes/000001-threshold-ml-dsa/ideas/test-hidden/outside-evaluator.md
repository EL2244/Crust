# Outsourced evaluation for threshold-FHE signers

We ask when a signer in a threshold FHE design may receive its homomorphic evaluation from a server and keep only the final decryption step for itself. If the signer accepts evaluated ciphertexts on the basis of signed statements from a set of evaluators with at least one honest member, or of a public proof of the evaluation, the key is not at risk. A test on decrypted values falls short when signers carry on after a failed test and the verdict is visible. None of these *light* signers saves bytes: set beside Graupel, each trades evaluation work for a large download, and approval checks perform better under the same trust.

## Setting

Threshold fully homomorphic encryption (FHE) underlies two signing designs: [Graupel](graupel.md) and [the generic signer](../walls/generic.md) from the lower-bound pages. In each, all parties run the same homomorphic evaluation on public ciphertexts, which accounts for nearly all of a party's work. No secret is used before the last step, in which the party multiplies a ciphertext by its key share and adds *flooding noise*, which is large enough to hide the share.

Since every party computes the same thing from public data, one server could run the evaluation once on behalf of all of them. A *light* signer obtains the evaluated ciphertexts from an outside source and carries out the last step only. The saving is noted in [THED](../published/published-stock.md), the published threshold scheme underlying Graupel's encrypted nonce, for passive parties that follow the protocol.

The obstacle is the linearity of the last step in the share. Decrypting a ciphertext picked by someone else makes a party a [decryption oracle](obstacles.md#signing-under-fhe). Self-evaluating signers escape this because they decrypt nothing they have not computed themselves. A light signer abandons that rule and must find another binding between the bytes it decrypts and the true evaluation. Two bindings work: attestations and proofs. A test on decrypted values does not.

## Attestations by evaluators

*Evaluators* are parties that carry out the evaluation for others. An evaluator signs, or authenticates with a MAC, a string made up of the key's name, the input and a hash of the evaluator's output. The signature or tag obtained this way is an *attestation*, which the proofs term a *voucher*. The name is a hash of all the key's public data, which take in the ciphertexts and the lists of evaluators, and the evaluator computes it from the bytes it actually evaluates on, never from the request. Were it otherwise, the coordinator would query an honest evaluator on data with a different ciphertext, the attestation would be accepted, and the signers would decrypt an evaluation the coordinator picked, which against the generic signer delivers $`\mathbf{s}_1`$. Attestation keys sign no strings but these, and no key stands twice. A MAC key belongs to one evaluator and one signer, since any signer that shares it can attest to the others. In Graupel the string also records the name of the step it belongs to, along with either the session and a block's position or the batch, the attempt, the challenge and the reported value. Strip these out, and a true block of an earlier coin is played again with its nonces facing a second challenge, or a true ciphertext for a different value releases rejected responses.

The signer assembles the same string without help, taking the key's name and the input from its own record and hashing the bytes that reached it, and counts the distinct listed evaluators whose attestations verify against that string. It applies its share only once the count is reached, and only to the bytes that it hashed. Every honest evaluator executes the same deterministic program. If even one counted evaluator is honest, the bytes received are byte for byte those the signer would have computed. In this way an attacker on the light signer is recast as an attacker on a signer that evaluates for itself, and this attacker plays the evaluators. The bound is the self-evaluating signer's, extended by a term for forged attestations and a term for hash collisions.<sup>[proof](../../proofs/outside-evaluator.md#2-vouchers), with the rules, for the unmasked generic signer with no proofs on answers and for Graupel; Lean for [that form](../../lean/LowerBounds/Generic/Outside/Main.lean "LowerBounds.Generic.Outside.Main.with_signatures, with_tags") and for [Graupel](../../lean/Graupel/Outside/Main.lean "Graupel.Outside.Main.with_signatures, with_tags")</sup> Graupel's game has SampleInBall take 256 bytes from one hash answer and settle for a lighter challenge should those bytes not suffice. For a uniform answer this happens with chance at most $`2^{-425}`$ ([bounds](../../lean/BOUNDS.md#s3)).

Which attestations count can be chosen. In the rules below, $`f`$ bounds the corrupt servers among all those listed:

- one trusted server;
- $`f + 1`$ servers that agree on the answer;
- an outsider holding no key share, and $`f' + 1`$ key holders who evaluate as well.

In the last rule $`f'`$ is a separate bound, on the corrupt holders among those listed as evaluators, and each count is met on its own list. Taking turns, the holders split the work: at $`f' = 0`$ with 25 holders, each evaluates one Graupel block out of every 25. When the outsider is honest, the rule is secure against $`T - 1`$ corrupt holders, the most the threshold allows. When the outsider lies, the rule is still secure against $`f' \lt T`$ corrupt holders, because one of the $`f' + 1`$ attesting holders is then honest.

Apart from its attestation keys, an outsider holds no secret. Someone who reads its disk and memory after the signers have stopped for good does not get the group's key.

## Attacks when all attestations are false

If every counted attestation is false, the key is soon lost, even though no signer is corrupt and no test fails. The encrypted key is among the public data, so an evaluator in collusion with the coordinator can add it to what the signers decrypt.

- *Graupel.* The evaluator adds about $`q/9`$ times the encrypted $`\mathbf{s}_1`$ to one nonce. A key coefficient has nine possible values, which gives nine possible positions modulo $`q`$ for each coefficient of the response. The key can be computed from the first response released on a nonce altered this way ([the attack](../../proofs/outside-evaluator.md#31-with-no-refusal), [its run](../../code/calc/variants/outside_eval_nonce.py)).
- *The generic signer.* The evaluator plants key bits underneath the signature's bits, at a scale that decoding discards and the flooding noise leaves visible. Reading them takes one request, and the signature verifies as before ([the attack](../../proofs/outside-evaluator.md#31-with-no-refusal), [its run](../../code/calc/variants/outside_eval_barrier.py)).

## Tests on decrypted values

An alternative is to guard each decryption so that only a verdict, pass or fail, is seen. A MAC under the encryption does this, and so does Graupel's [lock](graupel-lock.md). The verdict still leaks the key. The evaluator adds a ciphertext of $`(x - a)R`$, for a key coefficient $`x`$, a guess $`a`$ and a large $`R`$. A correct guess decrypts cleanly and passes; a wrong one decrypts to garbage and fails. If signers continue after a failure and the verdict is visible, a few thousand runs give the key.<sup>[proof](../../proofs/outside-evaluator.md#32-tests-on-phases) and [Lean](../../lean/Graupel/Outside/Statement/Phases.lean "cycles, uniform, votes") for a class of forms</sup> For the lock this argument is a sketch.

This attack cannot do without runs after a failure, so a signer could stop for good at its first failed test. This does not protect the forms considered here. The attacks of the previous section succeed with no failed test, and the coordinator sees every verdict earlier than any signer and can drop a failing run.

False bytes from a correct guess decrypt well nevertheless. It follows that a test must reject bytes that decrypt well in any setting where an evaluator can add such ciphertexts, a wrong guess can be seen and signers go on after a failure. A binding to the bytes of the true evaluation makes this possible, and an attestation is one such binding.

## Proofs of correct evaluation

A public proof of the evaluation offers another binding, as [Asharov et al., 2012](../../references.md#ajltvw12) note for MPC under threshold FHE. With such a proof anybody can evaluate, and a lying evaluator can at worst cause a delay. To that end the signer fetches the proof system, its reference string (drawn by the dealer on fresh coins that it then erases) and the statement from its own record and message, never from the evaluator, and decrypts only bytes that have been proved. Otherwise the evaluator proves other ciphertexts, which surrender the key, or another message, which then gets signed. With the statement a deterministic computation, the proof must be sound on inputs chosen after its reference string, while knowledge soundness and zero knowledge are not required.<sup>[proof](../../proofs/outside-evaluator.md#2-vouchers) for the generic signer</sup> For the generic signer, a proof system of this sort follows from LWE with no random oracle, through the delegation of RAM computations in [Choudhuri, Jain and Jin, 2021](../../references.md#cjj21). Graupel has one outstanding step. Its noise bounds are computed in floating point, while a prover needs them in integers.

This kind of proof is expensive. One candidate, [PRISM](https://eprint.iacr.org/2026/1956), is a published prover for computations in standard BGV and CKKS. In its variant without zero knowledge the verifier is public. On the cases that its authors report, verifying takes longer than the evaluation itself (their Table 7), so it would not make a signer lighter.

## Cost and comparison with approval checks

None of the light signers saves bytes. A light signer sends the same messages as a signer of Graupel and also downloads the ciphertexts that it would have computed, so it trades evaluation work for a large download.

Moreover, the trust it assumes is wider than it seems. The section above showed that evaluators whose attestations are accepted can read the key with help from the coordinator. In effect, accepting attestations means letting outsiders hold the key. When outsiders are allowed to hold it, an [approval check](../test-split/two-halves-wider.md) performs considerably better against the same corruptions. In such a check the key is divided into two halves, and at least one half is in the custody of someone outside the group. The parties of the group act as *approvers*, and no signature is made before $`T`$ of them have each sent a tag. There are two *gated* forms, in which Graupel runs at 2 of 2 behind a check of this kind:

- each of two servers holds a half and waits for $`T`$ tags;
- one half is held by an outsider and the other is stored by every key holder, with the holders doing the work in rotation.

Under either form, the check stands in for Graupel's approval in the first round after the message, and approval comes about in no other way. The key is dealt with no committee, so no step moves it. Each side counts tags from $`T`$ distinct approvers, with each tag naming the approver, the key, the side, the message and the session, all as this side computed them. Drop that, and a tag also works for another message, or one approver counts $`T`$ times. A server, or the outsider, checks each tag under a key that it shares with that approver alone, or else one corrupt approver makes all $`T`$ tags. In the second form the holders check tags under a common key withheld from the outsider, or else a corrupt outsider approves for itself. A holder at work draws fresh coins for each batch and keeps the batch within one process, or else two holders answer on one nonce and betray their half to the outsider. The outsider teamed with one holder has the key.

The [same check in front of Rime](../test-split/two-halves-wider.md) costs fewer rounds, less work and fewer bytes for each approver. For that reason the gated forms of Graupel are the better choice in only two respects: in the bytes a server sends, and where nothing beyond the standards may underpin the signature's distribution (rung 1 of [the ranking of assumptions](../ground/assumptions.md)). Any approval check has one disadvantage, in that the key is permanently out of the signers' sole control. Whoever reads both halves possesses it, even long after the last signature.

## Limitations

- Evaluators are trusted with the key for as long as signers accept their attestations, which includes all the time in which a share is loaded and an approval stands, since the coordinator can send an approved request again over false bytes. To make progress despite $`f`$ silent evaluators, $`2f + 1`$ of them are needed.
- An evaluator, attesting as often as asked and using no randomness, must guard its attestation key and its evaluation against faults. Anyone may send it requests and no rule limits them, so a reduction also does the evaluators' work, and operators keep the number of strings signed under one ML-DSA key below $`2^{64}`$.
- The presentation here assumes a dealt key shared by the signers, static corruption and classical queries. The lists of evaluators and their keys are fixed with the key, and resharing is not covered.

## Credit

THED names the light signer for passive parties. That a public proof of the evaluation serves MPC under threshold FHE was noted by Asharov, Jain, López-Alt, Tromer, Vaikuntanathan and Wichs (2012). We put a proof of this kind to work as the binding for a light signer. PRISM is our example of a published prover for such evaluations.
