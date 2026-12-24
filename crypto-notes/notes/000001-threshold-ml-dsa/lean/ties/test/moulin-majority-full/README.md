# Whole sessions of the translated moulin-majority-full, run and compared with Rust

This folder is a test. No theorem of a tie imports it. The programs are made by [recompile](../recompile/README.md), and [moulin-majority-full-vectors.sh](../moulin-majority-full-vectors.sh) runs them. One play takes from ten minutes to most of an hour on four to nine cores.

## What runs
- Replay/Session.lean runs the plays three (3 of 3), packed (3 of 5, with three signers and two helpers) and reshare (3 of 3 to a new 3 of 3). Each roster, start and call of a party is a move of the game on code at signerProgram (World.lean), so the game's own tests admit the session. Batches and signing sessions go through the calls of Coordinator.code, and key generation and resharing through the same translated Session. Each task, message, reply, share, report, key and signature is compared with the record that examples/transcript.rs of the crate writes, and each signature goes through Fips204's verifier. The driver forms the committee, the salts of a batch, the key file and the framed message itself, since the calls that form them are not translated. It takes from the record only the prefix of the tapes, which the recorder chose as the first on which both signing sessions give a signature.
- Replay/Vectors.lean runs the plays of tests/support/plays.rs through the calls of signerProgram, and compares each line of vectors/runs.txt.
- Replay/Points.lean checks that no [point](../../Refine/MoulinMajorityFull/Proof/ClaimBad.lean), an input of an oracle, that a run asked is a [stop](../../Refine/MoulinMajorityFull/Proof/ClaimFollow.lean) of the claims. Replay/Premises.lean proves their other premises.
- Replay/KemRun.lean runs ML-KEM on the record of the play kem, in Lean's interpreter: keys, encapsulations, true and changed ciphertexts, and keys that pass or are refused.
- As controls, the first byte of a tape, a constant of a translated function, a line of the vector file or two bytes of the record of kem are changed, and the run must fail.

## The class of outside functions
SHA3-512, cSHAKE256, KMACXOF256, SHAKE128 and SHAKE256 are executable and proved equal to the tie's sponge (Sha3Eq, Streams.ext_eq) and to Fips204's (FipsXof). ML-KEM-1024 is executable Lean (KemCore). It is not proved against FIPS 203.

## Trusted
Streams, Held and World give faster forms of the models, each proved equal to its model. Beside the list of recompile, these parts are trusted, and trusted.txt holds the lists of forms with which the script compares each program.
1. Streams.curOf, Streams.quadOf and World.diskOf read the one value that a closure holds, and note writes points to a file.
2. Held integers run as tagged words (Held.hmk, hword and hfits), and extIs compares an address.
3. The drivers (Session, Vectors and the main of Points), and the recorder in Rust.

## What a pass does not show
It is a run on fixed tapes and no theorem. The kernel checks only that the signature of the play three verifies (Signed.lean). signerProgram shows an error, a step with no message and an empty message alike, so a run tells them apart only by the party's next message. The points that are tested for stops are those that the code asked, and it is not shown that the game beside the code asks no others. Two caps on chances over ML-KEM stay premises (Premises.kit_caps). The game's coordinator does not run, since its parties are the game's.
