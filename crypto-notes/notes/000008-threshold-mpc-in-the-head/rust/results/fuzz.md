# Fuzzing

No run ended in a crash, a failed assertion, a report of AddressSanitizer or a verdict that differs from that of the reference code.

## Runs

`fuzz/run.sh 600` on an Intel Xeon processor, from an empty corpus and with `MQOM_LIBRARIES` set, in a build for AVX2 and in one for AVX-512. Each target ran in one process. An edge is a branch of the compiled program that some input took.

| Target | Runs, AVX2 | Edges | Runs, AVX-512 | Edges |
| --- | --: | --: | --: | --: |
| `verify` | 16165 | 1279 | 10326 | 1399 |
| `signer` | 5007 | 1449 | 4515 | 1574 |
| `key_share` | 6771224 | 442 | 6347221 | 441 |
| `rounds` | 125884 | 4562 | 145208 | 8519 |
| `store` | 547681 | 1004 | 658944 | 1006 |
| `config` | 934050 | 1552 | 894805 | 1553 |
| `keygen` | 3866 | 6696 | 3767 | 7226 |
| `presign` | 338 | 11310 | 375 | 18320 |

## Planted faults

`planted.sh` of note 000006 on `fuzz/planted.txt`, in the build for AVX-512, with three processes for each target.

| Target | Planted fault | Found as | After about this many runs |
| --- | --- | --- | --: |
| config | the list of members is not compared | panicked at fuzz_targets/config.rs | 279 |
| key_share | the holder's number is not checked | panicked at fuzz_targets/key_share.rs | 33831 |
| keygen | a missing confirmation is ignored | panicked at fuzz_targets/keygen.rs | 51 |
| keygen | the names of the session are not compared | panicked at fuzz_targets/keygen.rs | 588 |
| presign | an error in the last opening leaves a record | panicked at fuzz_targets/presign.rs | 144 |
| presign | the tag is not checked | panicked at src/cheaters.rs | 15 |
| rounds | a record may name strangers | panicked at src/key.rs | 1539 |
| rounds | a share may be too long | panicked at fuzz_targets/rounds.rs | 4686 |
| rounds | a ticket whose MAC is zero is accepted | panicked at fuzz_targets/rounds.rs | 3459 |
| rounds | overlapping quorums are one too small | panicked at fuzz_targets/rounds.rs | 195 |
| rounds | the threshold of a presignature is not checked | panicked at src/sharing.rs | 222 |
| signer | one zero bit less is enough | panicked at src/lib.rs | 669 |
| signer | the point zero is refused | panicked at src/lib.rs | 57 |
| store | a binding is not written | panicked at src/disk.rs | 18 |
| store | damaged slots are not erased | panicked at src/disk.rs | 30 |
| verify | one trailing byte is accepted | panicked at src/lib.rs | 2106 |
| verify | only seven bytes of the message are hashed | panicked at src/lib.rs | 315 |
