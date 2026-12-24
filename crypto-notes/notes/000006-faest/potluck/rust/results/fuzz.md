# Fuzzing

No run ended in a crash, a failed assertion, a report of AddressSanitizer or a verdict that differs from that of the reference code.

## Runs

`fuzz/run.sh 600` on an Intel Xeon, from an empty corpus and with `FAEST_LIBRARY` set, in a build for AVX2 and in one for AVX-512. Each target ran in one process. An edge is a branch of the compiled program that some input took.

| Target | Runs, AVX2 | Edges | Runs, AVX-512 | Edges |
| --- | --: | --: | --: | --: |
| `verify` | 26793 | 1739 | 54979 | 2280 |
| `signer` | 10653 | 1892 | 11802 | 2434 |
| `key_share` | 7699836 | 514 | 8179788 | 509 |
| `rounds` | 190408 | 6557 | 158944 | 11947 |
| `store` | 674131 | 1110 | 733283 | 1109 |
| `service` | 556685 | 2012 | 659776 | 2101 |
| `config` | 3231199 | 1144 | 3623432 | 1068 |
| `channel` | 34699 | 2668 | 27764 | 3078 |
| `primitives` | 196365 | 2649 | 237284 | 3135 |
| `bits` | 274083 | 775 | 251904 | 1418 |
| `mpc` | 1963 | 10757 | 2072 | 15871 |
| `keygen` | 3183 | 8335 | 3654 | 8602 |
| `reshare` | 1913 | 8781 | 2127 | 9045 |
| `presign` | 264 | 14061 | 275 | 23044 |

## Planted faults

`fuzz/planted.sh`, in the build for AVX-512, with one process for each fault but three, which a single process can miss within ten minutes: the rows for the tag of an opening, the names of the session and the confirmations of different sharings are from runs with six.

| Target | Planted fault | Found as | After about this many runs |
| --- | --- | --- | --: |
| bits | a window may end one word after the row | panicked at src/bits.rs | 71 |
| bits | freed blocks are not wiped to the end | panicked at src/bits.rs | 19 |
| channel | an error is not final | panicked at fuzz_targets/channel.rs | 118 |
| channel | the confirmation is not checked | panicked at fuzz_targets/channel.rs | 26 |
| channel | the depth is not authenticated | panicked at fuzz_targets/channel.rs | 524 |
| config | a party without an address is accepted | panicked at fuzz_targets/config.rs | 11641 |
| key_share | the holder's number is not checked | panicked at fuzz_targets/key_share.rs | 11485 |
| keygen | a missing confirmation is ignored | panicked at fuzz_targets/keygen.rs | 14 |
| keygen | an imported key is not compared | panicked at src/keys.rs | 104 |
| keygen | the first large product is not recorded | panicked at src/keys.rs | 70 |
| keygen | the names of the session are not compared | panicked at src/keys.rs | 1356 |
| mpc | Shamir shares are sent before the check | panicked at fuzz_targets/mpc.rs | 24 |
| mpc | an error is not final | panicked at fuzz_targets/mpc.rs | 9 |
| mpc | masked products are not recorded | panicked at fuzz_targets/mpc.rs | 557 |
| mpc | padding is taken as received | panicked at src/testing/program.rs | 5 |
| mpc | replicated shares are sent before the check | panicked at fuzz_targets/mpc.rs | 126 |
| mpc | the last share of an opening is not compared | panicked at fuzz_targets/mpc.rs | 510 |
| mpc | the tag of an opening leaves out the last bytes | panicked at fuzz_targets/mpc.rs | 13632 |
| presign | an error in the last opening leaves a record | panicked at fuzz_targets/presign.rs | 4 |
| presign | products are not checked | panicked at fuzz_targets/presign.rs | 73 |
| presign | the tag is not checked | panicked at src/cheaters.rs | 116 |
| primitives | a failed opening leaves the plaintext | panicked at src/primitives.rs | 30 |
| primitives | the modulus check accepts q | panicked at src/primitives.rs | 1354 |
| reshare | confirmations may name different sharings | panicked at fuzz_targets/reshare.rs | 3180 |
| reshare | the range of an identity is not checked | panicked at src/parties.rs | 1227 |
| reshare | the tag is not checked | panicked at fuzz_targets/reshare.rs | 32 |
| rounds | a record may name strangers | panicked at src/key.rs | 40977 |
| rounds | a ticket whose MAC is zero is accepted | panicked at fuzz_targets/rounds.rs | 1829 |
| rounds | shares of strangers are not refused | panicked at fuzz_targets/rounds.rs | 158 |
| rounds | the reserved byte is ignored | panicked at fuzz_targets/rounds.rs | 104435 |
| service | overlapping quorums are one too small | panicked at fuzz_targets/service.rs | 1651 |
| service | trailing bytes of a call are accepted | panicked at fuzz_targets/service.rs | 86 |
| signer | one grinding bit is not checked | panicked at src/lib.rs | 27 |
| signer | the verifier wants a counter below 2^30 | panicked at fuzz_targets/signer.rs | 38 |
| store | a binding is not written | panicked at src/disk.rs | 44 |
| store | damaged slots are not erased | panicked at src/disk.rs | 47 |
| verify | the padding of the opening is not checked | panicked at fuzz_targets/verify.rs | 1944 |
| verify | trailing bytes are accepted | panicked at fuzz_targets/verify.rs | 376 |
