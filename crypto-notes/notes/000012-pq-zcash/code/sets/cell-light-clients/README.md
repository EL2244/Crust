# Light wallets in the cell design

These programs go with [the page on light wallets](../../../notes/sets/cell-light-clients.md). `sh run.sh` builds the three C programs and writes their `.out` files; those with times are headed by the processor's name. It needs clang, OpenSSL 3.5 or later, AES-NI and AVX-512 with VNNI. Times are the fastest of several warm runs on one core. All keys and seeds come from `rand()`, for testing only.

## The two-stage trial (Section 1)

`trial.c` has ML-KEM-1024 in portable C, the wrapper around it, and both trials for one account with its eight keys. It checks ML-KEM against OpenSSL and the trials against each other, and times them under three sets of compiler flags. [The leak tests](../../../bench/ct/README.md) cover both trials.

`stage_one.c` times stage 1 as a server would run it. It runs ML-KEM's inner decryption for 32 keys at once, and checks the result against schoolbook arithmetic. Keccak permutations on dummy inputs stand in for the stage's five hashes, and the program prints the time per key with 0, 5 and 6 of them, three runs each, and a checksum bit in parentheses. The ciphertext's transform, which all keys share, is not timed. Of the programs here, only `trial.c` is tested for branches and addresses that depend on secrets.

`staged_equivalence.py` compares the trials on a plain Python model with two accounts, on 20 valid ciphertexts and 20 of each of nine malformed kinds. It rebuilds each accepted ciphertext from its seed, as a light wallet would. The last column of `staged_equivalence.out` is a running count of the malformed ciphertexts that stage 2 would accept if it ignored the pass bit.

## Private reads (Section 3)

`xor_reads.c` has a distributed point function on AES and a server's answer to four or eight slots. It checks that the two answers give the row, and times one server on tables of random bytes: whole tables for 100 transactions per second, and 200,000 rows of those for 50,000. Its memory accesses depend on the keys that it is sent.

## Costs (Section 0)

`python3 costs.py` computes the bytes per cell and per day at each level, the sizes of rows, replies and uploads, the servers' time and storage, and the term for the point function in the theorem of Section 3, from the layouts that it states and the three saved timings. Its output is `costs.out`.
