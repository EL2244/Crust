# Fuzzing

libFuzzer feeds altered bytes to functions that read proofs, signatures, ciphertexts, transactions, blocks or requests from outside. There are 189 targets in 175 functions. Any crash, panic, hang, allocation of more than 2 GB or report from the [sanitizers](../README.md#sanitizers-miri-and-fuzzing) fails the run.

| List | Targets | What they read |
|-|-|-|
| [c](c.toml), [rust](rust.toml) | 35, 49 | Objects of the designs' ledgers and of their main parts |
| [more-c](more-c.toml), [more-rust](more-rust.toml) | 45, 35 | Proofs, signatures, ciphertexts and replies of the other prototypes |
| [blocks](blocks.toml) | 13 | The block proofs of the one-proof and flat designs and the masked seal, with their lists and payments |
| [firmware](firmware.toml) | 6 | Requests to three devices, and signatures for a device's ML-DSA verifier |
| [python](python.toml) | 6 | Blocks, payments and requests in three test chains |

    bash ../dynamic.sh fuzz c    # or another list

A verifier needs keys, circuits and ledger state, and an honest input to start from. Since the note's programs hold all of these when they call it, [build.py](build.py) copies the code and inserts a loop at the start of each listed function. A first run of the program stores the inputs that it gives to the function. In a second run, the loop repeats the call on libFuzzer's inputs, with the other arguments as the program left them, and the input of that call joins the stored ones. [hook.c](hook.c) runs libFuzzer on a second stack, passes each input in a buffer of the input's exact length, and counts edges as the fuzzer AFL does. The lists describe each target with these keys:

| Key | Meaning |
|-|-|
| `file`, `function` | The source file, and the text that starts the function |
| `bytes`, `length`, `words` | The argument that comes from outside: bytes, with their length in C, or 64-bit words |
| `call` | The call to repeat, on `data` and `size` |
| `folder`, `build`, `run` | Where and how the program is built and run |
| `fixed`, `from`, `most`, `with`, `control` | The input has one length; the number of the call at which the loop starts; the longest stored input; a folder whose builds take turns with these; the report that a planted fault must cause |

Firmware is compiled for this processor. [wallet_shell.c](wallet_shell.c) gives [the wallet shell](../shared/device-shell/) a board and its two hashes; [wallet_shell.py](wallet_shell.py) checks that it refuses each test request with the same code as the firmware. For three other programs the files `device_*.c` do the same, substituting C for their assembly, and [devices.py](devices.py) compares their answers with the emulated firmware or a reference. An overrun from one member of a device's work area into the next goes undetected except where an array is indexed directly.

For Python, [python.py](python.py) wraps the function when its module loads, calls it repeatedly from the loop in [python.c](python.c) and counts the branches that the interpreter takes. A run fails on any exception other than the program's refusal. The target for blocks turns off the test of the columns' digest, because a sender can recompute it.

[control.c](control.c), [control.rs](control.rs) and [control.py](control.py) hold planted faults. A run passes only if it finds the three in C and Rust, plus the fourth for Python.

Because an altered proof fails at the first hash that covers it, the search seldom gets past that point. It tests the parsers and how the verifiers handle out-of-range lengths, indices and values; it says nothing about soundness. Where `most` is set, inputs with long proofs are cut. Every target is built without the checks for alignment, null pointers, object sizes and the value of a left shift. Nine are also built without further checks, named with their reasons in the lists. Some functions read up to 400 bytes past their input and rely on the caller's padding; their targets pad in the same way. There is no target for the Lean validators, for the signers that take requests of one short form, or for the Python models and reference verifiers.
