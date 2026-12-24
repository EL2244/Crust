# Rime: Python reference

The Python code in this folder is an executable rendering of [the specification](../../../specs/rime.md), [its variants](../../../specs/rime-variants.md) and the specifications of [one round with no stamp](../../../specs/rime-one-round-plain.md), [clear Rime](../../../specs/rime-clear.md) and [shaped Rime](../../../specs/rime-shaped.md), to be read with those documents open. It is not constant-time, and it erases no secret.

You need Python with [the pinned packages](../../calc/requirements.txt), as [the page on the code](../../README.md#how-do-i-run-it) installs them.

## Usage

    python3 demo.py                  # each form once; OpenSSL verifies the signatures
    python3 demo.py masked-65 3 5    # one parameter set at one size
    python3 -m unittest              # cheating parties and malformed input
    python3 pins.py narrow           # literals of the crate's unit tests, formed again (also shaped, clear)
    python3 vectors.py check         # the files in ../vectors; the Rust crate passes them for the forms it builds

The demo makes stock ML-DSA signatures, has OpenSSL's unmodified verifier check each one and prints its verdicts.

## Files

| File | Contents |
|-|-|
| fips.py | SHAKE, KMACXOF256, ML-DSA-65 and -87, ML-KEM-1024 |
| suites.py | the parameter sets and their tables |
| core.py | encodings, hashes, samplers, pieces (the short parts of the key, each known to its holders) and shares, key check, accept test, steering, combining |
| keygen.py | key generation, recovery data, recovery, acknowledgements |
| sign.py | signer and coordinator, with masked responses and with accept bits first, and the options of the parameter-set byte |
| open_form.py, stamped.py, two_signers.py, repair.py | the other variants |
| plain.py, clear_form.py, shaped.py | one round with no stamp, the clear form and shaped nonces |
| test_reference.py, test_clear.py, test_shaped.py | the unit tests |
| honest.py | whole honest runs with a log of every message |
