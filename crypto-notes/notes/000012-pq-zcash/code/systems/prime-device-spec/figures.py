"""Figures that the device specification computes: searches for a decryption failure, clashes of short names,
and the load past which the signer's classical figure for many keys is vacuous."""

import math, os, re

CODE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
RATES = {512: 138.8, 768: 164.8, 1024: 174.8}  # -log2 of the failure rates that FIPS 203 gives

# Bits are log2 of the T at which (T + 1) n delta, or (2T + 1)^2 n delta, reaches 1/2.
for accounts in (0, 30):
    for kem, rate in RATES.items():
        room = 2 ** (rate - math.log2(8) - accounts - 1)
        print(
            f"A failing entry, ML-KEM-{kem}, 2^{accounts} accounts of eight keys:"
            f" {math.log2(room - 1):.1f} classical bits, {math.log2((math.sqrt(room) - 1) / 2):.1f} quantum"
        )

print(f"Two equal 64-bit names among 2^20: probability at most 2^{2 * 20 - 65}")

# The signer's figure for 2^30 keys with three more PRF terms, rounded down as on its page, less the calls to sign.
signer = open(os.path.join(CODE, "signing", "recursive-hash-signer", "figures.out")).read()
bits = math.floor(10 * float(re.search(r"^6 PRF: all at 128 [\d.]+ ([\d.]+)", signer, re.M).group(1))) / 10
calls = float(re.search(r"^sign calls [\d.]+ ([\d.]+)", signer, re.M).group(1))
print(f"{bits:.1f} bits at 2^{calls:.1f} calls to sign: vacuous past 2^{bits - calls:.1f} signatures")
