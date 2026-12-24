"""An estimate for the map: what a light signer of Graupel receives when another party evaluates for it.

Run:  python3 evaluators.py              prints the figure and checks it
      python3 evaluators.py --controls   changes the modulus; the check must then fail

A signer needs the second half of each ciphertext of which it takes a share, and both halves of each one that enters a
lock. Rings and moduli are those of specs/graupel.md, section 2.
"""
import sys

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def near(x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    return float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")


HALF = 15360 * (200 if CONTROLS else 6 * 28) / 8  # bytes of one half of a ciphertext under the opening key, six primes of 28 bits

print("What a light signer receives")
graupel = (8 / 7 + 2 * 2) * HALF  # eight halves for a block of seven attempts, and two whole ciphertexts an attempt
print(f"   Graupel: {graupel / 1e6:.2f} MB an attempt")
check("1.7 MB an attempt, as printed for Graupel", near(graupel, 1.7e6, 2))

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
