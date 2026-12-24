"""Sizes of the engine on seeds and of the signers' keys, for each parameter set.

TODAY is what the proofs and specifications print for ML-DSA-65. FIVE is sized for ML-DSA-87 and TWO for ML-DSA-44, so
that no term that grows with the attacker's work and that we size binds below one stock key of that set
(proofs/other-sets-machinery.md). FIVE_RUNS also keeps each chance per run under 2^-251.
"""
from dataclasses import dataclass, replace
from math import ceil, log2

Q = 8380417


@dataclass(frozen=True)
class Profile:
    name: str
    ell: int          # bits of the binary check field K, and of values of K that serve as keys, seeds and locks
    ell_ring: int     # degree of the residue field of a Galois check ring
    field_bits: int   # least size in bits of each other check field
    link_bits: int    # least size in bits of the sums of a link under one modulus
    numbers: int      # log2 of the cap on the numbers of one dealer; a quotient has 23 + numbers bits
    key: int          # bytes of a stored key: seed, pair key, key of a cover, layer key, own key and its fresh bytes
    secret: int       # bytes of a hidden string that a hash call can test: label, row key, bundle entry, lock, token, salt of a commitment
    mac: int          # bytes of a MAC that is only tested online: Join, echo, approval
    digest: int       # bytes of digests, salts of batches, chain values and keys of pages
    fresh: int        # fresh bytes behind a private seed
    verdict_bits: int  # short verdicts, where a profile takes them
    tag: int          # bytes of a tag that serves progress only
    kem_key: int
    kem_ct: int
    claim_sig: int    # bytes of a signature on a claim (robust forms, disputes only)
    streams: str      # the form of long streams that the level allows

    def degree(self, p):
        """Degree of the check field over F_p."""
        return ceil(self.field_bits / log2(p))

    def sums(self, p):
        """Number of sums of a link modulo p."""
        return ceil(self.link_bits / log2(p))

    def element(self, p=2):
        """Bytes of an element of the check field over F_p, with residues packed at their bit length."""
        return ceil(self.ell / 8) if p == 2 else ceil(self.degree(p) * (p - 1).bit_length() / 8)

    def label_digits(self, p):
        """Residues modulo p in a label of a garbled table."""
        return ceil(8 * self.secret / log2(p))


TODAY = Profile("built", 256, 256, 252, 199, 20, 32, 32, 32, 64, 48, 160, 16, 1568, 1568, 4627, "AES or Keccak")
FIVE = Profile("five", 272, 272, 268, 206, 20, 36, 34, 32, 72, 48, 192, 32, 1568, 1568, 4627, "Keccak")
FIVE_RUNS = replace(FIVE, name="five, runs as work", ell=320, ell_ring=272, link_bits=252, verdict_bits=256, mac=36, digest=80)
TWO = Profile("two", 192, 192, 188, 137, 17, 26, 24, 20, 64, 48, 136, 16, 1184, 1088, 3309, "AES or Keccak")
BY_SET = {44: TWO, 65: TODAY, 87: FIVE}

assert (TODAY.degree(Q), TODAY.degree(1021), TODAY.sums(Q), TODAY.sums(1021), TODAY.element(Q), TODAY.element(1021)) == (11, 26, 9, 20, 32, 33)
