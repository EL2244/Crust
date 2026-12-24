"""The channel's PQC leaves (Appendix A), shared by costs.py and model_check.py.

A commitment transaction has a holder, who can broadcast it, and a peer, who
pre-signs it. A leaf is a conjunction of conditions:

  holder, peer   a signature under that party's key K
  update         the peer's pre-signature under its key U
  derived        the peer's pre-signature under a derived one-time key E
  revocation     the holder's revocation secret for this commitment
  preimage       the payment preimage
  delay          a relative timelock
  expiry         the HTLC's absolute timelock
  locktime       the same timelock, set in the pre-signed transaction

An "offered" HTLC is from the holder, and a "received" one is to the holder.

The funding output has one "commit" leaf for each holder. For cooperative closes,
it also has a PQC leaf (K and K', with no size checks) and an optional ECC leaf.
All four are at depth two. The model checker closes cooperatively only through
the ECC leaf. Both HTLC transactions pay to a "balance" output.

Each leaf checks the exact length of its pre-signature, and a "commit" leaf also
checks that of the holder's signature. These checks protect the fee rate.
"""

PENALTY = ("revocation", "peer")
LEAVES = {
    "funding": {"commit": ("update", "holder")},
    "balance": {"penalty": PENALTY, "delayed": ("holder", "delay")},
    "peer balance": {"sweep": ("peer",)},
    "offered": {
        "penalty": PENALTY,
        "claim": ("preimage", "peer"),
        "timeout": ("derived", "holder", "locktime"),
    },
    "received": {
        "penalty": PENALTY,
        "refund": ("peer", "expiry"),
        "success": ("preimage", "derived", "holder"),
    },
}
