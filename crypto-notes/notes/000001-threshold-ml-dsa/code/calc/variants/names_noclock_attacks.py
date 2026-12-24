"""Plays of a corrupt coordinator, corrupt holders and the network against the holders of Yedoma with no clock, for rows of Tables A to E (proofs/exact-no-clock.md).

Run: python3 names_noclock_attacks.py        (a few minutes)
Each play must fail under all rules and work with the rules of its row dropped. Rows for which no move was found are listed apart.
Keys, nonces, points, checks, accounts and signatures have the sizes of ML-DSA-65, and a stock verifier judges signatures. Key generation and full batches are ideal, and run on values.
What a holder does with a malformed value once a test of form or kind is dropped is the reading of this code, and the lines of these plays name it.
"""
import _names_noclock_plays_a as A
import _names_noclock_plays_c as C
from _names_noclock_plays import *

def honest(net): w = World(net, bad=()); a, gate, m = w.fit("sign", gates=1, k=2); return w.g.verify(Co(w).serve((a,), (gate,), m)[1], m)
def batch(net): return small(net, 2)[:2] == (True, True)
main(A.TABLE + C.TABLE, A.IDLE + C.IDLE, [honest, batch])
