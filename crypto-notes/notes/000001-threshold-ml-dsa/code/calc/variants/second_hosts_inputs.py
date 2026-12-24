"""Hosts beside second committees: they take words and messages and make the tests of Tables 4a, 5a and 9a in proofs/second-committees.md.

Run: python3 second_hosts_inputs.py
Models: hosts with a disk and a memory, words of callers and operators, dealers, moves, erasure, restarts and falls, for Graupel, Gyre, Pingo and Glaze.
KEM, signatures, hashes, tags, key generations and pools are ideal, and no stock signature is made. Values are forms over a small field, and the rank of the view decides whether the key shows. Of the tests of the bases the hosts make those that the modules print, and a row names each one that it drops.
Sizes: Graupel 2 of 3, Gyre 3 of 4 with one cheater, Pingo and Glaze one signer set of three on additive shares. Callers and operators give each word that a play asks for. They test reports under (c) and the dealer of a link at a place, and nothing else.
Each step of a host of Graupel reads the record that answers from disk. The map of the dealer and the end of its deal stand only in the plays on late falls.
Not modelled in Graupel: key generation, reports to a dealer, marks, the lists and weights of a move, nonces, noise, ciphertexts. In Gyre: the rules on labels, the check, tags (signatures stand for them), words to give up.
In Pingo and Glaze: forms, sets, contexts, confirmations and signed keys of the reservation, recoveries, open sessions of the engine.
A play keeps the committees of the key fit and each unfit target unagreed. Rows marked [step] show only that a step of the proof fails, and rows marked [limit] lie outside the theorems.
"""
import sys

import _second_glaze
import _second_graupel_plays
import _second_gyre_plays
from _inputs_kit import controls

fails = []


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text)
    ok or fails.append(text)


for name, table, idle, honest, make in [(x, m.table, m.idle, m.honest, m.make) for x, m in (("Graupel", _second_graupel_plays), ("Gyre", _second_gyre_plays))] + _second_glaze.designs:
    print(name + dict(Graupel=": " + _second_graupel_plays.note, Gyre=": " + _second_gyre_plays.note).get(name, ""))
    controls(check, table, idle, honest, make)
sys.exit(bool(fails))
