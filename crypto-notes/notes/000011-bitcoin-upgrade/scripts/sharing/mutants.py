#!/usr/bin/env python3
"""Break model.py one line at a time, and report which parts of check.py notice (Appendix F).

python3 mutants.py    (five minutes on one core)
"""

import contextlib
import io
import sys
from multiprocessing import Pool
from pathlib import Path
from types import ModuleType

SHRINCS = "self.check_shrincs(key[:48], m, arg, length)"
MUTANTS = [  # what breaks, the text replaced, and its replacement
    ("nothing", "", ""),
    ("the sighash need not be listed", " and m in hashes)", ")"),
    ("a record's signature is unchecked", "self.verify(key, list_hash(key, hashes), e[p + 2 : end])", "pass"),
    ("only the first sighash is signed", "key, *hashes)", "key, *hashes[:1])"),
    ("the list is signed in sorted order", "key, *hashes)", "key, *sorted(hashes))"),
    ("the list is signed as a set", "key, *hashes)", "key, *sorted(set(hashes)))"),
    ("bytes may follow a record", "need(end == length)", "pass"),
    ("bytes may follow a reference", "length == 5 and ", ""),
    ("only the record flag is signed", "else kind]", "else kind & ~REFERENCE]"),
    ("only the reference flag is signed", "else kind]", "else kind & ~RECORD]"),
    ("a hybrid's EC part is unchecked", " and arg[length:] == sign(key[-66:], m, 132)", ""),
    (
        "a reference needs its target's script to run",
        "signer, hashes, _ =",
        "need(self.rules.upgraded or SUCCESS not in parse(self.tx.ins[j].parts()[1])); signer, hashes, _ =",
    ),
    ("references are cached", SHRINCS, f"(m, arg) in SEEN or {SHRINCS}; arg[0] & REFERENCE and SEEN.add((m, arg))"),
    ("records are not cached", "if e not in self.opened:", "if True:"),
    ("there is no budget", "need(budget >= 0)", "pass"),
    ("the reserved type is never enforced", "if reserved and not self.rules.upgraded", "if reserved"),
    ("old nodes reject five-byte signatures", "return 50 * bool(arg)", "need(len(arg) != 5); return 50 * bool(arg)"),
    ("hash locks are unchecked", "need(pop() == pop())", "pop(), pop()"),
    ("the Merkle path is unchecked", "need(node == x.root)", "pass"),
    ("the sighash omits the outputs", "m.append(sha(*tx.outs))", "pass"),
    ("... the one output of SINGLE", "m.append(sha(tx.outs[i]))", "pass"),
    ("... the outpoints", "lambda y: y.outpoint,", ""),
    ("... the outpoint of ANYONECANPAY", "m.append(x.outpoint + ", "m.append("),
    ("... the amounts", "lambda y: le(y.amount, 8),", ""),
    ("... the sequence numbers", "lambda y: le(y.sequence, 4),", ""),
    ("... the lock time", ", le(tx.locktime, 4)]", "]"),
    ("... the input's index", "else le(i, 4))", 'else b"")'),
    ("... the annex", "m.append(sha(var(annex)))", "pass"),
    ("... the leaf", "leaf_hash(control[0], code), b", "b"),
    ("... the code separator", "le(codesep, 4))", 'b"")'),
]
# The proofs of Appendix F hold without these parts of the rule, so no test should notice them.
HARMLESS = [
    # The check already compares the record's key with the script's, and verifies under it.
    ("the list's hash omits the key", '"SharedSig", key,', '"SharedSig",'),
    # The two hashes' inputs differ in length (see lengths). The tag keeps them apart if sighashes grow.
    ("the list's hash has the sighash's tag", '"SharedSig"', '"TapSighash"'),
    # That byte is outside the signed list. An ordinary argument cannot be altered to hold a record,
    # and a reference is too short to.
    ("a reference ignores its target's first byte", " and e[0] & FLAGS == RECORD and e[0] & ~FLAGS in TYPES", ""),
]


def lengths():
    """The lengths, modulo 32, of what is hashed to make a sighash. A key and a list give 16."""
    import model

    seen, tagged = set(), model.tagged
    model.tagged = lambda tag, *parts: seen.add((tag, len(b"".join(parts)) % 32)) or tagged(tag, *parts)
    for annex in ([], [b"\x50"]):
        tx = model.Tx([model.Input(bytes(36), bytes(32), [b"", b"\xc2"] + annex)], [b""])
        for kind in model.TYPES:
            for flag in (0, model.RECORD, model.REFERENCE):
                model.sighash(tx, 0, kind | flag)
    return sorted(n for tag, n in seen if tag == b"TapSighash")


def run(name, old, new):
    text = Path("model.py").read_text()
    assert not old or text.count(old) == 1, name
    model = sys.modules["model"] = ModuleType("model")
    exec(text.replace(old, new) + "\nSEEN = set()\n" if old else text, model.__dict__)
    import check

    caught = []
    for part in (check.vector, check.weights, check.attacks):
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                part()
        except AssertionError:
            caught.append(part.__name__)
    seen = check.fuzz("proposed", 1000)
    caught += [f"{seen[c]} {c}" for c in ("unauthorized", "malleated", "chain split") if seen[c]]
    return f"{name:46}{', '.join(caught) or 'not noticed'}"


if __name__ == "__main__":
    print("Tests that fail, and what the fuzzer counts in 50,000 mutated transactions\n")
    with Pool(maxtasksperchild=1) as pool:
        rows = pool.starmap(run, MUTANTS + HARMLESS, 1)
    print(*rows[: len(MUTANTS)], "\nHarmless changes\n", *rows[len(MUTANTS) :], sep="\n")
    print("\nA sighash's input has", " or ".join(map(str, lengths())), "bytes modulo 32, and a list's has 16.")
    unnoticed = [row.endswith("not noticed") for row in rows]
    assert unnoticed == [True] + [False] * (len(MUTANTS) - 1) + [True] * len(HARMLESS) and 16 not in lengths()
