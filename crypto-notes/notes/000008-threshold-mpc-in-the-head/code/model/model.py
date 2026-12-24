"""Searches the two models for violations, as they stand and with clauses altered.

    python3 model.py [-j PROCESSES] [-x FACTOR] [-k WORD] [-t]

-x scales the effort, -k runs only the alterations whose names contain WORD, and -t prints traces.
The exit status is 1 if an unaltered model shows a violation or cannot finish an honest run, or if
the alterations without a violation are not those in NOT_CAUGHT.
"""
import argparse
import sys
from multiprocessing import get_context

from preprocessing import Preprocessing
from protocol import Protocol
from search import run_altered, run_unaltered

THREE, FOUR, FIVE = (1, 2, 3), (1, 2, 3, 4), (1, 2, 3, 4, 5)


def figure(mode, t, corrupt, sets, q, **more):
    return dict(mode=mode, n=max(sets[0]), t=t, corrupt=corrupt, sets=sets, q=q, **more)


# label: (parameters, bound on deviations, effort of explore, effort of fuzz)
PROTOCOL_SIZES = {
    "game 2/3": (figure("game", 2, (1,), (THREE,), 2), 4, 5, 0),
    "game 2/3, sel fails": (figure("game", 2, (1,), (THREE,), 2, sel_fails=True), 3, 3, 0),
    "game 2/3, honest signers": (figure("game", 2, (1,), ((2, 3),), 2), 4, 1, 0),
    "game 2/3, two sessions": (figure("game", 2, (1,), (THREE, THREE), 2), 2, 7, 2),
    "game 3/4": (figure("game", 3, (1, 2), (FOUR,), 3), 3, 5, 1),
    "game 3/4, one corrupt": (figure("game", 3, (1,), (FOUR,), 3), 2, 5, 1),
    "game 3/5": (figure("game", 3, (1, 2), ((1, 3, 4, 5),), 3), 1, 2, 2),
    "steps": (figure("game", 2, (1,), (THREE,), 2, steps=True), 4, 4, 1),
    "steps, two sessions": (figure("game", 2, (1,), (THREE, THREE), 2, steps=True), 2, 9, 3),
    "steps, two keys": (figure("game", 2, (1,), (THREE, THREE), 2, steps=True, keys=2), 2, 5, 2),
    "rule 2/3": (figure("rule", 2, (1,), (THREE,), 3, restarts=True), 7, 20, 0),
    "rule 2/4": (figure("rule", 2, (1,), (FOUR,), 3, restarts=True), 3, 8, 2),
    "rule 3/4": (figure("rule", 3, (1, 2), (FOUR,), 4, restarts=True, sel_fails=True), 6, 2, 0),
    "coordinator": (figure("coordinator", 2, (1,), (THREE, THREE), 3), 3, 2, 0),
    "coordinator, sel fails": (figure("coordinator", 2, (1,), (THREE, THREE), 2, sel_fails=True), 3, 2, 0),
    "full 2/3": (figure("full", 2, (1,), (THREE,), 2), 2, 2, 0),
    "full 3/4": (figure("full", 3, (1, 2), (FOUR,), 3), 2, 5, 0),
    "full 2/3, two sessions": (figure("full", 2, (1,), (THREE, THREE), 2), 0, 9, 0),
    "full 2/4": (figure("full", 2, (1,), (FOUR,), 2), 0, 0, 3),
    "full 3/4, one corrupt": (figure("full", 3, (1,), (FOUR,), 3), 0, 0, 3),
    "full 3/5": (figure("full", 3, (1, 2), (FIVE,), 3), 0, 0, 4),
}

PREPROCESSING_SIZES = {
    "one run 2/3": (dict(n=3, t=2, corrupt=(1,), runs=1, parallel=0, recheck=True, end="signed"), 4, 2, 0),
    "three runs 2/3": (dict(n=3, t=2, corrupt=(1,), runs=3, parallel=0, recheck=False, end="stopped"), 3, 40, 2),
    "two runs 3/5": (dict(n=5, t=3, corrupt=(1, 2), runs=2, parallel=1, recheck=False, end="signed"), 2, 15, 2),
}

# (sizes, factor on their efforts, alterations); switches joined by + are on together
PROTOCOL_ALTERATIONS = [
    (("game 2/3", "game 2/3, honest signers", "game 3/4", "game 2/3, two sessions",
      "game 2/3, sel fails", "game 3/4, one corrupt", "full 2/3", "full 3/4"), 0.2, """
     seed-kept seed-no-sid seed-kept+seed-no-sid seed-no-i seed-not-uniform seed-parts-overlap
     channels-read inputs-unauthenticated tree-kept point-zero degree-low one-polynomial one-mac-key
     no-pad-s no-pad-p a-public share-for-outsider helper-holds-pair-keys one-pair-key storage-read
     Q-with-repeats Q-ordered complete-by-list S-reported digest-reported no-own-in-Q no-Q-in-S
     no-Q-size no-masks mask-no-sid mask-no-Q mask-no-digest mask-one-element mask-input-joined
     no-mac-test mac-no-a mac-no-digest mac-no-beta a-any-length a-tail-ignored digest-kept
     pub-reported counter-reported"""),
    (("steps", "steps, two sessions"), 1, """
     default-input input-no-sid input-again sid-not-new input-again+input-newest+seed-newest
     input-again+sid-not-new seen-volatile batch-one-sid output-no-sid store-at-input
     store-two-steps one-slot-for-pub pub-relayed"""),
    (("steps, two keys",), 1, """
     seed-no-pk output-no-pk mask-no-pk digest-no-pk mask-no-pk+digest-no-pk"""),
    (("rule 2/3", "rule 3/4", "rule 2/4"), 1, """
     no-approval approval-no-quorum no-quorum-rule rule-majority rule-one-less rule-at-one-holder
     no-record record-by-quorum record-under-two-names record-two-steps record-after-answer
     record-volatile record-freed disk-restored"""),
    (("coordinator", "coordinator, sel fails"), 1, "weights-by-position no-verify"),
]

NOT_CAUGHT = """
    seed-kept seed-no-sid mask-no-pk digest-no-pk input-again sid-not-new seed-no-i mac-no-beta
    no-fifth-power no-own-in-Q Q-ordered check-before-outputs input-again+input-newest+seed-newest""".split()

# The alterations that weaken a clause of the conditions C1 to C7 (paper, section 7).
CONDITIONS = {
    "C1": (Protocol, """a-any-length a-tail-ignored Q-with-repeats record-under-two-names mask-input-joined"""),
    "C2": (Protocol, """S-reported digest-reported digest-kept counter-reported pub-reported
           weights-by-position"""),
    "C3": (Protocol, """input-again sid-not-new input-again+sid-not-new seen-volatile input-no-sid output-no-sid
           output-no-pk batch-one-sid default-input"""),
    "C4": (Protocol, """store-at-input store-two-steps one-slot-for-pub pub-relayed"""),
    "C5": (Protocol, """seed-kept seed-kept+seed-no-sid seed-not-uniform seed-parts-overlap mask-one-element
           one-pair-key mask-no-sid mask-no-Q mask-no-digest"""),
    "C6": (Protocol, """no-approval approval-no-quorum rule-at-one-holder no-record record-by-quorum
           record-two-steps record-after-answer record-volatile record-freed disk-restored"""),
    "C7": (Preprocessing, """committee-size-untested committee-untested key-input-twice no-key-check
           check-before-outputs check-after-outputs multiplier-kept multiplier-public challenge-reported
           public-values-differ"""),
}


def call(job):
    function, *args = job
    return function(*args)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("-j", type=int, default=1)
    parser.add_argument("-x", type=float, default=1)
    parser.add_argument("-k", default="")
    parser.add_argument("-t", action="store_true")
    args = parser.parse_args()

    unaltered = ([(Protocol, *item) for item in PROTOCOL_SIZES.items()]
                 + [(Preprocessing, *item) for item in PREPROCESSING_SIZES.items()])
    altered = [(Protocol, name, {s: PROTOCOL_SIZES[s] for s in sizes}, factor)
               for sizes, factor, names in PROTOCOL_ALTERATIONS for name in names.split()]
    altered += [(Preprocessing, name, PREPROCESSING_SIZES, 1) for name in Preprocessing.SWITCHES]

    for cls in (Protocol, Preprocessing):
        assert {s for c, name, *_ in altered if c is cls for s in name.split("+")} == set(cls.SWITCHES)

    if not any(args.k in name for _, name, *_ in altered):
        parser.error("no alteration has %s in its name" % args.k)

    # Each search gets a new interpreter, so the output does not depend on -j or -k.
    failed, caught = False, {}
    with get_context("spawn").Pool(args.j, maxtasksperchild=1) as pool:
        if not args.k:
            print("== the models as they stand", flush=True)
            jobs = [(run_unaltered, *entry, args.x, args.t) for entry in unaltered]
            totals = [0, 0, 0]
            for *counts, ended, text in pool.imap(call, jobs):
                print(text, flush=True)
                totals = [a + b for a, b in zip(totals, counts)]
                failed = failed or counts[0] or not ended
            print("%d sizes, %d violations, %d states, %d random steps" % (len(jobs), *totals))
        for cls in (Protocol, Preprocessing):
            print("== alterations of", cls.__name__)
            chosen = [entry for entry in altered if entry[0] is cls and args.k in entry[1]]
            jobs = [(run_altered, cls, tuple(name.split("+")), sizes, factor * args.x, args.t)
                    for _, name, sizes, factor in chosen]
            for (_, name, *_), (found, text) in zip(chosen, pool.imap(call, jobs)):
                print(text, flush=True)
                caught[cls, name] = found
                failed = failed or found == (name in NOT_CAUGHT)
            print("%d of %d alterations give a violation" % (sum(caught[cls, e[1]] for e in chosen), len(jobs)))
    if not args.k:
        print("== in all, %d of %d alterations give a violation" % (sum(caught.values()), len(caught)))
        for condition, (cls, names) in CONDITIONS.items():
            missed = [name for name in names.split() if not caught[cls, name]]
            print("%s: %d of %d" % (condition, len(names.split()) - len(missed), len(names.split()))
                  + (", not " + " ".join(missed) if missed else ""))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
