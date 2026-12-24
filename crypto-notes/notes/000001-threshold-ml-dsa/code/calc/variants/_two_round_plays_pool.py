"""The rows for Tables A and B of proofs/pingo-two-rounds.md."""
from _two_round_plays_check import *

one = lambda play, *a: [lambda n: play(n, *a)]
two = lambda play, *a: one(play, *a) * 2
KEY, READY, SHIFT, BITS, SUM = "the key", "a pool turns ready on a false latent", "the test reads a shifted total", "all bits of an attempt", "an opened sum of the coordinator's choice"
pool_table = [("row", "a listed row, against a larger T, a smaller f (also at the true size) or T': " + KEY, one(wider_set, "row") + one(small_f, "four") + one(small_f, "true") + one(few_active)),
              ("row", "a listed row, against L = 1: a refused response", two(low_end)), ("longest list", "the longest list, against 0: nothing signs", one(no_list)),
              ("first byte", "one byte turns the roles, under two builds: no pool turns ready where the builds form other roles", two(two_builds, "roles")), ("lowest place", "the lowest place, under two builds: " + KEY, two(two_builds, "place")),
              ("row from the store", "the row comes from the store: " + KEY, one(wider_set, "request")), ("count of signers", "S has T members: " + KEY, one(wider_set, "set")),
              ("kept run", "the run of a set-up is a kept one: " + KEY, one(planted_run)), ("own bytes", "the own bytes: the difference of two directions", two(replayed)),
              ("own indices", "the own indices: an honest mask in a known part of its range", two(out_of_range)),
              ("kept indices", "the kept indices: " + SHIFT, two(second_candidate, "toss")),
              ("list in the name, indices in the toss", "the indices in the name and in lst: " + SHIFT, one(tied_candidates, 2) + one(tied_candidates, 5)), ("own pass", "the own pass: a refused response", two(false_bits)),
              ("step 3 once", "step 3 once: the difference of two directions", two(early_twice)), ("attempt in early", "the attempt in early: the same", two(two_tries)),
              ("set in shape", "the active set in shape: the difference of two spectra", two(two_sets)), ("pad on the masked key", "pads in step 3 (also at the true size): an honest share", one(bare_part, "four") + one(bare_part, "true")),
              ("lengths of early entries", "lengths of early entries: a pool turns ready on a long kappa", two(wide_kappa)), ("degree of the toss", "f + 1 coefficients in the toss: shell 10 or higher", two(high_shell, "degree")),
              ("own point of the toss", "the own point in the toss: the same", two(high_shell, "point")), ("void rotations", "void rotations: such an attempt is served", two(void_served)),
              ("step 5 once", "step 5 once: the difference of two latents", two(two_latents, "twice")), ("attempt in late", "the attempt in late: the same", two(two_latents, "attempts")),
              ("late entries in the first call", "late entries in the first call: " + READY, one(known_weights)), ("gate value in the first call", "the gate value in the first call: " + READY, two(gate_value)),
              ("a weight for each attempt", "a weight for each attempt: a latent outside its tolerance", two(borrowed)), ("a folding from each", "a folding from each prover: " + READY, two(no_folding)),
              ("lengths of late entries", "lengths of late entries (also at the true size): " + READY, two(long_root) + one(long_root, "true")), ("lengths of halves", "lengths of halves: " + SHIFT, two(long_half)),
              ("target in the pad", "the target in the pad of Verdict: " + READY, two(one_pad)), ("no term toward itself", "no term toward itself: " + READY, two(own_term)),
              ("verdict", "the test of Verdict (also at the true size): " + READY, two(plain_lie) + one(plain_lie, "true")), ("one integer for all rings", "one integer for all rings: " + SHIFT, two(residues)),
              ("step 6 once", "step 6 once: a latent chosen after the coin", two(late_latent)), ("new zero labels", "new zero labels: the lanes of an honest speaker", two(same_labels)),
              ("new reject seeds", "new reject seeds: a refused response", two(same_seeds)), ("pads on rows", "pads on rows: " + BITS, two(read_bits, "pads")), ("covers on rows", "covers on rows: " + BITS, two(read_bits, "covers")),
              ("target in the cover", "the target in a cover: " + BITS, two(read_bits, "target")), ("step 8 once", "step 8 once: the difference of two nonces", two(two_nonces, "twice")),
              ("attempt in nonce", "the attempt in nonce: the difference of two sums of nonces", two(two_nonces, "sums")),
              ("attempt in noncepad", "the attempt in noncepad: the difference of two nonces", two(one_noncepad)), ("pad on the nonce mask", "pads in step 8: an honest nonce", two(bare_nonce)),
              ("own cm", "the own cm: " + SUM, two(chosen_sum, "cm")), ("step 9 once", "step 9 once: " + SUM, two(chosen_sum, "twice")), ("own flags", "the own flags: a flagged attempt is listed", one(cleared_flag, 16)),
              ("cm in the content", "cm in ct: a request opens on two opened sums", two(split_content, "cms")), ("sum in the content", "the sum in ct: a request closes on two opened sums", two(split_content, "sum"))]
pool_idle = [("list in the name", "the list in the name", one(second_candidate, "split", 1) + one(second_candidate, "split", 2)),
             ("indices in the toss", "indices in lst", one(tied_candidates, 2)), ("entries in the toss", "entries in lst", one(after_toss)), ("own early entries", "own early entries", one(changed, "toss", "early", "tries")),
             ("own late messages", "own late messages", one(changed, "verdict", "late", "tries"))]
