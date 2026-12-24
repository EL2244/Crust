#!/usr/bin/env python3
"""A toy of the set-up in proofs/glaze-lasting-setup-modules.md: parties on messages, a lying coordinator, and plays on tests of Table 1 and on the rules and limits of section 5.
Run: python3 lasting_modules_toy.py   (from code/calc/variants; needs numpy; under three minutes)

Degree 16, Q = 2^61 - 1, a key and fresh secrets of rank 2, twelve projections, matrices of length 32 and 16 with eight opened places, digits of four bits. No instance here is hard.
Real: samples, cuts, projections, matrices, products, base transfers, drawn sharings or a deal, trees, rows and the tie, on messages. The store has rows, and no session runs on it.
Smaller or left out: each ordered pair runs base transfers, which serve the trees with no run between. Links carry tags and no pads, and no play reads a link of two honest parties.
G1 reads six lists in floating point. Pieces of a toss are committed by a plain hash.
A play works if the adversary computes a hidden value, a sum on it or its sign, or confirms a guess of it, or if a false claim, a long noise or an offset passes. It reads messages and the state of cheaters.
Only the play on toss 2 reduces a lattice, to find a short vector with a given sum.
"""
import sys

from _inputs_kit import Net, controls
from _lasting_modules_later import *

TABLE = [("task", "a form with no projection shows the key", [no_rows]), ("no store, no store at the write", "a second store stands", [twice]),
         ("one run, no store at the write", "two runs side by side both store", [side_by_side]), ("own nonce", "replayed nonces show the key after one stopped run", [same_sid]),
         ("order", "products before the proof show the key; a store before the tie; two answers show the piece", [early_products, skip, two_answers]),
         ("order", "further projections under one mask, or further openings of one matrix, show the piece", [projects_again, opens_again]), ("matrix", "a matrix from the message shows a piece", [weak_matrix]),
         ("fresh a", "one a toward two growers shows where their choices differ", [one_a]), ("masks y", "a bare projection shows D within 16", [bare_z]),
         ("constants", "sharings of zero show the key", [no_constants]), ("powers", "one power more shows a sum on the key, and the run stores", [more_powers]),
         ("members of the run", "the count of the key, with one place absent, shows a sum on the key, and the run stores", [one_absent]),
         ("one piece", "two pieces leave an error that is a multiple of the key", [two_pieces]), ("constant D", "a polynomial for D mixes the choices", [mixed_d]),
         ("name in points", "points that repeat show the key after one stopped run, or a difference of two pieces in a deal", [same_points, dealt_points]),
         ("name in covers", "covers that repeat show the key after one stopped run, or a difference of two pieces in a deal", [same_covers, dealt_covers]),
         ("cover", "bare points show the key, or a piece in a deal", [bare_points, bare_deal]), ("direction", "one stream under both messages of a pair shows the key", [one_stream]),
         ("owner in leaves", "a copy of an honest matrix passes", [copied]), ("spare points", "opened places show the piece", [bare_lines]), ("salts", "a bare leaf confirms a guess of the piece", [bare_leaf]),
         ("mask m0", "the first polynomial shows the piece", [bare_q0]), ("mask m1", "the second polynomial shows the piece", [bare_q1]),
         ("Y1", "a bare rho1 shows a sum on the piece", [bare_rho1]), ("Y", "a bare rho' shows a sum on the piece", [bare_rho]), ("two masks", "one mask under both shows a sum", [one_mask]),
         ("secrets", "a list of secrets without the own one", [short_toss]), ("commitments", "a secret chosen last, by a search over tosses", [ground_places]),
         ("toss 1 late", "a noise in the kernel of the projection shows D", [kernel_noise]), ("toss 2 late", "a projection fitted to the weights shows D", [fitted_z]),
         ("toss 3 late, digest in toss", "an error moved between claims", [early_weights]), ("toss 4 late", "an answer fitted to the places", [early_places]),
         ("toss A late", "a mask fitted to an offset", [early_a]), ("toss B late", "a second answer fitted to the places", [early_b]),
         ("echo, pass echo, digest in toss", "two lists of claims show D", [two_lists]),
         ("G2 sums", "a long sum shows the key, and a long secret the piece", [long_z, long_secret]), ("G2 holder", "a long noise of a holder shows D", [holder_long]), ("G2 grower", "a long noise of a grower is stored", [grower_long]),
         ("G3 sums", "a shifted sum shows the key", [short_z]), ("G3 holder", "a false projection of a holder shows D", [holder_calm]), ("G3 grower", "a false projection of a grower is stored", [grower_calm]),
         ("checkers", "one corrupt checker", [one_checker]), ("all answers", "a cheater with no answer", [no_answer]), ("answer sum", "a false claim under a true answer", [bare_lie]),
         ("counts", "longer polynomials", [longer_answer, longer_r]), ("paths", "leaves fitted to the answer", [forged_leaves]), ("lines", "a line that is no word of the code", [no_word]),
         ("claims at places", "a moved answer, on each matrix", [moved_answer, moved_rho]), ("pass echo", "a grower goes on beside a refusal and shows D", [others_go_on]),
         ("dealers", "named dealers are all corrupt", [named_dealers]), ("w", "the opened sum shows the square", [no_w]), ("g", "a noise inside its bound shows the piece", [no_g]),
         ("product pad", "with no pad the term shows, up to the cut", [bare_term]), ("move pad", "bare moves show a sum on two pieces", [bare_move]),
         ("two pads", "one pad under move and term shows the term", [one_pad]), ("K", "a bare product shows D", [no_k]), ("fresh K", "one K for all transfers shows D", [one_k]),
         ("grower's mask", "a noise inside its bound shows D within 1", [no_grower_mask]),
         ("dither", "in twenty starts the verdict on the trees gives the sign of what the holder's rounding drops", [edge]), ("depth of trees", "trees of depth 0", [flat_trees]), ("place of a row", "one residue under two rows", [same_place]),
         ("row test", "a row that is no word of the code", [fraction_row]), ("row mask", "the opened row shows a sum on the share", [bare_row]), ("pad in M", "a bare sum of R shows a sum on share and piece", [bare_m]),
         ("columns", "a false polynomial", [false_r]), ("own place", "the own polynomial or residue replaced", [other_place, other_rho]), ("tie sum", "an offset in the rows, or in the sum of the moves", [offset, moved_sum]),
         ("degree", "points of a higher degree, in the rows or in a drawn sharing", [higher_degree, bent_points]), ("link of matrices", "another piece in the second matrix", [other_second]),
         ("second root at step 1", "a second matrix after toss 1 fits another piece", [late_second]), ("last echo", "parties store beside a refusal", [others_store]),
         ("close", "products after a refusal at the places show the key", [after_refusal]), ("labels of toss A", "one stream for two weights lets an offset pass", [one_label])]
IDLE = [("tag", "tags (G3 refuses a changed sample)", [alter]), ("ranges", "ranges (G3 refuses)", [wide_sums]), ("G1", "G1 (the move is not aimed at it: G3 refuses a shifted sum)", [short_z]),
        ("own test", "the own test on z (the same move)", [short_z]),
        ("echo", "the echoes of tosses (answers of honest parties fail on two digests)", [two_lists]),
        ("toss 3 late", "the turn of toss 3 (the digest holds the claims)", [early_weights]), ("digest in toss", "the digest in a toss", [early_weights]),
        ("depth of paths", "the depth of paths", [flat_paths]), ("tree check", "the check of trees (the row test refuses)", [bad_tree])]

if __name__ == "__main__":
    fails = []
    check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    controls(check, TABLE, IDLE, [honest(n, t) for n, t in ((5, 3), (5, 3), (4, 4), (4, 3), (5, 2))])
    check("a limit of the late form: the coordinator alone spoils the square, and all store", veto(Net(0)))
    check("a limit of the late form: one dealer spoils the square, and all store", dealer_veto(Net(0)))
    check("a limit: one cheater stops a run, and the refusal names nobody", stopped(Net(0)))
    sys.exit(1 if fails else 0)
