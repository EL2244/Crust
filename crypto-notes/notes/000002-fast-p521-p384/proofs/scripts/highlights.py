#!/usr/bin/env python3
"""Writes HIGHLIGHTS.md: a short selection of the rows of theorems/*.md, to be read first."""
import glob, os, sys
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
PICK = """
# Statements on machine code
Entries.Witness.premises Entries.A64.Witness.premises64 Entries.Refused.refused_all Entries.RefusedStrict.not_strict Entries.RefusedStrict.not_ordered
# The curves
P521 P384 P521.twistOrder_eq P384.twistOrder_prime Curve.isTables_sound
# The interface on bytes
Curve.decodeSec1_eq_some_iff Curve.api_ecdsaVerify Curve.api_sign_verify Curve.api_ecdh Tie.Nist.verify_sec1
# Formulas
Formulas.dbl_tangent_4m3s.correct Formulas.plane_dbl_4m4s.correct Formulas.madd_tangent_7m4s.correct
Formulas.dadd_parabola_coz_10m3s.correct sum_zeros_eq_zero round_correct tree_correct
Formulas.table_16_steps_116.correct Formulas.win32_add_14r4.correct Formulas.win32_add_14r4.rounds Formulas.add_complete_rcb_12m.correct
# Lower bounds
LowerBound.seven_le_of_doubles_poly LowerBound.six_reductions_le LowerBound.isLeast_depth LowerBound.exists_depth_iff LowerBound.isLeast_eight_homogeneous
# Scalars and exceptional cases
oddOps_ok_iff oddOpsFused_ok_iff last_addition mixing_is_exceptional Sched.Schedule.accepts_sound Sched.p384_adx_base.spec
# Inversion
Inversion.halfDelta_zero Inversion.halfDelta_unit Inversion.halfDelta_521_zero_exact Inversion.periodThree_zero
Inversion.run_packed Inversion.ten_run Inversion.inverse_p521
# Field arithmetic
Limbs.mixed_radix_ring Limbs.nine_mul Limbs.ifma_mul Limbs.reduce384W_plain Limbs.dblMul521 Limbs.chains521_correct
# Public inputs
Vartime.sticky_run Vartime.halfCheck_iff Vartime.withFallback_isMul2 PublicInput.xonly_ecdh Vartime.batch_sound Curve.Schnorr.verifyBatch_oracle Curve.Schnorr.reduction_bytes Curve.Schnorr.game_rules
# The C and Rust implementations
Small.answer_iff Small.X86.secret_ifma521 Small.X86.public_ifma521 Small.X86.writers_ifma521 Small.A64.runs_neon521 Small.A64.written_neon521 Small.A64.digest_forgotten Small.A64.unmarked_machine Small.A64.offered_machine Small.X86.Cleared.contrast
Small.Text.Ifma521.any2_1_0 Small.Text.joined_any_ifma521 Small.Across.Ifma521.Whole.function2_3_64_0_own Small.Across.Ifma521.Whole.clears2_66 Small.Watch.cIfma521x0 Small.Watch.cIfma521x0_goes Small.Clang.Ifma521.closed
Small.Reading.x86_holds Small.Reading.a64_holds Small.Aeneas.crate384 Small.Aeneas.crate521 Small.Aeneas.crate_portable Small.Aeneas.Join.crate_x86 Small.Aeneas.Join.crate_a64 Small.Aeneas.Join.any_x86
# The routines
Small.Routine.fastp521_comb_0 Small.Routine.fastp521_windows_0 Small.Routine.fastp384_times_adx Small.Routine.fastp521avx2_times Small.Routine.a64_base384 Small.Routine.a64_p384sve Routines.Doubles.routines
Small.Text.Ifma521.Tuned.any2_65601_0 Small.Text.joined_ifma521_65601_0 Small.Text.ends_ifma521_65601_0 Small.Text.routed_cover
# Further calls and other methods
Small.Aeneas.further_calls384 Small.Extra.verdict_rare Small.Aeneas.Join.method_a64
# The Go implementation
GoSmall.Trace.P521Wide.wholeSign GoSmall.Trace.P521Wide.signer GoSmall.Trace.P521Wide.wholeVerifyEnds GoSmall.Trace.P521Wide.wholeEcdh GoSmall.Seam.P521Wide.onMemory GoSmall.Trace.Link.met GoSmall.Trace.candidate_rfc GoSmall.Asm.ifma_text
# From formulas to whole multiplications
Models.P384Adx.coreMul_correct Models.P521Avx2.mulAt_rel Arith.Glue.check_sound Link.Job.accepts_sound
"""
SAYS = """
Small.answer_iff: for points and signatures of the curve's size, `Answer`, the specification of six functions of fastp.h, holds of exactly one output, that of the executable specification on bytes, with keys out of range refused.
Small.X86.secret_ifma521: public key, ECDH (also with stored peer tables) and signing keep their promises on fastp_run_ifma521 as programs without routines, for every word CPU and every PACE below 16, in constant time, with slots, stack and scratch registers cleared.
Small.X86.public_ifma521: the programs of the main calls on public data keep their promises on fastp_run_ifma521 without routines, for every word CPU and every PACE below 16.
Small.X86.writers_ifma521: the programs that write combs 0, 1 and 3 (for public scalars, for secret scalars and for a stored ECDH peer) compute their tables on fastp_run_ifma521, for every word CPU and every PACE below 16 (comb 2, for a point used once, is among the programs on public data).
Small.A64.runs_neon521: the programs of the main calls on fastp_run_neon521, without routines, in all modes, with either DIT of the caller and any words CPU and PACE: results and refusals, memory, saved registers; on secrets constant time, clearing, overlap of out with the inputs and, where MODE has the bit DIT and out lies apart from the inputs, the order of DIT.
Small.A64.written_neon521: on fastp_run_neon521, the runs that write combs compute their entries, and the runs for digests of up to the size of n read the digest.
Small.A64.unmarked_machine: on all AArch64 backends and in all modes, a run of a main call on secrets without routines or the run that only clears, with out apart from the inputs, leaves nothing that depends on its inputs in memory outside its output and the words that it clears.
Small.A64.offered_machine: on all AArch64 backends, with out apart from the inputs, a run of a main call without routines accesses DIT or runs sb only if MODE has the bit for it.
Small.Text.Ifma521.any2_1_0: fastp_sign over ifma521, parsed from the C with a stand-in for each call of the assembly, ends with the status and output of the specification for all digests of 66 bytes or more and every `cpu` with FASTP_IFMA and without FASTP_NARROW and FASTP_TUNED (one of eight positions of the work area, the output apart from the inputs); further cases cover the other positions and lengths.
Small.Text.joined_any_ifma521: for every `cpu`, the runs of the main calls on fastp_run_ifma521, without routines and at the listed values of PACE (`pacesOf`), compute functions that the stand-in of `any*` may be taken to be.
Small.Across.Ifma521.Whole.function2_3_64_0_own: fastp_sign over ifma521 gives the same result without a stand-in, if each call of the assembly is a run of the model on memory that holds the caller's objects (`ForeignOn`; `cpu` 3, a digest of 64 bytes, one position).
Small.Across.Ifma521.Whole.clears2_66: under `ForeignOn`, with addresses that do not depend on secrets and the output apart from the inputs (`Blind`), the whole work area after fastp_sign depends on key, nonce and digest only through the status (`cpu` 3, a digest of 66 bytes, one position; stack and registers are not seen).
Small.Watch.cIfma521x0: two main calls on secrets in the C around ifma521 that agree in their public inputs and in what the output held, and end with the same status and public output, show the same branches, addresses and calls of the interpreter and leave the same objects, the seed of a stored peer apart, for any words CPU, PACE and MODE and digests of up to 72 bytes, public above 65 (LLVM IR, a curve set up without routines, one of eight positions, a stand-in for the interpreter and its clearing).
Small.Clang.Ifma521.closed: two main calls on secrets in the C over ifma521 that agree in their public inputs and end with the same status show the same and leave the same outside the output and the seed of a stored peer, whatever their keys, nonces and results (LLVM IR, one `cpu`, digests of 0, 64 and 128 bytes, any interpreter that meets `Taint.Machine`).
Small.Aeneas.Join.any_x86: the premises of `crate_x86` can be met, for all eight backends and fastp_run_open384, the entry for the routines in floating point, at once and one place of the text.
Small.Routine.fastp521_comb_0: for 1 ≤ k < n the routine for [k]G on P-521 with IFMA returns homogeneous coordinates of the multiple, keeps the System V convention, touches only its buffers, constants and 16,960 bytes of stack, and shows one trace for all k; with MXCSR 0x1fbf, 0 in the mask register K0 and the result apart from the input; nothing is cleared; some call meets these premises.
Small.Routine.fastp521_windows_0: the same for [k]P on P-521 with IFMA, from a finite point in canonical Jacobian coordinates to Jacobian coordinates, with 29,024 bytes of stack and one trace for all k and P.
Small.Routine.fastp384_times_adx: the same for [k]P on P-384 with mulx, with 13,456 bytes of stack and no condition on K0.
Small.Routine.fastp521avx2_times: the same for [k]P on P-521 with AVX2, with 21,952 bytes of stack and no condition on K0.
Small.Routine.a64_base384: for 1 ≤ k < n the routine for [k]G on P-384 on AArch64 returns Jacobian coordinates of the multiple, keeps the procedure call standard, touches only its buffers, constants and 8,944 bytes of stack, and shows one trace for all k; with the result apart from the input; nothing is cleared; some call meets these premises.
Small.Routine.a64_p384sve: the same for [k]P on P-384 with SVE2 at any vector length, from a finite point in canonical Jacobian coordinates, with the stack that the statement names.
Small.Text.Ifma521.Tuned.any2_65601_0: as `any2_1_0`, for every `cpu` with FASTP_IFMA, FASTP_PACED and FASTP_TUNED and without FASTP_AVX2, FASTP_SHORT and FASTP_NARROW, given that the routines for [k]G and [k]P return the multiples (`Wholes`).
Small.Text.joined_ifma521_65601_0: for this class of `cpu`, the two routines in the shared assembly meet `Wholes`, and the runs of the main calls on fastp_run_ifma521 compute functions that the stand-in may be taken to be, at the listed values of PACE (`Dump.highs`) and where the two bits of PACE that the routines read are zero; three further cases have the other values of these bits.
Small.Text.routed_cover: every `cpu` with FASTP_TUNED that selects a backend with routines lies in one of the listed classes.
GoSmall.Trace.P521Wide.signer: P-521, amd64 with IFMA, eight lanes: `Sign` with a source of randomness and the curve's hash function gives the signature in DER for digests of that function's length, or an error, over primitives that meet their contracts and with the tables of G given (`SignsAsSigner`).
GoSmall.Trace.P521Wide.wholeVerifyEnds: P-521, amd64 with IFMA, eight lanes: `NewPublicKey`, then `VerifyRaw`, runs to its end (stated without a bound on steps or branches), gives ECDSA's verdict for digests of 1 to 128 bytes and refuses an empty one, over primitives that meet their contracts; the test of the key and `standardVerify` are left to the standard library (`Checks`).
GoSmall.Trace.P521Wide.wholeEcdh: P-521, amd64 with IFMA, eight lanes: `ParsePrivateKey`, `NewPeer`, then `ECDHWith`, gives the shared secret for a peer that is a point other than zero, or an error for a key out of range, over primitives that meet their contracts (`Exchanges`).
GoSmall.Seam.P521Wide.onMemory: P-521, amd64 with IFMA, eight lanes: results proved over primitives that meet their contracts hold where each call of word code or of an assembly routine is a run of its text or machine code on any admitted layout in memory; Go's operators and built-in functions have their plain meaning, SHA-2, `standardVerify` and the pool are assumed, and nothing is said of timing.
GoSmall.Trace.Link.met: the premises on primitives can be met: given `Total`, there are primitives that do what `plan` asks of every call that passes `sound`.
Small.A64.digest_forgotten: on all AArch64 backends and in all modes, the run that reads the digest leaves it only in the slot T2, x0 and the scratch registers. Each run of a main call on secrets without routines, and the run that only clears, with out apart from the inputs, leaves zeros in T2 and these registers, in the slots, digits and scratch and in 16 KiB of the stack, and in other registers nothing that depends on its inputs but its status in x0. What compiled code does between the runs, and verification, are not covered.
Small.Aeneas.crate384: in the translation of the Rust by Charon and Aeneas, if the assembly of the chosen backend obeys the contract (`Served`), P384::new makes a curve, and the main calls on such a curve, prepare_key and prepare_peer among them, give the answers of the specification for all inputs.
Small.Aeneas.crate521: the same for P-521.
Small.Aeneas.Join.crate_x86: in the build for x86-64 both curves are made and their main calls answer, for every `cpu` and so with every set of routines, if the text is loaded and each call of the assembly is a run of the model (`Extern`).
Vartime.withFallback_isMul2: if a fast double multiplication is right whenever it leaves Z ≠ 0 and its fallback is always right, the two together give `a G + b P`, and a flag for infinity, for all scalars and every finite `P`.
Routines.Doubles.routines: the two routines in floating point for verification on P-384, on public data only: called with MXCSR 0x1fbf and the result apart from the inputs, they touch only their buffers, constants and 23,872 bytes of stack, meet zeros and normal doubles only, and for 1 ≤ k < n return Jacobian coordinates of [k]G, and of [k]P for a finite point in canonical affine coordinates. Their steps may depend on the arguments; they lose rbx, rbp and r13 and clear nothing.
Curve.api_ecdsaVerify: for a valid public key, `ecdsaVerify` accepts exactly if the signature has `2 L` bytes, both halves lie in [1, n − 1] and the verification relation holds; otherwise it says invalid.
Curve.api_sign_verify: end to end on bytes, what `ecdsaSign` writes with status ok is accepted by `ecdsaVerify` under the public key that `mulBase` writes for the same private key.
Tie.Nist.verify_sec1: for two strings of `L` bytes as the signature and a digest of any length, `ecdsaVerify` after `digestToE` says ok exactly if the key is read as a point by SEC 1, 2.3.4, and 4.1.4 says valid for a message with that digest.
Models.P384Adx.coreMul_correct: the model of [k]P on P-384 in the layout for mulx gives Jacobian coordinates of the multiple with Z ≠ 0, for every affine point of the curve and 1 ≤ k < n.
Models.P521Avx2.mulAt_rel: [k]P on P-521 in the layout for AVX2: if the checker accepts the list of steps in its four cases, and the stages run their programs, give the digits of k and select by them, then for 1 ≤ k < n and a finite point in Jacobian coordinates the results are Jacobian coordinates of the multiple. The proof of the routine runs this check on the steps read from its assembly.
Small.Text.ends_ifma521_65601_0: the two rows above composed, for the six functions of the main calls, all positions and all lengths of digests, at the same values of PACE and with the output apart: with the text loaded, the runs compute functions over which the C with its stand-in answers as the specification says; nothing is assumed of the routines.
Small.Aeneas.further_calls384: in the translation of the Rust, if the assembly of the chosen backend obeys its contracts for the main and the further programs (`Served`, `ServedMore`), a curve P-384 that was made can be extended, and the further calls end for all inputs and give the answers of their specifications (`Replies`): verify_multiples if the points given are the multiples of a key or one is not on the curve; check_claims accepts true claims, and what it accepts meets a weighted equation in each group.
Small.Extra.verdict_rare: if a claim in a batch is false, the verdict specified for fastp_check_claims in C (`Verdict`, which the call is tested and not proved to give) allows acceptance for at most one in 2^128 of all choices of the random bytes; this is not stated of the Rust's check_claims.
Small.Aeneas.Join.method_a64: in the translation of the Rust, under the premises of `crate_a64`, the main calls answer on curves made with each of the ten other methods, on all AArch64 backends.
"""      # fuller words than the docstrings, for readers who come here first
says = dict(l.split(': ', 1) for l in SAYS.strip().splitlines())
rows = {l.split('`')[1]: l.replace('](../', '](', 1) for f in ['THEOREMS.md', *glob.glob('theorems/*.md')] for l in open(f) if l.startswith('| [`')}
KEY = "\nMost statements are the theorems' own docstrings, in the words of the Lean sources. Under *axioms*, standard means Lean's three standard axioms, and compiler that compiled code was also trusted to evaluate a check.\n\n- *Machine code.* `SysV` and `Aapcs` are the statements on a call by the conventions of x86-64 and AArch64, `Strict` and `Ordered` [stricter ones](NistP/Machine/README.md#the-stricter-statements). A word function is a function on machine words.\n- *Formulas.* Names such as jacL are [coordinate systems](../formulas/FORMAT.md#coordinate-systems): aff affine, proj projective, affN and jacN affine and Jacobian with N = 2Y, jacL and jacUVF [tangent coordinates](../writeup/02-doubling.md#tangent-coordinates), planeEta the [slope plane](../writeup/02-doubling.md#the-slope-plane). A round in `round_correct` is a [level](../writeup/03-addition.md#levels-and-trees) of sums and doublings over one denominator.\n- *Scalars, inversion, fields.* A schedule is the layout of a scalar multiplication, its tables, lookups and additions. `L` in statements on bytes is the length of a scalar. The half-delta and period-three rules are two forms of the [divstep](../writeup/07-inversion.md). A packed group is an [inner batch](../writeup/07-inversion.md#packing-the-matrix) of divsteps. A magnitude is a bound on limbs.\n- *C and Rust.* Both write bytecode programs for an [interpreter](../code/small/MACHINE.md) in the assembly that they share (machine in the theorems); fastp_run_ifma521 is its entry for one backend (field in the theorems) and curve. CPU, MODE and PACE are public words in its memory: the processor's features, those that the AArch64 assembly reads, and the fences and widths of a call on x86-64. Slots hold its numbers. A promise is what a program is proved to compute, on numbers and points. `cpu` is the [CPU feature word](../code/small/C.md#choosing-the-backend) that the caller passes, with bits named FASTP_, and a position is the place of the work area, the caller's scratch memory, within a cache line. The main calls are key generation, ECDH, signing and verification, with or without stored tables. A stand-in is a function that takes the place of a call of the assembly. The programs in the rows on C and LLVM IR are parsed by compiled code, which is [trusted](NistP/Small/README.md#what-is-trusted) and does not show under *axioms*.\n- *Routines.* A [routine](NistP/Routines/README.md) computes a whole [k]G or [k]P in assembly; the interpreter calls it on the cores that `cpu` names, if `cpu` has the bit FASTP_TUNED.\n- *Go.* Primitives are the field, scalar and hash functions that the upper [layer](NistP/GoSmall/README.md#four-layers-and-their-join) of the code calls, and word code is Go code on machine words. `standardVerify` is the fallback to the standard library, and the pool supplies a call's scratch memory.\n- *Whole multiplications.* A [model](NistP/Cores/README.md#models) is a multiplication written as a computation in the field, and a stage a piece of it.\n"
out = ['# Theorems to read first\n\nA selection from [THEOREMS.md](THEOREMS.md), written by `scripts/highlights.py`, which words some rows more fully. '
       'The processor model and the theorems on its symbolic executor are in [note 000015](../../000015-processor-model/README.md#what-is-proved). The premises and cases behind the rows on our [C, Rust and Go implementations](../code/small/README.md) are in [NistP/Small/README.md](NistP/Small/README.md), [NistP/Routines/README.md](NistP/Routines/README.md), [NistP/Small/Aeneas/README.md](NistP/Small/Aeneas/README.md) and [NistP/GoSmall/README.md](NistP/GoSmall/README.md).\n', KEY]
for l in PICK.strip().splitlines():
    if l.startswith('#'):
        out.append(f'\n#{l}\n\n| theorem | statement | axioms |\n|---|---|---|\n')
    else:
        for n in l.split():
            if n not in rows: sys.exit(f'{n} is not in theorems/')
            link, words, axioms = rows[n].split(' | ')
            out.append(' | '.join([link, says.pop(n, words), axioms]))
if says: sys.exit('not picked: ' + ' '.join(says))
open('HIGHLIGHTS.md', 'w').write(''.join(out))
