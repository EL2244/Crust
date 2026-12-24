# Lean development

This development proves the numbered results of the [paper](../paper.pdf) and the claims that its text marks Lean:

- the realization theorem: the parties' protocol realizes an ideal execution, in which one machine holds the secrets and opens the same values;
- the reductions from that machine to security games of the single-party scheme, in general and for 17 of the 22 rows of the paper's Table 1 of concrete schemes (the instances);
- the MPC protocols that open shared values (the MPC layers), other forms of the online phase (variants) and extensions, among them resharing;
- the decidable test of Section 8, which accepts combinations of variant, layer and thresholds that realize the ideal execution.

It studies abstract protocols over ideal resources or a dealer. It contains no implementation, models no processor or programming language, and is not linked to any code. Key generation and presigning protocols, quantum queries, byte encodings, the group law of the standard curves, output delivery under active faults and the hardness of any single-party game lie outside its scope. Besides Lean's kernel, axioms and core library, a reader has to trust that the definitions, including those taken from note 000014, say what the paper intends, and that the simulators and reductions are efficient, which is judged by inspection because the model has no running time. [SOUNDNESS.md](../SOUNDNESS.md) sets out the terms, the claims, their assumptions (ideal tags, a dealer and a random oracle among them, all written into the statements), the trusted base, what is not covered for each [instance](../SOUNDNESS.md#instances) and in [general](../SOUNDNESS.md#limitations), and the evidence that the statements have content.

The 383 security results, the 617 supporting results and 503 tests are proved from Lean's three standard axioms, none of them trusting compiled code for evaluation. [Claims.lean](Claims.lean) lists the security results in the order of the paper, each with a description, its statement and its axioms as Lean prints them. [Evidence.lean](Evidence.lean) does the same for completeness, witnesses, counterexamples, counts of calls, values of the games, published test vectors for ECDSA, Ed25519, BIP 340, ECVRF, LMS and RSA signatures, and agreement with the texts of standards. [claims.txt](claims.txt) names the results for the shared [tools](../../../tools/lean/), [basis.txt](basis.txt) classes each recursion on a number under them, and [claims.lock](claims.lock) holds a hash of each statement with its definitions. [survivors.txt](survivors.txt) lists the [changes of definitions and statements](../SOUNDNESS.md#changed-definitions) that nothing refuses, and the changes of definitions that only a proof refuses or at which Lean hits a limit, each with its reason. `../check.sh` builds, audits and replays them.

The proofs use Lean 4.34.1 without Mathlib. Curves, SHA-2 and the standards for ECDSA, Ed25519, RSA, LMS and XMSS come from [note 000014](../../000014-standards/). For BIP 340 and ECVRF, whose text that note lacks, the byte forms are written out beside the vectors.

The folders Base and Frm hold 832 files of roughly 97,000 lines. [Base](Base/) contains the [model of computation](#the-model-of-computation) in around 2,600 lines. [Note 000007](../../000007-verified-ml-dsa/lean/README.md) and the [machine-code proofs of note 000001](../../000001-threshold-ml-dsa/machine/README.md) import its finite distributions and programs ([Dist](Base/Dist.lean), [Prog](Base/Prog.lean)). Within [Frm](Frm/) (about 94,000 lines) the largest parts cover the MPC layers and dealers (17,400 lines), the instances (13,900), the variants (10,800), adaptive corruption (9,400) and locally sampled nonces (8,500).

## Definitions to read

The realization theorem depends on about 390 lines of definitions, in the first five rows. The main results of Section 3 depend on about 970 lines, nearly all in the files of this table.

| File | Content | Paper |
| --- | --- | --- |
| [Base/Dist](Base/Dist.lean), [Base/Prog](Base/Prog.lean) | finite distributions (`Dist`, `Close`), programs with oracles (`Prog`, `run`, `SysClose`, `Budget`), the lazy random oracle | Section 2.1 |
| [Base/Res](Base/Res.lean) | resources, protocols, simulators, `Realizes` | Section 2.1 |
| [Frm/Box](Frm/Box.lean) | sources of preprocessed values, requests, the resource for openings (`box`), the premise `Reads` that a map reads only the records named, modules and linear maps | Sections 2.2 to 2.4 |
| [Frm/Prog](Frm/Prog.lean) | programs, the parties' protocol (`run` in this file, distinct from `run` in Base/Prog), the ideal execution (`exec`), both with $H$ on a layer or a source (`scheme`, `ideal`), the scheme as an oracle (`Alg.res`) | Sections 2.5, 2.6 |
| [Frm/RunSim](Frm/RunSim.lean) | the simulator of the realization theorem | Section 3.1 |
| [Frm/RunFor](Frm/RunFor.lean), [Base/ResThm](Base/ResThm.lean) | error against one distinguisher (`RealizesAt`), systems that do not stop (`Live`) | Sections 2.1, 3.2 |
| [Frm/AdV](Frm/AdV.lean), [Frm/RunLiveDef](Frm/RunLiveDef.lean) | layers that deliver on an honest network (complete layers), and that network | Section 3.2 |
| [Frm/StdDef](Frm/StdDef.lean), [Frm/PreDef](Frm/PreDef.lean), [Frm/PreAvg](Frm/PreAvg.lean) (`Split`, `FinAvg`) | standard sources (a key and presignatures), simulation of the opened values from the scheme's output with its simulators, the game with presignatures | Section 3.3 |
| [Frm/Game](Frm/Game.lean), [Frm/CmaDef](Frm/CmaDef.lean), [Frm/PreGameDef](Frm/PreGameDef.lean) | forgery against the protocol, EUF-CMA, the adversaries in the reductions | Section 3.4 |
| [Frm/GameSecDef](Frm/GameSecDef.lean) | games that hide a bit | Section 3.5 |

## The model of computation

The resources, protocols and simulators of Base are modelled on the CryptHOL formalization of [Lochbihler et al.](https://doi.org/10.1109/CSF.2019.00018) and its programs on [VCVio](https://eprint.iacr.org/2024/1819); neither is imported. Since CryptHOL is an Isabelle/HOL library, a Lean development can follow its definitions but cannot use them. VCVio is a Lean library that depends on Mathlib. With finite lists of rational weights in place of Mathlib's probability theory, all definitions under the realization theorem fit in about 390 lines of core Lean. The statements also need a relation that treats an abort as harmless; `Close` bounds the probability of accepting the real system only from above, by that of the ideal system plus the error, which lets a run stop, and lose its weight, when a test fails.

The supporting results test `Res` and `Realizes` from both sides. A resource that stops at once realizes everything (`stopped_realizes`), and for runs that do not stop the bound is two-sided (`Ev.two_sided`). A bit behind a password from a set $K$ realizes a plain bit with error $q/\lvert K\rvert$ against $q$ guesses, and every simulator has error at least 1/2 against as many guesses as there are passwords (`Comp.Pw.budget_counts`). The relation for a bounded number of calls coincides with the one for distinguishers that output a bit, separates $n$ calls from $n+1$ and leaves honest calls uncounted (`Comp.leB_iff`, `Comp.leB_exact`, `Comp.leB_honest`).

[Note 000222](../../000222-security-games-against-vcvio/Games/N000010/README.md) relates programs, distributions, systems, their composition and the single-party games to VCVio's. No theorem or test shows that resources, protocols and simulators agree with the resources and converters of CryptHOL or with the UC framework. Whether the definitions capture these notions, and how efficient simulators are, is for the reader to judge.

## Files

The files group by prefix. Files named `Def`, `Defs` or by the prefix alone hold mostly definitions, and instances and simulators are also defined in other files of a group. Within a group, `Live`, `Serve`, `Fair` and `Runs` mark results that systems run, `Mut`, `Bad` and `Need` variants that fail, and `Cost` counts of calls. Namespaces mostly follow the prefixes. The others, with the prefixes of their files in parentheses, are `Live` and `Last` (in `Run`), `Ev` (also `Cma`), `Sec` and `Pin` (`Game`), `Oil` and `Ov` (`Uov`), `Pre` (also `Sel`), `Inv` (also `Abb`), `Vec` (test vectors), `Comp.Tests` (Base/Tests), `Mix` (`StdKey`), `Tag` (`LssTag`), `Sum` (also `Gat`, `Pads`) and `Mut` (variants that fail, in several groups). `Base/` uses `Skel` for distributions and programs, `Comp` for resources and `Arith` for arithmetic, and its other files hold couplings and counting.

| Prefix in `Frm/` | Content | Paper |
| --- | --- | --- |
| `Run` | realization, one distinguisher, completeness, counterexamples with a step dropped | Sections 2, 3 |
| `Std`, `Pre`, `Joins` | simulation from the output, key by key (`StdKey`), guards (`StdGuard`), presignatures | Section 3 |
| `Test` | runs of the resources, the protocol, the sources and the games on small systems, and objects that meet or fail conditions; the same for schemes (`TestSch`), layers (`TestLay`), sums (`TestSum`), dealers, late sets and configurations (`TestVar`), local nonces and extensions (`TestExt`) and adaptive corruption (`TestAd`); Base/Tests does the same for Base | Sections 2 to 8 |
| `Cma`, `Game` | unforgeability and its levels, secrecy (`GameSec`), statements that fix the games (`GamePins`) | Sections 2, 3 |
| `Ev`, `Sig`, `Inv`, `Uov`, `Sel` | the six classes of schemes: evaluation and noisy evaluation, Fiat–Shamir, inversion, linear systems, selection; primes (`InvPrime`), test vectors (files with `Vec` after the prefix), agreement with standards (`Rfc`, `SelDigits`), and curve multiples and SHA-2 in a form for the kernel, proved equal to those of note 000014 (`VecCurve`, `VecSha`) | Section 4 |
| `Con` | locally sampled nonces; the protocol with commitments in `ConNet` | Section 5 |
| `Lss`, `Quo`, `Mac` | openings on linear sharings, dealt tags (`LssTag`), delivery by quorums, MAC openings, verified sums (`MacSum`, `MacMix`), caps and budgets (`MacCap`, `MacFree`) | Section 6 |
| `Gat`, `Pads` | plain and conditional sums, products; pads | Section 6 |
| `Dl`, `Abb` | the ordinary dealer under each layer; slots from an arithmetic black box | Section 6 |
| `Late`, `AdW`, `Sum` | late signer sets, resets and quorums; sums in place of the echo; conditional release | Section 6 |
| `Pub`, `Key` | input-free openings; resharing (`KeyResh`), derived keys, shared preprocessing (`KeyPool`) | Section 7 |
| `Ad` | adaptive corruption: Shamir openings (`AdEng`, `AdPlain`), why a simulator for openings in a group computes discrete logarithms (`AdWall`), sums under pads (`AdPad`) | Section 7 |
| `Arr` | configurations: the test in `ArrDef`, the systems in `ArrMain` and `DlArr`, sessions in `ArrFair` and `ArrFull` | Section 8 |

The test vectors come from RFC 6979, RFC 8032, BIP 340, [Wycheproof](https://github.com/C2SP/wycheproof) (its [licence](LICENSE.wycheproof) is in this folder), RFC 9381 and its draft 10 as used in the tests of [curve25519-voi](https://github.com/oasisprotocol/curve25519-voi), and NIST's [ACVP server](https://github.com/usnistgov/ACVP-Server) (LMS-sigVer-1.0) as the tests of OpenSSL 4.0.3 give them. Each theorem names its cases.

## Names

Identifiers use shorter words than the paper.

| In Lean | In the paper |
| --- | --- |
| `box`, `gbox`, `vbox`, `mbox`, `qbox` | the resource for openings; with plain and conditional sums; for verified sums; for verified sums and openings; with delivery by quorums (`Late.qbox`) or for sums alone (`Sum.qbox`) |
| `engine`, `Eng` | MPC layer |
| `G`, `g`; `ph`, `Phase` | records; session |
| `Signed`, `Excused` | accepted; accepted at some time, under adaptive corruption |
| `Lss.deal`, `Mac.dealt` | dealings in the form of the resource $\mathrm{Sh}$ for shares, where the adversary chooses what corrupt parties see |
| `ordinary`, `dealt`, `plain` in names of theorems | on the ordinary dealer |
| `Born`, `Still`, `Fixed` | dealable source; reads draw no coins; values fixed at the start |
| `entry`, `ent`; `bare` | opening share; unchecked |
| `gate`, `gated`, `Cover`, `silent` | conditional sum, conditional release, masks for claims, claimed step |
| `Comp.Live`, `Answers`, `Ad.Runs`; `Arr.fair`, `serves` | does not stop; openings behind a network that delivers, which a layer serves |
| `LeB` | error for a bounded number of calls, such as deliveries |
| `falls`, `fit` | adaptive corruptions, the allowed corrupt sets |
| `Con.execC`, `Con.execD`, `Con.rounds` | the machine for local programs with a named and with a drawn known part, the protocol with commitments |
| `Arr`, `Form` | configuration, online variant |
| `m`, `deg`, `v` in `Arr`; `m` in `meets_of_count` | the number of holders $n_h$, the degree $g$, the quorum size $T'$; $n_h$ |
| `n` in MAC layers, `d` in `Ad.Pad` | the number $q$ of deliveries |
| suffixes `_key`, `_at`, `_pick` | key by key; against one distinguisher; in each valid configuration |
