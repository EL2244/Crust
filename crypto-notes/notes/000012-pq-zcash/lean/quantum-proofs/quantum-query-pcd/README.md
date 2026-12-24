# Quantum queries to a low-degree oracle in Lean

This folder proves results 10 to 16 of [Proof-carrying data against quantum queries to a low-degree oracle](../../../notes/quantum-proofs/quantum-query-pcd.md). The statements are in the files at the top of the folder, and each names the definitions under it. The proofs are in the subfolders. The formats, (H1), (H2) and (H4) come from [the Lean for classical queries](../../recursion/low-degree-oracle-pcd).

## Lemma 10

A label φ is a linear map on the space V of polynomials. `Reads J e` says that e lies in ⟨J⟩: it is zero on every polynomial that vanishes on J. The structure `Locates V V' ι n₀ B ψ` states the lemma for sets B and offsets ψ. They are empty and zero at the label 0, B depends only on the values of φ on polynomials that vanish on the cube, and (L0), (L1) and (L2) hold as on the page. The set R'(J) is `locR V'` of the classical files, and the products q·eq_w with q in V' lie in V.

| Name | Statement |
| --- | --- |
| `locator_individual` | Individual degree d ≥ 4: B and ψ exist with ι = 1, the same for every n₀ |
| `locator_total` | Total degree D ≥ m + 2δ + δ': they exist with ι = 2 for n₀ < 2^(δ−1) |
| `locator_prototype` | The prototype's field GF(2¹²⁸), m = 1,312 variables, a = 8 outputs, D = 2,048 and δ' = 23 allow n₀ = 2^(δ−1) − 1 for every δ from 1 to 356, and fewer than 2²⁴ − 1 probes locate at most as many cube points |
| `untied_after` | After queries at J alone, with at most n₀ points of J off the cube, all but k(J) cube points are untied with offsets 0 |
| `plain_coordinates_fail` | The coordinates φ(eq_w), with no tied points, break (L1) after one query at a point off the cube where no eq_w vanishes, if ι < 2^m and n₀ ≥ 1 |

## Lemma 12

A cell holds a value or ⊥. The set Υ of values has density at most η', and the measured function is constant outside Υ.

| Name | Statement |
| --- | --- |
| `cell_swap` | The operator `swap` exchanges ⊥ with the uniform state, and fixes what is orthogonal to both |
| `one_cell` | Parts (i) to (iii), with the constants 2η', 2.1√η' for η' ≤ 1/1000, and 2η' |
| `fresh_cell` | Part (iv) for real states |

In `fresh_cell` the oracle is a tuple f of polynomials over a finite field, and a real state is a superposition of the characters of labels. The cell ξ avoids R'(J), and for each value of f on J the bad values on ξ have density at most ε. Take any superposition of labels that leave ξ untied with offsets 0. At most a fraction ε of its weight lies on oracles whose values on ξ are bad. `Pic.fresh` is part (iv) for all states.

## The model

A `Pic` is an oracle with a locator, and `picInd` and `picTot` are the two models. A basis state consists of c, the cells, which may hold ⊥, and a finite memory. A step is an isometry controlled on f at the points that the memory names, so points and their number are in superposition. Its weight is ι for each point off the cube, and 1 for each cell outside App. `Run` adds the simulator, which swaps cells with spare registers in the plain picture. `CallRun` also marks some steps as calls and records their points.

## Corollary 11

| Name | Statement |
| --- | --- |
| `emulator_individual`, `emulator_total` | For every H, and every run that asks at most n₀ points off the cube, the emulator `Prog.emu` has the law of the run under a uniform extension of H. It reads H at one point for each cube point, and at 2ι for each other point |
| `budget`, `budget_degree`, `query_step` | After q reads each amplitude is a combination of functions of H on at most q points. The usual query is a step on one point |

## Theorems 13 and 14

`Sys` adds (H3), App and the rule that a type occurs at most once under a point. The run ends with a call, and a claim is `Accepted` on its answers. The statement of a node is read from the transcript that `tau` finds in the database, and its witness is Ext of that transcript. `risk` is the probability that an accepted claim does not unfold (`Dag`), or that the database has more than n entries.

| Name | Statement |
| --- | --- |
| `extraction_individual`, `extraction_total`, `bound_form` | Theorem 13, with η₁ = (n + ū)η |
| `calls_individual`, `calls_total` | Theorem 14, with the same η₁, where T counts the points called |
| `extraction_law`, `soundness` | Extraction keeps the law of the output and of H on App. With no simulations, an accepted claim has a tree of witnesses that the circuit accepts and whose gates in App hold under the true oracle, except with probability at most the bound of Theorem 13 and under its conditions on sizes |
| `risk_form`, `dag_form`, `dag_count`, `dag_finite`, `tau_form`, `reads_outside_app`, `simulated_form`, `accepted_form`, `accepted_of` | What the extractor reads, and what failure means |
| `call_form`, `program_form`, `any_request`, `starts_empty`, `weight_form`, `call_runs`, `runs_call`, `copying_call`, `curve_query` | What steps, calls and requests do, and what they count |
| `links`, `curve_run`, `curve_extraction`, `curve_calls` | The one-curve protocol meets the hypotheses at m = 1,312, a = 8, D = 2,048 and a field of size 2¹²⁸. Its bound is 2⁻²⁰ at weight 2⁴⁰, or at 2⁴⁰ queries on the cube beside 2⁶⁰ called points, with 2³⁰ simulations |
| `proto_room` | The spaces of the second locator at these sizes, with room for 2⁸⁶ − 2 called points |
| `extraction_total_run`, `calls_total_run` | Runs of the curve over GF(2¹²⁸) that meet all the hypotheses of Theorems 13 and 14, with bounds of at most 2⁻²⁰. Each has a query in superposition over all points, a simulated proof, and a fixed claim that one oracle accepts |
| `curve_accepts`, `curve_holds` | For every f, the answers at no more than 560,594 points make it accept a claim with a child. It has no gate in App, and every statement that it accepts has a tree of witnesses, so `soundness` says nothing of it |
| `guess_sound`, `guess_bits` | At the same oracle, a scheme in which no statement has a witness accepts with probability at most 2⁻²⁰ at weight 2⁴⁰ |
| `bound_P1`, `calls_P1` | At profile P1 the bounds are below 1/2 for 2⁶² queries on the cube, in Theorem 14 beside 2⁷⁷ called points, which cover 2⁴⁶ proofs of each format at 198 times the mean of their tries |
| `child_and_gate` | A toy with a gate in App, and an accepted claim with a child |
| `total_run`, `individual_run` | Runs of that toy over GF(2¹²⁸), at total degree 2,048 and at individual degree 5, that meet all the hypotheses of both theorems. The claim is accepted for certain, and the bounds are at most 2⁻²⁰⁰ |
| `aimed_probes`, `constant_challenge`, `constant_digest`, `constant_nonce`, `constant_nonce_wins` | Probes fixed by their own round, a constant challenge, a constant digest and a constant nonce each make extraction fail with probability 1 |

## Lemma 15 and Theorem 16

An attacker (`Att`) makes steps and classical requests. A request is `Tested` if the step before it shows the trace to be good, or if it is good for every f. `Zk` holds the layout, the provers and (H4), with the stage at which a prover asks each point. It asks for the view to be simulated only where the trace is good. A `Test` names the points on which that depends. An attacker that it `Guards` tests each request in one step, and a request that fails is declined: `Zk.declining` answers it by the prover of a fixed request, run against a fixed function under which that request is good.

| Name | Statement |
| --- | --- |
| `reprogram_fresh`, `reprogram_calls`, `reprogram_step`, `small_start`, `small_step` | Lemma 15, with n counting the run of calls in part (b) |
| `zero_knowledge_declined` | Theorem 16 for n ≤ n₀, without the term in nη*, given one trace that is good under one function. A request with m positions and q other points counts 2ιq + m in n, and √(ιq) + √m in T_q, and its test counts as a step |
| `zero_knowledge`, `chain_untested` | The same bound if every request is `Tested`, from every state of the memory. If every good trace has a gate at a point whose slot holds the digest of a value of f, no attacker with a request and a weight below n₀ and the number of digests meets that hypothesis |
| `declined_form` | A request that passes is answered as without the test. The answer to a declined one does not depend on its trace |
| `real_world`, `real_proof`, `sim_blind`, `verdicts`, `tested_form`, `counts_form` | The honest world is the run under a uniform f, and the simulator does not read the trace. What is tested, and what is counted |
| `hiding_level`, `hiding_capped` | With ζ = 0, η = 2⁻²⁵⁶, the prototype's λ ≤ 149 and 2³⁰ proofs, the bound is 2⁻⁵⁸ for n ≤ 2⁶¹ and T_q ≤ 2⁴⁸, and about 1/2 for n ≤ 2¹¹² and T_q ≤ 2¹¹⁰. The first range has room for requests that may be declined, at the counts of a final proof with 198 times the mean of its tries |
| `curve_hides`, `hiding_level_chains` | The masked curve meets the hypotheses at the same oracle. It commits by chains, which need λ near 560,000 to hold its messages in full. With λ ≤ 2²⁰ the bound is 2⁻⁴⁷ for n ≤ 2⁵⁶ and T_q ≤ 2⁴⁸ |
| `curve_hidden` | Over GF(2¹²⁸), with chains of 219,778 and 340,481 points, all hypotheses hold against every attacker that calls one point and then makes one request, and the bound is 2⁻⁴⁷ |
| `curve_declined` | The same curve, where a trace is good if its rows are true and chain. No attacker with a request is `Tested`. One that calls the two points and then makes a request through the test meets the hypotheses of `zero_knowledge_declined`, with the bound 2⁻⁴⁷. The view of this curve is simulated for bad traces too |
| `leak_told`, `tested_run` | A prover that shows its secret is told from the simulator. A request can pass a test that depends on f |

## Limits

The kind and the weight of each step are fixed in advance, where the page lets them depend on the history. Hence a simulation counts a fixed number of cells, tries included; the page's counts follow only from fixing the numbers of tries and averaging, a step argued on paper, as is the pooling of honest provers' tries between two queries. The extractor has no limit on the cells that it reads, which is why η₁ is (n + ū)η and not (n + 2)η. The bound of n on the nodes of the DAG covers only those that are not simulated. A simulated node is bound to its statement only if the last call covers the hashes of that statement. Each step bounds its points on and off the cube apart in Corollary 11, so a query in superposition over both kinds costs 1 + 2ι.

In Theorem 16 the test is one step. A declined request is answered and counted like any other, with the simulator programming cells for it; the page's simulator does nothing there. Points of App count in the weights, and T_q counts the round cells and Hid. The bounds on Z and on salts are assumed for every f. A single η covers digests, nonces and salts, and each position has a type of its own. Because the number of positions is fixed, a grinding prover is charged a cap on every proof and every try up to the cap is programmed. The figures that this moves are in Section 6 of the page.

The limits of the classical instances carry over: the curve that extracts is not succinct, and the one that hides is not sound. The instances that extract have one level of children. Running time is not modeled.
