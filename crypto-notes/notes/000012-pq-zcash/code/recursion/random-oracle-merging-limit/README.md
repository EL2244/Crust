# Small experiments on the merge barrier

These programs try the steps of the merge barrier, from Part II and Appendix A of [What a random oracle alone gives for incremental proofs](../../../notes/recursion/random-oracle-incremental-proofs.md), on small instances. `bash run.sh` writes every `.out` file, and needs Python with numpy.

- `learning_loop.py` follows the proof of Theorem F, with exact posteriors over an oracle of 15 points. It measures the gap in acceptance between the real oracle and a fresh one on false statements, with and without the learner. In its output, `learn` switches the learner, `eta` is the threshold 2δ², `worst gap` is the largest gap over all trials and `bound` is Pinsker's bound. `gain` and `out+Phi` are the two sides of Lemma 9's budget.
- `hostile_steps.py` follows the proof of Theorem C, which needs no posteriors. It measures the gap with and without the steps that run the attack on a false statement. `gap by cut` lists the mean gap at each of twelve places for the cut.
- `designs_and_sums.py` checks the constant $1/2.7$ in the proof of Theorem D, runs that theorem's frame with and without its sessions, and runs the mergeable sums of Proposition 1 at depth 2. In mode 0 the verifier asks a point of one slot, and in mode 1 a point that several slots share.

The rates are sampled, so one that sits at its bound can come out slightly above it.
