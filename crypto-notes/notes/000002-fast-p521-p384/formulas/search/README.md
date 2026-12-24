# Searches for schedules in rounds

The three programs in this directory support the [formula catalogue](../README.md) of [this note](../../README.md) on P-384 and P-521, a collection of point formulas for short Weierstrass curves with their proofs in Lean. They use a constraint solver to decide whether a window of doublings and additions can be scheduled as a loop of a given number P of [rounds](../../writeup/01-problem.md#cost-of-a-formula) of four multiplications, where a round is a set of independent multiplications done in parallel. The solver does not invent formulas. Each program writes out a list of alternative expressions for every quantity (a product as a multiplication or through squarings, for example), and the solver picks one for each quantity it needs ([the two lists](../catalogue/lanes/NOTES.md#the-solver-runs)). The results are written up in [NOTES.md](../catalogue/lanes/NOTES.md), and [cells.py](cells.py) checks that the tables there match the solver's answers stored in [out/answers.txt](out/answers.txt). An INFEASIBLE answer describes the program's list only and cannot be used as a lower bound. All counts of rounds that NOTES.md reports as reached by a schedule are backed by a formula, or a sequence of formulas, in the [catalogue](../catalogue/lanes/README.md), tested and proved without any use of the solver.

Each of the three (`chords.py`, `chords_many.py`, `parabola.py`) is a model for the CP-SAT solver in OR-Tools (version 9.15, see [REQUIREMENTS.md](../../REQUIREMENTS.md)). Nothing else in the formula catalogue depends on that package.

The examples below use R for the accumulator and T, T1, T2 and T3 for the points added to it. The arguments of `chords.py` are the exponent k of 2^k R, the rounds, the curve (`any` a; the suffix `z` gives T a separate denominator) and the number of chords (additions along the line through two points) that end the window. `chords_many.py` takes one letter per added point, `a` for affine. `parabola.py` may merge the last doubling with the addition (`t5` for five doublings altogether); `mixed` makes T affine and `full` gives it a denominator of its own, `true` sets a = -3, and `wd` allows more ways to bring in that denominator. The head of each program lists its arguments.

    python3 chords.py 4 12 any two        # 16 R + T in 12 rounds: a schedule
    python3 chords.py 4 11 any two        # INFEASIBLE
    python3 chords.py 8 22 anyz one       # entry with its own denominator: INFEASIBLE
    python3 chords_many.py 4 aaa 17       # 16 R + T1 + T2 + T3 in 17 rounds: INFEASIBLE
    python3 parabola.py t5 14 mixed true 900 feas w=2    # 32 R + T in 14 rounds, a = -3: a schedule
    python3 parabola.py t4 12 full true 400 wd feas w=2  # INFEASIBLE

[runs.txt](runs.txt) lists the runs that produced the result tables. `run.sh` writes the solver's answers to [out/answers.txt](out/answers.txt), together with the time each one took in seconds (OR-Tools 9.15, two threads; eleven minutes at most), and skips any run already recorded in that file.

The [doubling](doubling/README.md) directory holds searches for other states (the sets of values that a doubling takes as input and returns) in which a doubling needs fewer multiplications.
