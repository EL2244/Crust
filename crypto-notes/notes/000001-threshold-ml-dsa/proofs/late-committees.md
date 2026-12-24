# Committees named during the game

Here we ask when a security proof for threshold signatures whose committees are fixed in advance transfers to the game of [the security definitions](../specs/definitions.md), where the adversary names committees at any time.

Most proofs of threshold signatures fix the committees and their thresholds before the adversary's first hash query. Deployed systems name committees later, when a validator set changes, a user registers a new group or a key moves to fresh holders. Moving from the first game to the second can degrade a bound by a large factor. For a single committee, no theorem valid for every scheme makes this move with a smaller loss than guessing the committee's name. Among $`W`$ names, a reduction that guesses $`n`$ of them loses a factor close to $`W/n`$, which can reach the entire security level.<sup>[proof](caps-at-birth.md#9-what-late-naming-costs-on-toys)</sup> Doing better requires a condition on the scheme or on its proof. A general theorem under conditions that the designs in this repository satisfy is an open problem.

We exhibit the loss on a toy scheme, describe four ways in which a bound for fixed committees fails, and pose four questions for auditing a proof hop by hop. In Lean the toy is checked against classical adversaries both at a fixed label, for any number of masked values, and at a label named late, with an upper and a lower bound.

## Two games

In the *fixed* game, the committees and their thresholds are chosen before the adversary's first query to the random oracle and before the set-up. In the *late* game, which is that of the definitions, the adversary names committees and thresholds whenever it likes, with identities of its own among the parties. Both games corrupt machines in the same way, as [the model of corruption](../specs/definitions.md#corruption) says. A bound for the fixed game holds for each choice of committees. The question is whether it still holds when the adversary chooses after looking at the oracle, classically or with queries in superposition (a quantum adversary).

## A toy that loses

Take any scheme whose parties hold vector shares over $`\mathrm{GF}(P)`$ for a prime $`P`$, and change it in one way. With each message, an honest party also sends each entry $`x_j`$ of its share masked as $`x_j + \langle \mathbf{a}, \mathbf{r}_j \rangle`$, where $`\mathbf{a} = O(\mathit{label}) \in \mathrm{GF}(P)^\kappa`$ is a random-oracle value at the committee's label and each $`\mathbf{r}_j`$ is fresh and uniform. If $`\mathbf{a} \ne 0`$ the mask is uniform and hides the share. If $`\mathbf{a} = 0`$ the share shows in the clear.

- *Fixed game.* The label is fixed before the first query, so $`\mathbf{a} = 0`$ with chance $`\varepsilon = P^{-\kappa}`$, and an adversary with oracle access tells the masked values from uniform ones with advantage at most $`\varepsilon`$.<sup>[Lean](../lean/Common/Threshold/Witness/Main.lean)</sup>
- *Late game, classical adversary.* The adversary queries $`O`$ at $`Q_h`$ labels and names a committee whose label gave $`\mathbf{a} = 0`$, or a new label if none did. For prime $`P`$ and one masked value, it reads the value with chance exactly $`1/P + (1 - 1/P)\,(1 - (1 - \varepsilon)^{Q_h + 1})`$, while a guess at a fixed label wins with chance at most $`1/P + \varepsilon`$. For odd $`P`$ the late label gains from $`Q_h = 1`$ on.<sup>[Lean](../lean/Common/Threshold/Witness/Main.lean)</sup> No classical adversary that makes $`Q_h`$ queries before it names the label does better than $`1/P + (Q_h + 1)\,\varepsilon`$.<sup>[Lean](../lean/Common/Threshold/Witness/Main.lean)</sup> So naming the label late multiplies $`\varepsilon`$ by at most $`Q_h + 1`$: a loss in the bound, and not a break.
- *Late game, quantum adversary.* Grover's search over labels, at two queries a step, names such a label with chance at least $`\tfrac{15}{16}(Q_h+1)^2 \varepsilon`$ in $`Q_h`$ queries. This holds for even $`Q_h \le \varepsilon^{-1/2}/4`$, if $`\varepsilon \le 2^{-8}`$ and there are $`1/\varepsilon`$ labels or more. With one committee and $`Q_h`$ queries, no adversary passes $`(\sqrt{2}\,Q_h + 1)^2 \varepsilon`$. So a general reduction from the late game to the fixed one, with one committee in each, loses a factor of order $`Q_h^2`$ or more.<sup>[proof](caps-at-birth.md#9-what-late-naming-costs-on-toys)</sup> [Don, Fehr and Majenz, 2020](https://eprint.iacr.org/2020/282) show a quadratic loss optimal, up to a small constant factor, for the Fiat-Shamir transform of Sigma-protocols.

## Pitfalls

A general reduction guesses every name in advance, multiplying the bound by the number of possible namings. For one committee among $`W`$ names, guessing $`n`$ of them incurs a factor $`W/n`$. By the second row of Table 1, no general step improves on this.<sup>[proof](caps-at-birth.md#9-what-late-naming-costs-on-toys)</sup> Table 1 collects the failures that any tighter rule has to avoid, each paired with the variant of the toy in which it appears. For each variant the fixed game with $`n`$ committees loses at most $`n P^{-\kappa}`$, provided that $`\mathbf{v}`$ is uniform, the scheme itself reads neither $`O`$ nor $`\mathbf{v}`$, and each $`\mathbf{r}_j`$ is erased in the step that sends it.<sup>[proof](caps-at-birth.md#9-what-late-naming-costs-on-toys)</sup>

| Pitfall | The variant | The late adversary |
|-|-|-|
| an event at an oracle point that the adversary helps to choose | $`\mathbf{a} = O(\mathit{label})`$ | queries many labels, and wins with chance about $`Q_h P^{-\kappa}`$ |
| an event on an oracle value and on data chosen after it | $`\mathbf{a} = O(0) - \mathit{label}`$ | queries $`O(0)`$, names that label, and wins for sure |
| the same on a value outside an oracle | $`\mathbf{a} = \mathbf{v} - \mathit{label}`$, with $`\mathbf{v}`$ published in an earlier run | reads $`\mathbf{v}`$, names it, and wins for sure |
| a value that leaks over several runs | the same with $`\mathbf{v}`$ secret, where a run shows the places at which $`\mathbf{v}`$ and its label agree | learns $`\mathbf{v}`$ in $`P - 1`$ runs, and wins in the next |

**Table 1.** Four ways in which a bound for fixed committees fails. Each row gives the key of ML-DSA-65 in the late game and never in the fixed one.<sup>[measured](../code/calc/security/adaptive-late-names.py)</sup>

The third failure can also arise within a proof. One hop samples $`\mathbf{v}`$ as $`\mathit{label} + \mathbf{u}`$ with $`\mathbf{u}`$ uniform, losing nothing, after which the next hop bounds the event $`\mathbf{u} = 0`$. The first of these hops is sound only if the label is known before $`\mathbf{v}`$ is drawn.

A proof transfers when each of its hops is checked in the late game itself. The four questions that follow catch most faults.

1. **Where does the hop plant or bound?** If the hop reads no further data that is named after the value at the point can be seen, three kinds of oracle point are safe or cheap: a constant of the scheme; a point that holds a value of high min-entropy which an honest party draws after the corrupt inputs to that point are bound; and a point from a listed set of $`V`$, at a factor $`V`$. A fresh point of min-entropy $`h`$ costs $`Q_h 2^{-h}`$, or an adaptive reprogramming term against quantum queries ([Grilo, Hövelmanns, Hülsing and Majenz, 2021](https://eprint.iacr.org/2020/1361), Theorem 1).
2. **Is the event still rare given the adversary's view** at the time it names the committee, the states of corrupt machines included?
3. **Does the hop draw an early value from data that is named later?** A set-up value, a lasting key or an earlier message cannot depend on a committee, label, threshold or position, unless the proof guesses it and pays the factor on all later terms.
4. **Over what is a union taken?** A rare event on lasting keys is summed over all machines and not over one committee, and a forgery is split over all keys that the game may protect.

## What a claim must still say

No check does away with the bound on each committee. A claim applies to a key only while every committee that its holders agreed to move it to remains within its bound. At [level 0 of unforgeability](../specs/definitions.md#forgery), a single honest approval of a resharing counts as agreement. At higher levels, the approving and the corrupt holders must jointly reach the threshold within one resharing. A party asked to join a committee has no test that tells it whether that committee is within its bound.

A claim in the game of the definitions is open on the late naming of committees unless the design's proof is stated for that game or checked hop by hop. [A hop-by-hop check](adaptive-late-committees.md) does so for the adaptive proofs of majority Moulin without the sealed layer and, for classical queries, of unaided Moulin, Graupel and Gyre, in a game that demands less than the definitions in three respects.
