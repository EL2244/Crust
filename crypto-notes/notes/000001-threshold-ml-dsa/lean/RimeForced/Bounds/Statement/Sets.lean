import Common.Dist
/-! # Forced draws: one signer set for each cheater

Proposition U1 of `proofs/rime-forced.md`, and the figures beside it. A state serves one signer set, which is fixed before
the event. An *event* (a decline or a name) makes the set fail and shows one cheater among its members.

* `OneSetEach`: against each deterministic rule some `f` cheaters make `f` sets fail, for each `f` up to `N - T`. That file takes `f = N - T`, which lies within
  the limit `T - 1` on corruption if `N < 2T`.
* `UniformDraws`: sets that are drawn uniformly among the parties with no event lose 0.7, 2.5 and 7.9 sets in the mean beside
  one, three and eight cheaters at 17 of 25.

**Model.** A rule reads the parties that have shown, which fix all its earlier sets. Sets are served one after another, and
the count ends at the first set with no event.

**Left out.** A bound on rules with coins, or on rules that read tosses or messages. `UniformDraws` is a figure for one such
rule and no floor: one uniform order, in which only the party that showed is replaced, loses fewer sets beside three and
eight. The bytes of a lost set. -/
noncomputable section
namespace RimeForced.Bounds
open Classical Finset

variable {N : ℕ}

/-- The list holds the parties that showed, newest first. Each is a cheater and a member of the set that the rule picked
after the earlier events. So each of these sets failed. -/
def Fails (rule : List (Fin N) → Finset (Fin N)) (C : Finset (Fin N)) : List (Fin N) → Prop
  | [] => True
  | x :: shown => x ∈ C ∧ x ∈ rule shown ∧ Fails rule C shown

/-- **Proposition U1.** -/
def OneSetEach : Prop := ∀ N T f : ℕ, 1 ≤ T → T + f ≤ N → ∀ rule : List (Fin N) → Finset (Fin N),
  (∀ shown, #(rule shown) = T) → ∃ C : Finset (Fin N), #C = f ∧ ∃ shown, shown.length = f ∧ Fails rule C shown

/-- The mean number of sets that fail among the next `k`, up to the first set with no cheater. Each set is uniform among the
sets of `T` parties that have not shown, and `shows` is the cheaters' choice of the member that shows. -/
def lost (T : ℕ) (C : Finset (Fin N)) (shows : List (Fin N) → Finset (Fin N) → Fin N) : ℕ → List (Fin N) → ℝ
  | 0, _ => 0
  | k + 1, shown =>
    let sets := (univ \ shown.toFinset).powersetCard T
    (∑ S ∈ sets, if Disjoint S C then 0 else 1 + lost T C shows k (shows shown S :: shown)) / #sets

/-- **Uniform draws** at 17 of 25, for any choice of the member that shows and any number `k` of sets from 8 on. -/
def UniformDraws : Prop := ∀ (C : Finset (Fin 25)) (shows : List (Fin 25) → Finset (Fin 25) → Fin 25),
  (∀ shown S, ¬ Disjoint S C → shows shown S ∈ S ∩ C) → ∀ k, 8 ≤ k →
    (#C = 1 → lost 17 C shows k [] = 0.68) ∧ (#C = 3 → lost 17 C shows k [] ∈ Set.Icc 2.54 2.55) ∧
    (#C = 8 → lost 17 C shows k [] ∈ Set.Icc 7.92 7.93)

end RimeForced.Bounds
