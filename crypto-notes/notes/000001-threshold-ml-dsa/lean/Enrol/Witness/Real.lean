import Enrol.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Runs at 17 of 25, modulo the prime of ML-DSA

Both committees have 25 parties at the points 1 to 25 and threshold 17, over the field with
8,380,417 elements. Parties are numbered from 0, the base is 0 to 15, and the adversary exposes 16
old parties and 16 candidates, the most that the claims allow. The views hide the secret, and they
are at the limit. Each of these additions gives the secret: one open pair between honest places
(also when it opens after the deals), one honest share that is read from outside, and one honest
dealer whose pads serve two committees or two source sharings. The first shows why Theorem 2 of
`proofs/enrolled-pads.md` counts each failed decapsulation between honest places.
-/

namespace Enrol.Witness.Real

open Enrol Polynomial Finset

instance fact_prime_q : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- The field with 8,380,417 elements. -/
abbrev Zq : Type := ZMod 8380417

/-- The point `k + 1`. -/
def pt (k : Fin 25) : Zq := ((k.val + 1 : ℕ) : Zq)

theorem pt_injective : Function.Injective pt := by decide +kernel

theorem pt_ne (k : Fin 25) : pt k ≠ 0 := by revert k; decide +kernel

/-- The old committee: 25 parties at threshold 17. -/
def old : Old Zq (Fin 25) := ⟨pt, pt_injective, pt_ne, 17, by norm_num⟩

/-- The parties with a number below `n`. -/
def below (n : ℕ) : Finset (Fin 25) := univ.filter fun k => k.val < n

/-- All 25 candidates at threshold 17. In the form `true`, the members 16 and 17 swap their points. -/
def com (b : Bool) : Committee Zq (Fin 25) where
  members := univ
  y := fun k => pt (if b then Equiv.swap 16 17 k else k)
  y_inj := by
    cases b
    · exact pt_injective.injOn
    · exact (pt_injective.comp (Equiv.swap 16 17).injective).injOn
  y_ne := fun _ _ => pt_ne _
  T' := 17
  B := below 16
  B_sub := subset_univ _
  B_card := by decide

/-- 16 old parties and 16 candidates are exposed. -/
def full : Reads (Fin 25) (Fin 25) := ⟨below 16, below 16, fun _ => ∅⟩

/-- The same, with one open pair between honest places. -/
def plusOne : Reads (Fin 25) (Fin 25) := ⟨below 16, below 16, fun j => if j = 24 then {24} else ∅⟩

/-- Any 17 deals, with any pads and open sets, let the members 0 to 16 rebuild the secret. -/
theorem rebuilds (s : Zq) (a : Fin (old.T - 1) → Zq) (S : Finset (Fin 25)) (hS : 17 ≤ S.card)
    (O : Fin 25 → Finset (Fin 25)) (p : Fin 25 → Fin 25 → Zq) :
    ∑ k ∈ below 17, weight (below 17) (com false).y k 0 * claimed (com false) pt S (old.first s a) O p k
      = s := by
  rw [Main.rebuilds _ _ _ (com false) pt pt_injective 17 (old.first s a) S O p
    (degree_lt_of_natDegree_le (n := 16) (natDegree_first old s a)) hS (below 17) (subset_univ _)
    (by decide), first_eval_zero]

/-- All 25 old parties deal, and the view has one law for all secrets. -/
theorem hides : SameLaw (fun s (ω : Coins old (Fin 25)) => view old (com false) univ full s ω.1 ω.2) :=
  Main.lostHides _ _ _ old (com false) univ full (by decide +kernel)

/-- One more open pair between honest places fixes the secret. -/
theorem oneOpenFixes :
    Fixes (fun s (ω : Coins old (Fin 25)) => view old (com false) univ plusOne s ω.1 ω.2) :=
  (Main.lostExact _ _ _ old (com false) univ plusOne).2 (by decide +kernel)

/-- The run of `hides`, beside one honest old share that is read from outside, fixes the secret. -/
theorem outsideReadFixes : Fixes (fun s (ω : Coins old (Fin 25)) =>
    (view old (com false) univ full s ω.1 ω.2, (old.first s ω.1).eval (old.x 24))) := by
  intro s s' ω ω' h
  have h1 : view old (com false) univ full s ω.1 ω.2 = view old (com false) univ full s' ω'.1 ω'.2 :=
    congrArg Prod.fst h
  have h2 : (old.first s ω.1).eval (old.x 24) = (old.first s' ω'.1).eval (old.x 24) :=
    congrArg Prod.snd h
  have hD := first_sub_eq old (cOld := below 16) (by decide)
    fun j hj => view_share old (com false) univ full h1 hj
  have e := congrArg (eval (old.x 24)) hD
  rw [eval_sub, h2, sub_self, eval_mul, eval_C] at e
  rcases mul_eq_zero.1 e.symm with e' | e'
  · exact (sub_eq_zero.1 e').symm
  · exact absurd e' (vanisher_at_other old (by decide))

/-- The two committees: the same 25 members, two of which swap their points. -/
def coms (i : Fin 2) : Committee Zq (Fin 25) := com (i = 1)

theorem vanishers_differ :
    (corruptVanisher (coms 0) (below 16)).eval ((coms 0).y 16)
      ≠ (corruptVanisher (coms 1) (below 16)).eval ((coms 1).y 16) := by
  simp only [corruptVanisher, eval_vanisher]
  decide +kernel

/-- On pad polynomials, one run with all 25 dealers has one law for all secrets. -/
theorem polyOneRunHides :
    SameLaw (fun s (ω : (Fin (old.T - 1) → Zq) × (Fin 25 → Fin old.T → Zq)) =>
      view old (com false) univ full s ω.1 (onPoly old ω.2)) :=
  Main.polyOneRunHides _ _ _ old (com false) univ (below 16) (below 16) (by decide) (by decide)

/-- On pad polynomials, one honest deal to each of the two committees fixes the secret. -/
theorem polyFixes : Fixes (fun s (ω : (Fin (old.T - 1) → Zq) × (Fin 25 → Fin old.T → Zq)) =>
    twoViews old coms ![23, 24] (below 16) (below 16) s ω.1 (onPoly old ω.2)) :=
  Main.polyPadsFix _ _ _ old coms ![23, 24] (below 16) (below 16) 16 (by decide) (by decide)
    (by decide +kernel) (fun _ => mem_univ _) (by decide) vanishers_differ

/-- On independent pads, one honest dealer that deals to both committees fixes the secret. -/
theorem oneDealerFixes : Fixes (fun s (ω : Coins old (Fin 25)) =>
    twoViews old coms (fun _ => 24) (below 16) (below 16) s ω.1 ω.2) :=
  Main.oneDealerFixes _ _ _ old coms 24 (below 16) (below 16) 16 (by decide) (by decide)
    (by decide +kernel) (fun _ => mem_univ _) (by decide) vanishers_differ

/-- On independent pads, the deal of old party 24 from the first sharing hides the secret beside 16
exposed old parties, and fixes it beside its deal from any known sharing `g` on the same pads. -/
theorem twoSourcesFix (g : Zq[X]) :
    SameLaw (fun s (ω : Coins old (Fin 25)) =>
      view old (com false) {24} ⟨below 16, ∅, fun _ => ∅⟩ s ω.1 ω.2) ∧
    Fixes (fun s (ω : Coins old (Fin 25)) =>
      (view old (com false) {24} ⟨below 16, ∅, fun _ => ∅⟩ s ω.1 ω.2,
       runView old (com false) {24} ⟨below 16, ∅, fun _ => ∅⟩ g ω.2)) :=
  ⟨Main.lostHides _ _ _ old (com false) {24} _ (by decide +kernel),
   Main.twoSourcesFix _ _ _ old (com false) 24 (below 16) g 24 (by decide) (by decide) (mem_univ _)
     (by decide)⟩

/-- A fork: the 16 exposed old parties deal to both committees, five honest ones (16 to 20) to
committee 0, and four (21 to 24) to committee 1. -/
def forkDealers (i : Fin 2) : Finset (Fin 25) := if i = 0 then below 21 else univ \ below 21 ∪ below 16

theorem fork_oneCommittee : OneCommittee coms forkDealers full := by
  intro i i' j k hj hj' _ _ hk
  have h : ∀ i i' j, j ∈ forkDealers i → j ∈ forkDealers i' → j ∉ below 16 → i = i' := by
    decide +kernel
  obtain rfl := h i i' j hj hj' fun h' => hk (Or.inl h')
  exact ⟨rfl, fun _ _ => rfl, rfl⟩

/-- The fork shows nine honest deals, and its views have one law for all secrets. -/
theorem forkHides : SameLaw (fun s (ω : Coins old (Fin 25)) (i : Fin 2) =>
    view old (coms i) (forkDealers i) full s ω.1 ω.2) :=
  Main.forkHides _ _ _ _ old coms forkDealers full fork_oneCommittee (by decide +kernel)

/-- One committee under two bases: the members 0 to 15, and the members 9 to 24. -/
def bases (i : Fin 2) : Committee Zq (Fin 25) :=
  { com false with
    B := if i = 0 then below 16 else univ \ below 9
    B_sub := subset_univ _
    B_card := by revert i; decide }

/-- On ideal pads, all 25 old parties deal twice to one committee, once under each base, and the views
have one law for all secrets. -/
theorem otherBaseHides : SameLaw (fun s (ω : Coins old (Fin 25)) (i : Fin 2) =>
    view old (bases i) univ full s ω.1 ω.2) :=
  Main.forkHides _ _ _ _ old bases (fun _ => univ) full
    (fun _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl, rfl⟩) (by decide +kernel)

/-- A chain: the members 0 to 15 are exposed in both runs, as candidates and then as old parties. -/
def secondReads : Reads {k // k ∈ (com false).members} (Fin 25) :=
  ⟨univ.filter fun k => k.val ∈ below 16, below 16, fun _ => ∅⟩

/-- Two runs in a chain, with 16 exposed places in each of the three committees and all parties
dealing, have one law for all secrets, for each output of 17 or more deals. -/
theorem chainHides (S : Finset (Fin 25)) (hS : 17 ≤ S.card) :
    SameLaw (fun s (ω : Coins old (Fin 25) × (Fin 25 → {k // k ∈ (com false).members} → Zq)) =>
      (view old (com false) univ full s ω.1.1 ω.1.2,
       runView (com false).asOld (com true) univ secondReads
         (newPoly (com false) old.x S (old.first s ω.1.1) ω.1.2) ω.2)) :=
  Main.chainHides _ _ _ _ old (com false) univ S full (com true) univ secondReads (subset_univ _) hS
    (by decide +kernel)

/-- The stage of an adversary with one run, after its choices: `b` picks the committee and the last
old party that it reads, `c` is the value of all pads of the candidates 0 to 14, and `extra` holds
the candidates that it reads after the deals. -/
def stage (b : Bool) (c : Zq) (extra : Finset (Fin 25)) : Stage Zq (Fin 25) (Fin 25) Unit where
  com := fun _ => com b
  dealers := fun _ => univ
  reads := ⟨insert (if b then 15 else 16) (below 15), below 15 ∪ extra, fun _ => ∅⟩
  chosen := fun k _ => if k ∈ below 15 then some c else none

/-- An adversary in three stages. It first reads 15 old parties and 15 candidates. From the share of
old party 0 it then picks the committee, a further old party and the pads of its candidates, and all
old parties deal. From a posted offset it then picks a further candidate to read. -/
def plan : List (Unit → View Zq (Fin 25) (Fin 25)) → Stage Zq (Fin 25) (Fin 25) Unit
  | [] => ⟨fun _ => com false, fun _ => ∅, ⟨below 15, below 15, fun _ => ∅⟩, fun _ _ => none⟩
  | [v] => stage ((v ()).1 0 = 0) ((v ()).1 0) ∅
  | [v', v] => stage ((v ()).1 0 = 0) ((v ()).1 0) {if (v' ()).2.2 24 24 = 0 then 23 else 24}
  | _ :: _ :: _ :: _ => stage false 0 ∅

/-- All that this adversary sees has one law for all secrets. -/
theorem adaptiveHides : SameLaw (fun s (ω : Coins old (Fin 25)) => history old plan s ω 3) := by
  refine Main.adaptiveHides _ _ _ _ old plan 2 (fun s ω m hm => ?_) fun s ω => ⟨?_, ?_⟩
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · refine ⟨fun _ => empty_subset _, fun _ h => absurd h not_nonempty_empty, subset_insert _ _, ?_⟩
      rintro k j (h | h | h)
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr (Or.inl (mem_union_left _ h))
      · exact absurd h (notMem_empty k)
    · refine ⟨fun _ => subset_rfl, fun _ _ => rfl, subset_rfl, ?_⟩
      rintro k j (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (union_subset_union_right (empty_subset _) h))
      · exact absurd h (notMem_empty k)
  · exact fun _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl, rfl⟩
  · have h : ∀ (b : Bool) (e : Fin 25),
        (lostAll (fun _ : Unit => com b) (fun _ => univ) (stage b 0 {e}).reads).card < 17 := by
      decide +kernel
    exact h _ _

/-- An adversary that names a second committee for a run in which old party 24 has dealt. -/
def secondNaming : List (Unit → View Zq (Fin 25) (Fin 25)) → Stage Zq (Fin 25) (Fin 25) Unit
  | [] => ⟨fun _ => coms 0, fun _ => {24}, full, fun _ _ => none⟩
  | _ :: _ => ⟨fun _ => coms 1, fun _ => {24}, full, fun _ _ => none⟩

/-- The control for `Stage.Grows`: each stage of `secondNaming` loses only 16 old parties, and what it sees
in two stages fixes the secret. -/
theorem secondNamingFixes :
    (∀ h, (lostAll (secondNaming h).com (secondNaming h).dealers (secondNaming h).reads).card < old.T) ∧
    Fixes (fun s (ω : Coins old (Fin 25)) => history old secondNaming s ω 2) := by
  refine ⟨fun h => by cases h <;> simp only [secondNaming] <;> decide +kernel,
    fun s s' ω ω' h => oneDealerFixes s s' ω ω' ?_⟩
  have hp : ∀ (c : Committee Zq (Fin 25)) (pad : Fin 25 → Fin 25 → Zq),
      Stage.pads (ι := Unit) ⟨fun _ => c, fun _ => {24}, full, fun _ _ => none⟩ pad = pad := by
    intro c pad
    funext k j
    simp [Stage.pads]
  obtain ⟨h1, h0⟩ := List.cons.inj h
  have e0 := congrFun (List.cons.inj h0).1 ()
  have e1 := congrFun h1 ()
  simp only [history, secondNaming, Stage.views, hp] at e0 e1
  funext i
  fin_cases i
  · exact e0
  · exact e1

/-- An adversary that opens one pair between honest places after all 25 old parties have dealt. -/
def late : List (Unit → View Zq (Fin 25) (Fin 25)) → Stage Zq (Fin 25) (Fin 25) Unit
  | [] => ⟨fun _ => com false, fun _ => univ, full, fun _ _ => none⟩
  | _ :: _ => ⟨fun _ => com false, fun _ => univ, plusOne, fun _ _ => none⟩

/-- The control for the count of lost parties in `AdaptiveHides`: `late` meets the other premises, its
first stage loses 16 old parties and its last stage 17, and what it sees in two stages fixes the
secret. -/
theorem lateFixes :
    (∀ s ω, ∀ m < 1, (stageAt old late s ω m).Grows (stageAt old late s ω (m + 1))) ∧
    (∀ s ω, let first := stageAt old late s ω 0
      (lostAll first.com first.dealers first.reads).card = 16) ∧
    (∀ s ω, let last := stageAt old late s ω 1
      OneCommittee last.com last.dealers last.reads ∧
        (lostAll last.com last.dealers last.reads).card = 17) ∧
    Fixes (fun s (ω : Coins old (Fin 25)) => history old late s ω 2) := by
  have h16 : (lostAll (fun _ : Unit => com false) (fun _ => univ) full).card = 16 := by decide +kernel
  have h17 : (lostAll (fun _ : Unit => com false) (fun _ => univ) plusOne).card = 17 := by decide +kernel
  refine ⟨fun s ω m hm => ?_, fun _ _ => h16,
    fun _ _ => ⟨fun _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ => rfl, rfl⟩, h17⟩,
    fun s s' ω ω' h => oneOpenFixes s s' ω ω' ?_⟩
  · obtain rfl : m = 0 := by omega
    refine ⟨fun _ => subset_rfl, fun _ _ => rfl, subset_rfl, ?_⟩
    rintro k j (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (notMem_empty k)
  · have hp : ∀ pad : Fin 25 → Fin 25 → Zq,
        Stage.pads (ι := Unit) ⟨fun _ => com false, fun _ => univ, plusOne, fun _ _ => none⟩ pad = pad := by
      intro pad
      funext k j
      simp [Stage.pads]
    have e1 := congrFun (List.cons.inj h).1 ()
    simpa only [history, late, Stage.views, hp] using e1

end Enrol.Witness.Real
