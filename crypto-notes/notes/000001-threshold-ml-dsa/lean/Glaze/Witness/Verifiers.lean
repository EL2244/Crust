import Glaze.Proof.Totals

/-! # Fewer verifiers: a release, and what each rule stops

Four members in a ring, two verifiers for each proof, scores modulo 7. Each honest score is 1, and the relation allows a
cheater the scores 0 and 1. Proofs are ideal: a member accepts exactly the true pairs, and for an honest member only the
pair that it sent. One scene meets all premises of `TrueTotal`. In the others one rule or premise is dropped, and a false
total gets through. -/
noncomputable section
namespace Glaze.Witness
open Finset Common Glaze
open scoped ENNReal

instance seven_prime : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The field of scores. -/
abbrev F7 := ZMod 7

/-- Member `j` hashed `j + 1` as its share of the coin and 1 as each share of the masks. The sums are 3 and 4. -/
def entriesOf (coin mask : F7) : Entries 4 F7 := ⟨coin, fun _ => mask, fun j => j.val + 1, fun _ _ => 1⟩

/-- The toss. -/
def two : Fin 4 → F7 := fun _ => 2

/-- The scene in which member `i` holds a list with the score `claim i j` at place `j`, true links and the window `{v}`. -/
def sceneOf {Label : Type} (C : Finset (ZMod 4)) (label : View 4 F7 Unit Unit Unit → Label) (a : Entries 4 F7) (v : F7)
    (claim : ZMod 4 → ZMod 4 → F7) : Scene 4 F7 Unit Unit Unit Label where
  cheaters := C
  label := label
  toss _ := two
  link _ _ := a.link two
  entries _ _ := a
  window := {v}
  relation _ _ _ _ θ := θ = 0 ∨ θ = 1
  view i := ⟨(), (), (), fun j => a.pair two j (claim i j)⟩
  score _ := 1
  sent i := a.pair two i 1
  accepts i j := claim i j = 1 ∨ (j ∈ C ∧ claim i j = 0)

/-- A proof that is accepted in the name of an honest member has the pair that this member sent. -/
def OwnStatement {Label : Type} (s : Scene 4 F7 Unit Unit Unit Label) : Prop :=
  ∀ i, ∀ j ∉ s.cheaters, s.accepts i j → (s.view i).list j = s.sent j

section General
variable {Label : Type} (C : Finset (ZMod 4)) (label : View 4 F7 Unit Unit Unit → Label) (a : Entries 4 F7) (v : F7)
  (claim : ZMod 4 → ZMod 4 → F7)

lemma honest : (sceneOf C label a v claim).Honest := fun _ _ => rfl

lemma sound : (sceneOf C label a v claim).Sound := fun i _ j _ h =>
  ⟨claim i j, h.elim Or.inr fun h => Or.inl h.2, rfl⟩

lemma trueLink (h : (3 : ZMod 4) ∉ C) : (sceneOf C label a v claim).TrueLink := ⟨3, h, rfl⟩

lemma ownStatement : OwnStatement (sceneOf C label a v claim) := fun i j hj h => by
  have e : claim i j = 1 := h.elim id fun h => absurd h.1 hj
  show a.pair two j (claim i j) = a.pair two j 1
  rw [e]

lemma distinct : (sceneOf C id a v claim).Distinct := fun _ _ _ _ h => h

lemma complete : (sceneOf C label a v claim).Complete (fun _ => a) two := fun _ _ => ⟨rfl, rfl⟩

/-- The checks of a member, in decidable form. -/
lemma passes_iff (d : ℕ) (i : ZMod 4) : (sceneOf C label a v claim).Passes d i ↔
    a.pair two i (claim i i) = a.pair two i 1 ∧ ∑ j, (a.pair two j (claim i j)).2 = a.link two ∧
    ∑ j, (a.pair two j (claim i j)).1 = v ∧ ∀ j ∈ before d i, claim i j = 1 ∨ (j ∈ C ∧ claim i j = 0) := Iff.rfl

/-- A true total is the coin plus four scores, each 0 or 1, and 1 at each honest place. -/
lemma not_holds (i : ZMod 4) (h : ∀ θ : ZMod 4 → F7, (∀ j, θ j = 1 ∨ (j ∈ C ∧ θ j = 0)) →
    ∑ j, (a.pair two j (claim i j)).1 ≠ ∑ j, θ j + a.coin) : ¬ (sceneOf C label a v claim).TotalHolds i := by
  rintro ⟨-, θ, h1, h2, h3, -⟩
  refine h θ (fun j => ?_) h3
  by_cases hj : j ∈ C
  · exact (h2 j hj).elim (fun e => Or.inr ⟨hj, e⟩) Or.inl
  · exact Or.inl (h1 j hj)
end General

/-- The scores over four places, as a check on the two values of each. -/
lemma all_scores {C : Finset (ZMod 4)} {P : (ZMod 4 → F7) → Prop}
    (h : ∀ b : ZMod 4 → Bool, (∀ j, b j = true → j ∈ C) → P fun j => if b j then 0 else 1) (θ : ZMod 4 → F7)
    (hθ : ∀ j, θ j = 1 ∨ (j ∈ C ∧ θ j = 0)) : P θ := by
  have e : θ = fun j => if decide (θ j = 0) then 0 else 1 := by
    funext j
    rcases hθ j with e | ⟨-, e⟩ <;> simp [e]
  rw [e]
  refine h _ fun j hj => (hθ j).elim (fun e => ?_) And.left
  simp [e] at hj

/-- Two cheaters in a row, one of them with the score 0, and true lists. -/
def release := sceneOf {0, 1} id (entriesOf 3 4) 6 fun _ j => if j = 0 then 0 else 1

/-- **A release.** The premises of part (b) hold together with two cheaters, the toss fits no false sum, and the total
holds. -/
theorem release_meets : release.cheaters.card = 2 ∧ release.Premises 2 ∧ release.Complete (fun _ => entriesOf 3 4) two ∧
    ∀ i ∉ release.cheaters, ¬ Fits (release.entriesAt i).off (release.tossAt i) ∧ release.TotalHolds i := by
  have hp : release.Premises 2 :=
    ⟨by decide, ⟨release.view 2, fun i hi => ⟨(passes_iff _ _ _ _ _ _ _).2 (by revert i; decide), rfl⟩⟩, honest _ _ _ _ _, distinct _ _ _ _,
      sound _ _ _ _ _, trueLink _ _ _ _ _ (by decide)⟩
  have hf : ∀ i, ¬ Fits (release.entriesAt i).off (release.tossAt i) := fun i h => h.1 (by
    show (entriesOf 3 4).off.1 = 0
    decide)
  exact ⟨by decide, hp, complete _ _ _ _ _, fun i hi => ⟨hf i, Proof.trueTotal 4 2 _ _ _ _ _ _ (by norm_num) hp i hi (hf i)⟩⟩

/-- Two cheaters in a row, the first of which claims the score 4. -/
def inRow := sceneOf {0, 1} id (entriesOf 3 4) 3 fun _ j => if j = 0 then 4 else 1

/-- **Control: one verifier fewer.** With one verifier against two cheaters in a row a false total is released, and with
two verifiers it is not. -/
theorem one_verifier_fewer : inRow.cheaters.card = 2 ∧ inRow.Released 1 ∧ inRow.Honest ∧ inRow.Distinct ∧ inRow.Sound ∧
    inRow.TrueLink ∧ OwnStatement inRow ∧ ¬ inRow.Released 2 ∧
    ∀ i, ¬ Fits (inRow.entriesAt i).off (inRow.tossAt i) ∧ ¬ inRow.TotalHolds i := by
  refine ⟨by decide, ⟨inRow.view 2, fun i hi => ⟨(passes_iff _ _ _ _ _ _ _).2 (by revert i; decide), rfl⟩⟩, honest _ _ _ _ _, distinct _ _ _ _,
    sound _ _ _ _ _, trueLink _ _ _ _ _ (by decide), ownStatement _ _ _ _ _, ?_, fun i => ⟨fun h => h.1 ?_, ?_⟩⟩
  · rintro ⟨ℓ, h⟩
    exact absurd ((passes_iff _ _ _ _ _ _ _).1 (h 2 (by decide)).1) (by decide)
  · show (entriesOf 3 4).off.1 = 0
    decide
  · exact not_holds _ _ _ _ _ i (all_scores (by decide))

/-- No cheater. The label leaves out the list, and each member's list is false at the place after its own. -/
def noList := sceneOf ∅ (fun w => (w.pool, w.content, w.attempt)) (entriesOf 3 4) 3 fun i j => if j = i + 1 then 4 else 1

/-- **Control: the list out of the label.** The coordinator alone has each member answer on a false total. -/
theorem list_out_of_label : (∀ w, noList.label w = (w.pool, w.content, w.attempt)) ∧ noList.cheaters = ∅ ∧
    noList.Released 2 ∧ noList.Honest ∧ noList.Sound ∧ noList.TrueLink ∧ OwnStatement noList ∧
    ∀ i, ¬ Fits (noList.entriesAt i).off (noList.tossAt i) ∧
      noList.total i ≠ ∑ j, noList.score j + (noList.entriesAt i).coin := by
  refine ⟨fun _ => rfl, rfl, ⟨((), (), ()), fun i hi => ⟨(passes_iff _ _ _ _ _ _ _).2 (by clear hi; revert i; decide), rfl⟩⟩,
    honest _ _ _ _ _, sound _ _ _ _ _, trueLink _ _ _ _ _ (by decide), ownStatement _ _ _ _ _, fun i => ⟨fun h => h.1 ?_, ?_⟩⟩
  · show (entriesOf 3 4).off.1 = 0
    decide
  · show ∑ j, ((entriesOf 3 4).pair two j (if j = i + 1 then 4 else 1)).1 ≠ ∑ _j : ZMod 4, (1 : F7) + 3
    revert i
    decide

/-- Two cheaters follow member 0 in a row, and the one list is false at its place. -/
def noOwn := sceneOf {1, 2} id (entriesOf 3 4) 3 fun _ j => if j = 0 then 4 else 1

/-- **Control: no check of the own pair.** All other checks pass under one label, and the total is false. -/
theorem own_pair_unchecked : noOwn.cheaters.card = 2 ∧
    (∃ ℓ, ∀ i ∉ noOwn.cheaters, ∑ j, ((noOwn.view i).list j).2 = noOwn.linkAt i ∧ noOwn.total i ∈ noOwn.window ∧
      (∀ j ∈ before 2 i, noOwn.accepts i j) ∧ noOwn.label (noOwn.view i) = ℓ) ∧
    noOwn.Honest ∧ noOwn.Distinct ∧ noOwn.Sound ∧ noOwn.TrueLink ∧ OwnStatement noOwn ∧
    ∀ i, ¬ Fits (noOwn.entriesAt i).off (noOwn.tossAt i) ∧ ¬ noOwn.TotalHolds i := by
  refine ⟨by decide, ⟨noOwn.view 0, fun i hi => ⟨?_, ?_, ?_, rfl⟩⟩, honest _ _ _ _ _, distinct _ _ _ _, sound _ _ _ _ _,
    trueLink _ _ _ _ _ (by decide), ownStatement _ _ _ _ _, fun i => ⟨fun h => h.1 ?_, ?_⟩⟩
  · show ∑ j, ((entriesOf 3 4).pair two j (if j = 0 then 4 else 1)).2 = (entriesOf 3 4).link two
    decide
  · show ∑ j, ((entriesOf 3 4).pair two j (if j = 0 then 4 else 1)).1 = 3
    decide
  · show ∀ j ∈ before 2 i, (if j = 0 then 4 else 1 : F7) = 1 ∨
      (j ∈ ({1, 2} : Finset (ZMod 4)) ∧ (if j = 0 then 4 else 1 : F7) = 0)
    revert i
    decide
  · show (entriesOf 3 4).off.1 = 0
    decide
  · exact not_holds _ _ _ _ _ i (all_scores (by decide))

/-- The hashed shares of the coin sum to one more than the coin, and those of the masks fit the toss. -/
def fitted := sceneOf {0, 1} id (entriesOf 2 6) 0 fun _ _ => 1

/-- **Control: the exception is needed.** All premises hold, the toss fits a false sum, and the total is false. -/
theorem toss_fits : fitted.Premises 2 ∧ OwnStatement fitted ∧
    ∀ i, Fits (fitted.entriesAt i).off (fitted.tossAt i) ∧ ¬ fitted.TotalHolds i := by
  refine ⟨⟨by decide, ⟨fitted.view 2, fun i hi => ⟨(passes_iff _ _ _ _ _ _ _).2 (by revert i; decide), rfl⟩⟩, honest _ _ _ _ _, distinct _ _ _ _,
    sound _ _ _ _ _, trueLink _ _ _ _ _ (by decide)⟩, ownStatement _ _ _ _ _, fun i => ⟨?_, ?_⟩⟩
  · show (entriesOf 2 6).off.1 ≠ 0 ∧ ∀ t, (entriesOf 2 6).off.2 t + two t * (entriesOf 2 6).off.1 = 0
    decide
  · exact not_holds _ _ _ _ _ i (all_scores (by decide))

/-- **The chance is reached.** One pool with one false sum meets a toss that fits with chance exactly `7⁻⁴`. -/
theorem chance_reached :
    ((lawWith (tosses F7) (call [((1 : F7), fun _ => (5 : F7))]) False).map Prod.snd) True = 1 / (7 : ℝ≥0∞) ^ 4 := by
  have e : ∀ toss : Fin 4 → F7, (False ∨ ∃ d ∈ [((1 : F7), fun _ : Fin 4 => (5 : F7))], Fits d toss) ↔ toss = two := by
    intro toss
    simp only [false_or, List.mem_singleton, exists_eq_left, Fits, mul_one]
    constructor
    · intro h
      funext t
      have h5 : (5 : F7) + 2 = 0 := by decide
      show toss t = 2
      linear_combination h.2 t - h5
    · rintro rfl
      decide
  rw [← mean_ind_true, mean_map, lawWith_call, tosses, mean_map]
  simp only [e]
  rw [mean_ind_eq, unif_apply]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, one_div]
  norm_num

/-- At 17 signers and 8 cheaters, 8 verifiers leave nobody unchecked, and 7 fail against exactly 17 coalitions. -/
theorem ring_at_seventeen : (∀ C : Finset (ZMod 17), C.card ≤ 8 → ∀ j, ¬ Unchecked 8 C j) ∧
    ∃ bad : Finset (Finset (ZMod 17)), bad.card = 17 ∧ ∀ C, C ∈ bad ↔ C.card = 8 ∧ ∃ j, Unchecked 7 C j :=
  ⟨(Proof.ring 17 8 (by norm_num)).2, _, (Proof.ringExact 17 8 (by norm_num) (by norm_num)).2, fun C => by
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]⟩

end Glaze.Witness
