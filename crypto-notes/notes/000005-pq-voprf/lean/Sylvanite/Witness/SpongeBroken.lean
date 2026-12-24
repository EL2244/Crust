import Sylvanite.Spec.Sponge.Claims
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Oracle.Basic
/-! Indifferentiability of the sponge can fail: without capacity, two calls tell it from a random oracle. -/
open ENNReal
set_option maxRecDepth 8000
namespace Sylvanite.Witness.SpongeBroken
open Final Sponge Privacy
variable {M R C : Type} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R] [DecidableEq C] [DecidableEq M]

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
/-- In the real world the hash of one block is the rate part of one call, and the inverse call inverts. -/
theorem real_consistent (S : Sponge M R C) {m b} (h : S.pad m = [b]) :
    S.rpm.run (.query (.inr m) fun (y : R) => .query (.inl (.fwd (S.xor S.iv.1 b, S.iv.2))) fun (z : R × C) => .query (.inl (.inv z)) fun (x : R × C) =>
      .pure (decide (z.1 = y ∧ x = (S.xor S.iv.1 b, S.iv.2)))) = PMF.pure true := by
  simp [Model.run, rpm, model, Sponge.hash, absorb, h, PermQ.ans, PMF.pure_map]

omit [Nonempty R] [Nonempty C] [DecidableEq M] in
/-- The same under one permutation, as the games of the code are played. -/
theorem under_consistent (S : Sponge M R C) (π) {m b} (h : S.pad m = [b]) :
    (S.under π).run (.query (.inr m) fun (y : R) => .query (.inl (.fwd (S.xor S.iv.1 b, S.iv.2))) fun (z : R × C) =>
      .query (.inl (.inv z)) fun (x : R × C) => .pure (decide (z.1 = y ∧ x = (S.xor S.iv.1 b, S.iv.2)))) = PMF.pure true := by
  simp only [Model.run, under, PMF.pure_bind]
  iterate 3 (erw [Comp.run_query]; simp only [PMF.pure_bind])
  erw [Comp.run_pure, PMF.pure_map]
  exact congrArg _ (@decide_eq_true _ (_) ⟨by simp only [Sponge.hash, absorb, h]; rfl, π.symm_apply_apply _⟩)

/-- Hashes `m`, inverts the answer and looks for the block. -/
def invert (S : Sponge M R Unit) (m : M) (b : R) : Prog M R Unit Bool :=
  .query (.inr m) fun y => .query (.inl (.inv (y, ()))) fun x => .pure (decide (x = (S.xor S.iv.1 b, ())))

theorem no_capacity (S : Sponge M R Unit) (hR : 2 ≤ Fintype.card R) {m b} (h : S.pad m = [b]) {l} (hl : 1 ≤ l)
    {ε : ℕ → ℝ≥0∞} (hε : ε 2 < 1 / 2) : ¬ S.Indiff l ε := fun I => by
  have c := (I _ (invert S m b) 2
    (Comp.Cost.query' (n := 1) (fun _ => Comp.Cost.query' (n := 0) (fun _ => .pure ..) le_rfl) (by simp [calls, h]))
    (Comp.Cost.query' (n := 0) (fun _ => Comp.Cost.query' (n := 0) (fun _ => .pure ..) le_rfl) (by simp [long, h]; omega))
    (· = true)).1
  have r : S.rpm.run (invert S m b) = PMF.pure true := by
    have : ∀ π : Equiv.Perm (R × Unit), π.symm ((π (S.xor S.iv.1 b, ())).1, ()) = (S.xor S.iv.1 b, ()) := fun π => π.symm_apply_apply _
    simp [Model.run, rpm, model, invert, Sponge.hash, absorb, h, PermQ.ans, PMF.pure_map, this]
  have i : (S.ideal l).run (invert S m b) =
      (PMF.uniformOfFintype (R × Unit)).map fun x => decide (x = (S.xor S.iv.1 b, ())) := by
    simp [Model.run, ideal, Model.extend, rom, invert, sim, start, ro, Log.get, PMF.pure_map, PMF.map_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    exact PMF.bind_const (unif (fun _ => R) m) (PMF.map (fun x => decide (x = (S.xor S.iv.1 b, ()))) (PMF.uniformOfFintype (R × Unit)))
  rw [r, i, Pr_map, pr_true_eq] at c
  have u := Hidden.pr_unif_unique (α := R × Unit) (E := fun x => decide (x = (S.xor S.iv.1 b, ())) = true) (by simp +contextual)
  have k : ((Fintype.card (R × Unit) : ℝ≥0∞))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact ENNReal.inv_le_inv.2 (by simpa using (Nat.cast_le (α := ℝ≥0∞)).2 hR)
  refine absurd (c.trans (add_le_add (u.trans k) le_rfl)) (not_le.2 ?_)
  exact (ENNReal.add_lt_add_left (a := 1 / 2) (by simp) hε).trans_eq (by simp [ENNReal.inv_two_add_inv_two])

/-- SHAKE256's padding and rate without the capacity are not indifferentiable at the bound `slack` of the claim perm. -/
theorem shake_without_capacity {l} (hl : 1 ≤ l) :
    ¬ Sponge.Indiff (C := Unit) { Shake.sponge with iv := (Shake.sponge.iv.1, ()) } l slack := by
  obtain ⟨b, h⟩ := List.length_eq_one_iff.1 (show (Shake.pad []).length = 1 by decide +kernel)
  refine no_capacity _ (Fintype.one_lt_card_iff_nontrivial.2 ⟨fun _ => 0#64, fun _ => 1#64, fun e => absurd (congrFun e 0) (by decide)⟩) (m := []) h hl ?_
  rw [slack, ← toReal_lt_toReal (by finiteness) (by finiteness)]
  set_option exponentiation.threshold 600 in simp; norm_num

end Sylvanite.Witness.SpongeBroken
