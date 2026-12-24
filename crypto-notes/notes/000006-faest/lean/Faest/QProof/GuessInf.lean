import Faest.QProof.HopChalEv
/-! Weighted influence: a query raises it by at most its weight. -/
namespace Faest
open Prog
namespace GS
variable {m d : Nat} {LT : List Query} {γ : Query → Rat} {φ : PState m d}

noncomputable def Inf (LT : List Query) (y : Query) (φ : PState m d) : Rat :=
  E0 LT fun H => qnorm (qsub (φ H) (PiS [y] φ H))
noncomputable def WI (LT : List Query) (γ : Query → Rat) (φ : PState m d) : Rat :=
  lsum LT fun y => γ y * Inf LT y φ

theorem Inf_nn (y) : 0 ≤ Inf LT y φ := Es_nonneg fun _ => qnorm_nonneg _
theorem WI_nn (h : ∀ y, 0 ≤ γ y) : 0 ≤ WI LT γ φ := lsum_nonneg fun y _ => Rat.mul_nonneg (h y) (Inf_nn y)

theorem Inf_le {y} (hy : y ∈ LT) : Inf LT y φ ≤ NN LT φ := by
  unfold Inf NN E0
  simp only [qnorm_eq, Es_lsum]
  refine lsum_mono fun w _ => ?_
  have := pyth' hy (fun H => φ H w) (fun _ => 0)
  have n : 0 ≤ Es LT (fun H => Es [y] (fun H => φ H w) H * Es [y] (fun H => φ H w) H) fun _ => 0 :=
    Es_nonneg fun _ => sq_pos _
  simp only [qsub, PiS]
  grind

theorem Inf_const (y) (ψ : QState d) : Inf LT y (fun _ : Fn m => ψ) = 0 := by
  unfold Inf E0
  have : ∀ H : Fn m, qsub ψ (PiS [y] (fun _ => ψ) H) = fun _ => 0 := fun H => funext fun w => by
    simp only [qsub, PiS, Es_const]; grind
  simp only [this, qnorm_zero, Es_const]

theorem Inf_gate (y U) (hU : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) :
    Inf LT y (fun H => applyGate U (φ H)) ≤ Inf LT y φ := Es_mono fun H => by
  have : qsub (applyGate U (φ H)) (PiS [y] (fun H => applyGate U (φ H)) H) =
      applyGate U (qsub (φ H) (PiS [y] φ H)) := funext fun i => by
    simp only [qsub, PiS, applyGate_eq, Es_lsum, Es_mul_left]
    rw [show ∀ a b : Rat, a - b = a + -1 * b from fun _ _ => by grind, ← lsum_mul_left, ← lsum_add]
    exact lsum_congr fun _ _ => by grind
  rw [this]; exact hU _

theorem diff_cut (y b v H) : qsub (cut b v (φ H)) (PiS [y] (fun H => cut b v (φ H)) H) =
    cut b v (qsub (φ H) (PiS [y] φ H)) := funext fun w => by
  simp only [qsub, PiS, cut]; split
  · rfl
  · rw [Es_const]; grind

theorem Inf_cut (y b) : Inf LT y (fun H => cut b true (φ H)) + Inf LT y (fun H => cut b false (φ H)) =
    Inf LT y φ := by
  unfold Inf E0; rw [← Es_add]
  exact Es_congr fun H => by rw [diff_cut, diff_cut, qnorm_cut]

theorem mix_upd_ne {y x} (h : x ≠ y) (B H : Fn m) (a) : mix LT B (upd H y a) x = mix LT B H x := by
  unfold mix; rw [upd_ne _ _ h]

theorem Inf_put {y} (hy : y ∈ LT) (B : Fn m) {x : Fin d → Query} {put : BitVec m → Fin d → Fin d}
    (hk : ∀ a w, x (put a w) = x w ∧ put a (put a w) = w) :
    Inf LT y (fun H w => φ H (put (mix LT B H (x w)) w)) ≤
      Inf LT y φ + NN LT fun H => cut (fun w => x w == y) true (φ H) := by
  let b := fun w => x w == y
  have cp : ∀ v (ψ : QState d) (G : Fn m), cut b v (fun w => ψ (put (G (x w)) w)) =
      fun w => cut b v ψ (put (G (x w)) w) := fun v ψ G => funext fun w => by
    simp only [cut, b, (hk _ w).1]
  rw [← Inf_cut y b, Rat.add_comm]
  refine Rat.le_trans (Rat.add_le_add_right.2 (?_ : _ ≤ Inf LT y φ)) (Rat.add_le_add_left.2 ?_)
  · refine Es_mono fun H => ?_
    rw [diff_cut (φ := fun H w => φ H (put (mix LT B H (x w)) w))]
    have : cut b false (qsub (fun w => φ H (put (mix LT B H (x w)) w))
        (PiS [y] (fun H w => φ H (put (mix LT B H (x w)) w)) H)) =
        cut b false fun w => qsub (φ H) (PiS [y] φ H) (put (mix LT B H (x w)) w) := funext fun w => by
      simp only [cut]; split
      · next h =>
        have : x w ≠ y := by simpa [b] using h
        simp only [qsub, PiS, Es_cons, Es_nil, mix_upd_ne this]
      · rfl
    rw [this, cp, qnorm_put hk]
    have := qnorm_cut b (qsub (φ H) (PiS [y] φ H))
    have := qnorm_nonneg (cut b true (qsub (φ H) (PiS [y] φ H)))
    grind
  · refine Rat.le_trans (Inf_le hy) (Es_mono fun H => ?_)
    show qnorm (cut b true _) ≤ _
    rw [cp, qnorm_put hk]; exact Rat.le_refl

theorem ind_sq (p : Prop) : ind p * ind p = ind p := by unfold ind; split <;> grind

theorem onto_sum {β : Type} [Enum β] (z : β) (ψ : QState d) :
    lsum Enum.elems (fun v => qnorm fun w => ind (z = v) * ψ w) = qnorm ψ := by
  simp only [qnorm_smul, ind_sq]; exact lsum_pick' z fun _ => qnorm ψ

theorem Inf_onto {y} (hy : y ∈ LT) (B : Fn m) (x) :
    lsum Enum.elems (fun v => Inf LT y (onto (fun H => mix LT B H x) v φ)) ≤
      Inf LT y φ + ind (x = y) * NN LT φ := by
  by_cases h : x = y
  · rw [ind_true h]
    have a : lsum Enum.elems (fun v => Inf LT y (onto (fun H => mix LT B H x) v φ)) ≤ NN LT φ := by
      refine Rat.le_trans (lsum_mono fun v _ => Inf_le hy) ?_
      unfold NN E0; rw [← Es_lsum]
      exact Es_mono fun H => by unfold onto; rw [onto_sum]; exact Rat.le_refl
    have := Inf_nn (LT := LT) (φ := φ) y
    grind
  · rw [ind_false h, Rat.zero_mul, Rat.add_zero]
    unfold Inf E0; rw [← Es_lsum]
    refine Es_mono fun H => ?_
    have : ∀ v, qsub (onto (fun H => mix LT B H x) v φ H) (PiS [y] (onto (fun H => mix LT B H x) v φ) H) =
        fun w => ind (mix LT B H x = v) * qsub (φ H) (PiS [y] φ H) w := fun v => funext fun w => by
      simp only [qsub, PiS, onto, Es_cons, Es_nil, mix_upd_ne h, avg_mul_left]; grind
    simp only [this]; rw [onto_sum]; exact Rat.le_refl

theorem pick_le (hn : LT.Nodup) (h0 : ∀ y, 0 ≤ γ y) (x) : lsum LT (fun y => γ y * ind (x = y)) ≤ γ x := by
  rw [lsum_congr (g := fun y => γ x * ind (y = x)) fun y _ => by
    by_cases h : x = y
    · subst h; rfl
    · rw [ind_false h, ind_false (Ne.symm h)]; grind, lsum_mul_left, lsum_ind_eq_of_nodup hn]
  have := Rat.mul_le_mul_of_nonneg_left (ind_le_one (x ∈ LT)) (h0 x)
  grind

/-- Weight of a superposition query. -/
def qm (γ : Query → Rat) (x : Fin d → Query) (ψ : QState d) : Rat :=
  lsum (List.finRange d) fun w => γ (x w) * (ψ w * ψ w)

variable (hn : LT.Nodup) (h0 : ∀ y, 0 ≤ γ y)
include h0

theorem WI_gate (U) (hU : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) :
    WI LT γ (fun H => applyGate U (φ H)) ≤ WI LT γ φ :=
  lsum_mono fun y _ => Rat.mul_le_mul_of_nonneg_left (Inf_gate y U hU) (h0 y)
omit h0 in
theorem WI_cut (b) : WI LT γ (fun H => cut b true (φ H)) + WI LT γ (fun H => cut b false (φ H)) = WI LT γ φ := by
  unfold WI; rw [← lsum_add]; exact lsum_congr fun y _ => by rw [← Inf_cut (φ := φ) y b, Rat.mul_add]
include hn
theorem WI_put (B : Fn m) {x : Fin d → Query} {put : BitVec m → Fin d → Fin d} (hk : ∀ a w, x (put a w) = x w ∧ put a (put a w) = w) :
    WI LT γ (fun H w => φ H (put (mix LT B H (x w)) w)) ≤ WI LT γ φ + E0 LT fun H => qm γ x (φ H) := by
  refine Rat.le_trans (lsum_mono fun y hy => Rat.mul_le_mul_of_nonneg_left (Inf_put hy B hk) (h0 y)) ?_
  simp only [Rat.mul_add, lsum_add]
  refine Rat.add_le_add_left.2 ?_
  unfold NN E0
  simp only [← Es_mul_left]; rw [← Es_lsum]
  refine Es_mono fun H => ?_
  simp only [qnorm_eq, ← lsum_mul_left]; rw [lsum_comm]
  refine lsum_mono fun w _ => ?_
  rw [lsum_congr (g := fun y => (γ y * ind (x w = y)) * (φ H w * φ H w)) fun y _ => by
    unfold cut; by_cases h : x w = y
    · simp [h, ind_true]
    · simp [h, ind_false], lsum_mul_right]
  exact Rat.mul_le_mul_of_nonneg_right (pick_le hn h0 _) (sq_pos _)
theorem WI_onto (B : Fn m) (x) :
    lsum Enum.elems (fun v => WI LT γ (onto (fun H => mix LT B H x) v φ)) ≤ WI LT γ φ + γ x * NN LT φ := by
  unfold WI; rw [lsum_comm]
  simp only [lsum_mul_left]
  refine Rat.le_trans (lsum_mono fun y hy => Rat.mul_le_mul_of_nonneg_left (Inf_onto hy B x) (h0 y)) ?_
  simp only [Rat.mul_add, lsum_add, ← Rat.mul_assoc, lsum_mul_right]
  exact Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_right (pick_le hn h0 _) (NN_nonneg _ _))

end GS
end Faest
