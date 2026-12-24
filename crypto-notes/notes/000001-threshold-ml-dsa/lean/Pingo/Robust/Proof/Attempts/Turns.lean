import Pingo.Robust.Statement.Attempts
import JointTest.Proof.CosetSum
import JointTest.Proof.Steering
import Common.Tools.RingRot
import Common.Tools.RingConj
import Common.Tools.Norm
/-! # Turns on cells, challenges and nonces -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal

open Negacyclic

theorem turnCells_apply (a : ZMod 512) (x : Pad 10) (i) :
    turnCells a x i = if flip a 6 i then 1023 - x (shiftE a 6 i) else x (shiftE a 6 i) := by
  rw [turnCells, rot_apply, rot_apply]
  cases flip a 6 i
  · simp
  · simp [neg_add_eq_sub]
theorem turnCells_bijective (a : ZMod 512) : Bijective (turnCells a) :=
  (Equiv.addRight fun i => if rot a (1 : Vec 6 ℤ) i = -1 then (1023 : ZMod (2 ^ 10)) else 0).bijective.comp (rot_bijective a)
theorem ev_back {S : Type} [CommRing S] (a : ZMod 512) (c : Chal) :
    ev (fun k => (back a c k : S)) = ρ ^ (-a).val * ev fun k => (c k : S) := by
  have e : (fun k => (back a c k : S)) = mul (fun k => ((mono (-a) k : ℤ) : S)) fun k => (c k : S) := funext fun k => by
    refine Eq.trans ?_ (map_mul' (Int.castRingHom S) (mono (-a)) c k)
    have e (v : Vec 1 ℤ) : elt v 0 = v := funext fun k => congrArg v (Fin.ext (by simp [finProdFinEquiv]))
    have := elt_scale_int (n := 1) (mono (-a)) c 0
    rw [e, e] at this
    exact congrArg Int.cast (congrFun this k)
  rw [e, ev_mul, ev_mono]
theorem scale_back {S : Type} [CommRing S] {n : ℕ} (a : ZMod 512) (c : Chal) (v : Vec n S) : rot a (scale (back a c) v) = scale c v :=
  ext_ev fun j => by
    rw [ev_rot, ev_scale, ev_scale, ev_back, ← mul_assoc, ← mul_assoc, ← pow_add]
    rcases val_add_neg a with h | h <;> simp [h, ρ_pow_512]
theorem fit_back (a : ZMod 512) {c : Chal} (h : Fit c) : Fit (back a c) := by
  have pm (b : Chal) : polyMul b (conjugate b) = mul b (conj b) := rfl
  have e : mul (back a c) (conj (back a c)) = mul c (conj c) := ev_injective (by
    have := ev_back (S := ℤ) a c
    simp only [Int.cast_id] at this
    rw [ev_mul, ev_mul, ev_conj, ev_conj, this, map_mul]
    linear_combination (ev c * invert (ev c)) * invert_pow (S := ℤ) (-a).val)
  refine ⟨?_, by rw [pm, e]; exact h.2.1, fun k => ?_⟩
  · exact (Fintype.sum_equiv (shiftE (-a) 1) _ (fun k => c k ^ 2) fun i => by
      rw [back, rot_apply]; split_ifs <;> simp).trans h.1
  · rw [back, rot_apply]; split_ifs
    · rw [abs_neg]; exact h.2.2 _
    · exact h.2.2 _
theorem turns : Turns := fun a => ⟨turnCells_bijective a, fun _ => fit_back a, fun c x => Prod.ext (scale_back ..) (scale_back ..), fun x i => by
  have v : ∀ y : ZMod (2 ^ 10), (1023 - y).val + y.val = 1023 := by decide +kernel
  simp only [rot_apply, summed, turnCells_apply]
  split_ifs
  · refine .inr ?_
    have := congrArg (Nat.cast : ℕ → Fq) (v (x (shiftE a 6 i)))
    have q0 : (8380417 : Fq) = 0 := by decide +kernel
    push_cast at this ⊢
    show _ = (1 : Fq)
    linear_combination (-8184) * this - q0
  · exact .inl (sub_self _)⟩

/-- The opened sum is uniform for every turn and shift. -/
theorem inside_turned (a : ZMod 512) (shift : Pad 10) : inside.map (fun w => turnCells a (cells w) + shift) = Common.unif (Pad 10) := by
  have := inside_cells 0
  simp only [add_zero] at this
  rw [← unif_map_equiv (Equiv.addRight shift), ← unif_map_equiv (Equiv.ofBijective _ (turnCells_bijective a)), ← this, PMF.map_comp, PMF.map_comp]
  rfl
theorem mean_turned (a : ZMod 512) (shift : Pad 10) (g : Pad 10 → ℝ≥0∞) :
    mean inside (fun w => g (turnCells a (cells w) + shift)) = mean inside fun w => g (cells w + shift) := by
  rw [← mean_map inside (fun w => turnCells a (cells w) + shift), ← mean_map inside (fun w => cells w + shift), inside_turned, inside_cells]

/-- A turn moves centre and coset. -/
theorem given_turned {τ : ℝ × ℝ} (t1 : τ.1 ≠ 0) (t2 : τ.2 ≠ 0) (A : Mat) (a : ZMod 512) (u : RealPair) (w : Common.Vec 6 Fq) :
    (given (JointTest.around τ u) (image A · = w)).map (turned a) = given (JointTest.around τ (rot a u.1, rot a u.2)) (image A · = rot a w) := by
  let E : Pair ≃ Pair := ⟨turned a, turned (-a), fun y => Prod.ext (rot_neg_rot ..) (rot_neg_rot ..),
    fun y => Prod.ext (rot_rot_neg ..) (rot_rot_neg ..)⟩
  have one {n : ℕ} {s : ℝ} (hs : s ≠ 0) (u : Common.Vec n ℝ) (y : Common.Vec n ℤ) :
      ∏ i, gauss s (rot a u i) (rot a y i) = ∏ i, gauss s (u i) (y i) :=
    Fintype.prod_equiv (shiftE a n) _ _ fun i => by
      rw [rot_apply, rot_apply]; split_ifs
      exacts [Gauss.gauss_neg hs _ _, rfl]
  have e : JointTest.around τ u = (JointTest.around τ (rot a u.1, rot a u.2)).map E.symm := by
    ext y
    rw [JointTest.Proof.map_equiv_apply, Equiv.symm_symm, JointTest.around, JointTest.around, Gauss.indep₂_apply, Gauss.indep₂_apply]
    exact (congrArg₂ (· * ·) (one t1 _ _) (one t2 _ _)).symm
  rw [← given_map_equiv E (JointTest.around τ (rot a u.1, rot a u.2)), ← e]
  exact congrArg (fun t => (given (JointTest.around τ u) t).map (turned a)) (funext fun y => propext
    ⟨fun h => (image_rot A a y).trans (congrArg _ h), fun h => (rot_bijective a).1 ((image_rot A a y).symm.trans h)⟩)

end Pingo.Robust.Proof
