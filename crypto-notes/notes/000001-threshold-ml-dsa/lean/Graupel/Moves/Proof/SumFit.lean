import Graupel.Moves.Proof.SumMid
/-! # Across resharing under adaptive corruption: the sums of an attempt meet the caps -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Sums (nonceOf valueOf responseOf lockOf)
variable {Y : Type} {L : Line} {k : Kind} {key : RQ} {y : Family L k} {t : Fin k.n → ℝ}

theorem fits_of (h : Falls.Sums.Good 1 key k y.old t) : ∃ ℓ, Fits key y t ℓ := by
  obtain ⟨n, x, hx, sum⟩ := h
  have ne : y.S.Nonempty := card_pos.1 n
  have part (i j v) : y.part j v i = (x i).part j v := ((hx i).2.2.2.2 j v).symm
  have S (i) : (x i).S = y.S := (hx i).2.2.1
  refine ⟨.pi fun i => (x i).ℓ.toAddMonoidHom, fun j v => funext fun i => ?_, le_of_eq_of_le (sum_congr rfl fun i _ => ?_) sum⟩
  · simp only [Pi.add_apply, part, Opening.part, S, zero_add]
    rw [show ∀ a b : RQ, lagrange y.S j • (a + b) = lagrange y.S j • a + lagrange y.S j • b by
      simp only [Algebra.smul_def, mul_add, implies_true], map_add, add_assoc]; rfl
  · have e : (x i).ℓ key + ∑ j ∈ y.S, y.part j 0 i = (x i).phase key := by
      simp only [part, Opening.part, Opening.phase, S, zero_add, sum_add_distrib, map_add, map_sum, add_assoc]
      rw [sum_eq_single (y.S.min' ne) (fun j _ q => if_neg fun l => q (l.unique (isLeast_min' ..))) (fun q => absurd (min'_mem ..) q),
        if_pos (isLeast_min' ..)]
    rw [Opening.error, (hx i).2.1, (hx i).2.2.2.1, ← e]; rfl
/-- The amount that the honest signers add, from their shares. -/
theorem gain_eq {ℓ} (h : Fits key y t ℓ) {H : Finset Party} (sub : H ⊆ y.S) (f : Party → RQ) (x : RQ) (i) :
    gain y ℓ H (∑ j ∈ H, lagrange y.S j • f j - x) i = ∑ j ∈ H, y.part j (f j) i - (ℓ x i + ∑ j ∈ y.S, y.part j 0 i) := by
  have e : ∑ j ∈ H, y.part j (f j) i = ∑ j ∈ H, (ℓ (lagrange y.S j • f j) i + y.part j 0 i) := sum_congr rfl fun j _ => by rw [h.1]; rfl
  rw [gain, e, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply, sum_add_distrib, ← sum_sdiff sub]; ring
theorem good_of {ℓ} (h : Fits key y t ℓ) {H : Finset Party} (sub : H ⊆ y.S) (ne : H.Nonempty) (f : Party → RQ) :
    Good k y H f fun i => t i + k.m * ((gain y ℓ H (∑ j ∈ H, lagrange y.S j • f j - key) i).val / Q) := by
  refine ⟨ne, le_of_eq_of_le (sum_congr rfl fun i _ => congrArg (· ^ 2) ?_) h.2⟩
  simp only [gain_eq h sub]
  generalize ∑ j ∈ H, y.part j (f j) i = a, ℓ key i + ∑ j ∈ y.S, y.part j 0 i = b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, ((a - b).val : ℝ) = a.val - b.val + Q * z := by
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a.val : ℤ) - b.val) ((a - b).val : ℤ) Q).1
      (by push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq])
    exact ⟨z, by have : (((a - b).val : ℤ) : ℝ) = ((a.val - b.val + Q * z : ℤ) : ℝ) := congrArg _ (by linarith)
                 exact_mod_cast this⟩
  have q0 : (Q : ℝ) ≠ 0 := NeZero.ne _
  rw [off, off, hz, show t i + k.m * ((a.val - b.val + Q * z) / Q) - k.m * (a.val / Q) = t i - k.m * (b.val / Q) + k.m * z by field_simp; ring]
  by_cases m0 : (k.m : ℝ) = 0
  · simp [m0]
  · rw [add_div, mul_div_cancel_left₀ _ m0, round_add_intCast]; push_cast; ring_nf

variable {E : Evaluator} {κ : Up.Keys engine} (ex : (Graupel.setup E 1 128 ∅).Exact κ)
include ex
theorem fits_nonce {x : Moment L} {α} (hn : 1 ≤ #x.S) (ok : E.passes (E.eval (.above κ.table) α)) :
    (∃ ℓ, Fits (ringElement κ.x') (x.wide E (.above κ.table) (E.eval (.above κ.table) α)) (nonceOf κ α x.τ.2).1 ℓ) ∧
    ∃ ℓ, Fits (ringElement κ.x') (x.narrow E (.above κ.table) (E.eval (.above κ.table) α)) (nonceOf κ α x.τ.2).2 ℓ := by
  refine (Falls.Sums.good_nonce le_rfl (by norm_num) ex (x := x.old) hn ok).imp (fun a => fits_of ?_) fun a => fits_of ?_ <;>
    simpa only [Family.old, Moment.wide, Moment.narrow, Moment.old, Falls.Sums.Moment.wide, Falls.Sums.Moment.narrow] using a
variable {h : Kept L Y} (ok : h.old.Ok 1 E (.above κ.table))
include ok
theorem fits_value (j x) : ∃ ℓ, Fits (ringElement κ.x') (h.value E (.above κ.table) j x) (valueOf κ h.old) ℓ :=
  fits_of (Falls.Sums.good_value le_rfl (by decide) ex ok j x)
theorem fits_response (x) : ∃ ℓ, Fits (ringElement κ.x') (h.response (.above κ.table) x) (responseOf κ h.old) ℓ :=
  fits_of (Falls.Sums.good_response le_rfl (by decide) ex ok x)
theorem fits_lock (j l' B x) : ∃ ℓ, Fits (ringElement κ.x') (h.lock E (.above κ.table) j l' B x) (lockOf κ h.old l' B) ℓ :=
  fits_of (Falls.Sums.good_lock le_rfl (by decide) ex ok j l' B x)
end Graupel.Reshare.Moves.Sums
