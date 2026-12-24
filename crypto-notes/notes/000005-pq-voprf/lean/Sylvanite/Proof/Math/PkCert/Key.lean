import Sylvanite.Proof.Math.PkCert.Cert
import Sylvanite.Proof.Math.Privacy.Embed
import Sylvanite.Spec.Protocol
import Sylvanite.Spec.Lemmas.Math.PkCert.KeyMore
import Sylvanite.Spec.Lemmas.Eqns.Math.PkCert.Cos
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.PkCert.Key
/-!
# Soundness of the key certificate: constraints 2-6 of SPEC.md 8.2 and the guard imply (K1*)
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset Matrix

theorem incl_slot {A : Type} [CommRing A] {N s d : ℕ} [NeZero N] [NeZero d] (h : N = s * d)
    (hs : 0 < s) (a : Neg A N) (ha : ∀ j : Fin N, ¬ s ∣ j → coeff a j = 0) :
    incl h (slot h a ⟨0, hs⟩) = a := by
  rw [slot, incl, evalAt_ofCoeff]
  conv_rhs => rw [← ofCoeff_coeff a]
  simp only [ofCoeff, LinearMap.coe_mk, AddHom.coe_mk]
  refine Fintype.sum_of_injective (pos h ⟨0, hs⟩) (fun i j e => ?_) _ _ (fun j hj => ?_) fun k => ?_
  · simp only [pos, Fin.mk.injEq, zero_add] at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hs e)
  · rw [ha j, zero_smul]
    rintro ⟨c, hc⟩
    have : c < d := by have := j.2; rw [hc, h] at this; exact lt_of_mul_lt_mul_left' this
    exact hj ⟨⟨c, this⟩, Fin.ext (by simp [pos, hc])⟩
  · simp [pos, Algebra.smul_def, pow_mul]

variable {P : Params}

namespace KeyCert
variable (C : KeyCert)

variable {C}

/-- **Soundness of the certificate.** If the committed elements satisfy the constraints modulo
`q` and the guard bound, their centred lift is a key witness that satisfies (K1*). -/
theorem Rel.sound (hC : C.Fits P) {ψ : ZMod P.q} {hψ : IsPrimitiveRoot ψ (2 * P.N)}
    {K : P.FullKey} {w : WitQ P} (H : C.Rel hψ K w) (hB : w.normSq ≤ C.B2) :
    w.lift.Encrypts K ∧ C.K1star w.lift := by
  obtain ⟨tl, hl, ht, hcos, htt, hok⟩ := id hC
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hN⟩, hN5⟩, -⟩, -⟩, ok₀⟩, ok₁⟩, ok₂⟩, -⟩, -⟩, -⟩ := hok
  have hT := cosTable_of_cosOk hN5 hcos
  have hk : ∀ b, P.incl (w.lift.kt b) = lift (w.kt b) := fun b =>
    incl_slot P.hN (s_pos P) _ fun j hj => by simp [lift, H.sub b j hj]
  have n₀ := nsqV_nonneg fun a => lift (grp₀ w.Pr w.Pu a)
  have n₁ := nsqV_nonneg fun a => lift (grp₁ w.Pv a)
  have n₂ := nsqV_nonneg fun b => lift (w.kt b)
  rw [WitQ.normSq] at hB
  refine ⟨⟨?_, ?_⟩, k1star_of_le hC ?_ (H.g₁.le hψ hn hN hT ok₁ (by omega)) ?_⟩
  · ext i j : 2
    refine eq_of_hat hψ hn fun c hc => ?_
    rw [← H.encU i j c hc]
    simp [WitQ.lift, mul_apply, cast_lift]
  · ext i j : 2
    refine eq_of_hat hψ hn fun c hc => ?_
    rw [← H.encV i j c hc]
    simp only [Matrix.add_apply, Matrix.smul_apply, map_apply, Params.PkWit.diag, of_apply, hk,
      mul_apply, transpose_apply, map_add, map_sum, map_mul, smul_eq_mul, eq_comm (a := i)]
    split_ifs <;> simp [WitQ.lift, cast_lift]
  · have := H.g₀.le hψ hn hN hT ok₀ (by omega)
    convert this using 1
    funext a; cases a <;> rfl
  · have := (H.g₂.le hψ hn hN hT ok₂ (by omega)).1
    rwa [← nsqV_incl, funext hk]

/-- The published `tt` values bound `|t(w)|²` at every embedding. -/
theorem Fits.norm_tz_le (hC : C.Fits P) {s : ℝ} (hs : ∀ k < P.d, (C.tt k : ℝ) ≤ 2 ^ 20 * s)
    (ω : ℂ) (hω : ω ^ P.N = -1) : ‖emb ω hω P.tz‖ ^ 2 ≤ s := by
  obtain ⟨tl, hl, ht, hcos, htt, hok⟩ := hC
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hd5⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨k, -, rfl⟩ := exists_root hω
  have hk := Nat.mod_lt k (NeZero.pos P.d)
  have a := norm_emb_le_of_ttOk hd5 hl htt P.t ht hk
  rw [← norm_tz] at a
  exact le_of_mul_le_mul_left (a.trans (hs _ hk)) (by positivity)

end KeyCert
end Sylvanite.Math.PkCert
