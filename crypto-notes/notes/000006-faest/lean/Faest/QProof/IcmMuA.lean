import Faest.QProof.IcmMuA1
import Faest.QProof.IcmMuA2
/-! A2: the real world against resampled mode. -/
namespace Faest.QI
open Prog hiding pure bind
open Ideal Ctx
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.MuSig d Bool} {p c qs n b K : Nat}

namespace MuA

noncomputable abbrev realC (B : C.QAdv C.MuSig d Bool) : Cont C.P.lam 128 d :=
  fun E ψ => runC H (flat (S := C.MuSig) H (C.muReal E)) (ans E) (ans E) B () ψ Kb
noncomputable abbrev resC (B : C.QAdv C.MuSig d Bool) : Cont C.P.lam 128 d :=
  fun E ψ => runC H (hRes C H) Cipher.answer Cipher.answer B E ψ Kb

theorem real_QF (B : C.QAdv C.MuSig d Bool) (E) : QF (realC (H := H) B E) := runC_QF Kb_QF B ()
theorem res_QF (B : C.QAdv C.MuSig d Bool) (E) : QF (resC (H := H) B E) := runC_QF Kb_QF B E

attribute [local irreducible] Good in
theorem main {K' : Rat} {ρ : Nat} (hK : 0 ≤ K') (hp : ∀ mu (sets : List (List (Nat × Nat))), sets.flatten.length ≤ b →
      ∀ (i : Nat) T, (draw C H mu sets).expect (fun ω => ind (ω.2.2[i]? = some T)) ≤ K' / (2 ^ C.P.lam * 2 ^ 128 * 2 ^ 128))
    (B : C.QAdv C.MuSig d Bool) : ∀ (p c qs : Nat) (R : Rec C.P.lam 128), B.Calls p c → B.Asks C.isNew qs →
      B.Asks (C.longNew b) 0 → R.length + c + qs * b ≤ ρ →
      Good (qs * (b * (2 * K' * ρ / (2 ^ C.P.lam * 2 ^ 128)))) (qs * (qs * (b * b * K')))
        (qs * (qs * (b * b * K') * (p * (8 / (2 ^ C.P.lam * 2 ^ 128))))) R (realC (H := H) B) (resC (H := H) B) := by
  have N0 : (0 : Rat) < 2 ^ C.P.lam * 2 ^ 128 := Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
  have n0 : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have h0 : 0 ≤ b * (2 * K' * ρ / (2 ^ C.P.lam * 2 ^ 128)) := by
    rw [Rat.div_def]
    exact mul_nn (n0 _) (mul_nn (mul_nn (by grind) (n0 _)) (Rat.le_of_lt (Rat.inv_pos.2 N0)))
  have β0 : 0 ≤ b * b * K' := mul_nn (mul_nn (n0 _) (n0 _)) hK
  have e0 : (0 : Rat) ≤ 8 / (2 ^ C.P.lam * 2 ^ 128) := Rat.le_of_lt (div_pos' (by decide) N0)
  generalize hh : b * (2 * K' * ρ / (2 ^ C.P.lam * 2 ^ 128)) = h at h0 ⊢
  generalize hβ : b * b * K' = β at β0 ⊢
  generalize he : (8 : Rat) / (2 ^ C.P.lam * 2 ^ 128) = e at e0 ⊢
  have a0 : ∀ j : Nat, 0 ≤ j * h := fun j => mul_nn (n0 _) h0
  have x0 : ∀ j : Nat, 0 ≤ j * β := fun j => mul_nn (n0 _) β0
  have b0 : ∀ j : Nat, 0 ≤ j * (j * β) := fun j => mul_nn (n0 _) (x0 j)
  have y0 : ∀ j p : Nat, 0 ≤ j * β * (p * e) := fun j p => mul_nn (x0 j) (mul_nn (n0 _) e0)
  have d0 : ∀ j p : Nat, 0 ≤ j * (j * β * (p * e)) := fun j p => mul_nn (n0 _) (y0 j p)
  induction B with
  | pure a => exact fun p c qs R _ _ _ _ => Good.refl (fun E => (Kb_QF a ()).nonneg) (a0 _) (b0 _) (d0 _ _)
  | unif m k ih => exact fun p c qs R h1 h2 h3 h4 => Good.avg fun i => ih i p c qs R ⟨h1.1 i, h1.2 i⟩ (h2 i) (h3 i) h4
  | gate U hU k ih =>
    exact fun p c qs R h1 h2 h3 h4 => (ih p c qs R h1 h2 h3 h4).map (a0 _) (b0 _) (d0 _ _) hU (gate_short hU)
  | measure f k ih =>
    exact fun p c qs R h1 h2 h3 h4 => (ih true p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4).cut
      (ih false p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4) f
  | qquery x put hk k ih =>
    intro p c qs R h1 h2 h3 h4
    simp only [QProg.Calls, QProg.Asks, QProg.AtMost, List.any_eq_true, Bool.false_eq_true, and_false, exists_false,
      ite_false] at h1 h2 h3
    exact (ih p c qs R h1 h2 h3 h4).map (g := fun ψ w => ψ (put (H (x w)) w)) (a0 _) (b0 _) (d0 _ _)
      (fun ψ => Std.le_of_eq (qnorm_put hk H ψ)) fun ψ χ => Std.le_of_eq (qnorm_put hk H (qsub ψ χ))
  | query q k ih =>
    intro p c qs R h1 h2 h3 h4
    cases q with
    | super u =>
      obtain ⟨⟨p1, h1⟩, h1'⟩ : (1 ≤ p ∧ ∀ r, _) ∧ ∀ r, _ := h1
      obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have t := (ih () p c qs R ⟨h1 _, h1' _⟩ (h2 _) (h3 _) h4).super (b0 _) u
      rw [he] at t
      exact t.mono Rat.le_refl Rat.le_refl (by push_cast; grind)
    | call z =>
      obtain ⟨h1, c1, h1'⟩ : (∀ r, _) ∧ 1 ≤ c ∧ ∀ r, _ := h1
      exact Good.one z (F := fun r => realC (k r)) (G := fun r => resC (k r)) (b0 _)
        (fun r E => QF.zero (real_QF _ E)) (fun r E => QF.zero (res_QF _ E)) fun r =>
          ih r p (c - 1) qs _ ⟨h1 _, h1' _⟩ (h2 _) (h3 _) (by simp only [List.length_cons]; omega)
    | ask q =>
      obtain ⟨h1, h1'⟩ : (∀ r, _) ∧ ∀ r, _ := h1
      cases q with
      | ro x => exact ih (H x) p c qs R ⟨h1 _, h1' _⟩ (h2 _) (h3 _) h4
      | new mu sets =>
        obtain ⟨q1, h2⟩ : 1 ≤ qs ∧ ∀ r, _ := h2
        obtain ⟨j, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by omega⟩
        have hl : sets.flatten.length ≤ b := by
          refine Nat.le_of_not_lt fun g => ?_
          simp [QProg.Asks, QProg.AtMost, longNew, -List.length_flatten, g] at h3
        have h3' : ∀ r, QProg.Asks (k r) (C.longNew b) 0 := by
          simpa [QProg.Asks, QProg.AtMost, longNew, -List.length_flatten, Nat.not_lt.2 hl] using h3
        rw [Nat.succ_mul] at h4
        have t := Good.call (R := R) (draw C H mu sets) (·.2.2) (j := j) (b := b) (ρ := ρ)
          (F := fun ω E => realC (H := H) (k (answer C ω E)) E) (G := fun ω E => resC (H := H) (k (answer C ω E)) E)
          (fun ω E => real_QF _ E) (fun ω E => (res_QF _ E).nonneg) (a0 j) (x0 j) (y0 j p) hK
          ((draw_length C H mu sets).mono fun ω g => ⟨by omega,
            Good.lists ω.2.1 (F := fun r => realC (k (ω.1, r))) (G := fun r => resC (k (ω.1, r))) (b0 _)
              (fun r E => QF.zero (real_QF _ E)) (fun r E => QF.zero (res_QF _ E)) fun r R' g' =>
                ih (ω.1, r) p c j R' ⟨h1 _, h1' _⟩ (h2 _) (h3' _) (by have := g'.trans (congrArg (R.length + ·) g.2); omega)⟩)
          (by omega) (hp mu sets hl)
        rw [hh, hβ] at t
        have f1 : realC (H := H) (.query (.ask (.new mu sets)) k) = fun E ψ => (draw C H mu sets).expect fun ω =>
            realC (H := H) (k (answer C ω E)) E ψ := by
          funext E ψ; exact expect_real C H mu sets E _
        have f2 : resC (H := H) (.query (.ask (.new mu sets)) k) = fun E ψ => (draw C H mu sets).expect fun ω =>
            resC (H := H) (k (answer C ω (ω.2.2.foldl Cipher.swapIn E))) (ω.2.2.foldl Cipher.swapIn E) ψ := by
          funext E ψ; exact expect_hRes C H mu sets E _
        rw [f1, f2]
        have := mul_nn (n0 (j + 1)) (mul_nn β0 (mul_nn (n0 p) e0))
        exact t.mono (by push_cast; grind) (by push_cast; grind) (by push_cast at this ⊢; grind)

end MuA
open MuA

theorem muA (h : MuHyp C H B p c qs n b K) {η : Rat} (hη : 0 < η) :
    icm (fun E => valF C H (C.muReal E) B E) ≤ (1 + η) * (icm (valS C H (hRes C H) B) +
      2.02 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam) +
      (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) := by
  have n0 : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have hb : (b : Rat) ≤ 2 ^ 50 := by exact_mod_cast h.b_le
  have k0 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have t := main (d := d) (H := H) (K' := 1.01 * K) (ρ := c + qs * b) (b := b) (by have := n0 K; grind) (fun mu sets hl i T => by
    refine Rat.le_trans (draw_point h.spread (by have := h.b_le; omega) mu hl i T) ?_
    have h1 := inv_anti (a := 2 ^ 128 / 1.01) (b := 2 ^ 128 - b) (by grind) (by grind)
    have h2 := mul_le_l h1 (mul_nn (n0 K) (Rat.le_of_lt (Rat.inv_pos.2 k0)))
    simp only [Rat.div_def, Rat.inv_mul_rev] at h2 ⊢
    grind) B p c qs [] h.calls h.new h.short (by simp) (fun _ => qinit d) η hη
  have e1 : nn (fun _ : C.Ciph => qinit d) ≤ 1 := expect_le _ fun _ => qn_qinit
  have e0 := MuA.nn_nonneg fun _ : C.Ciph => qinit d
  rw [pot_const] at t
  refine Rat.le_trans t ?_
  clear t
  show (1 + η) * (icm (valS C H (hRes C H) B) + _) + _ ≤ _
  have i0 : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 k0)
  have a0 := mul_nn (mul_nn (mul_nn (mul_nn (n0 qs) (n0 b)) (n0 K)) (n0 (c + qs * b))) i0
  have d0 := mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (n0 qs) (n0 b)) (n0 qs)) (n0 b)) (n0 K)) (n0 p)) i0
  have a1 := mul_le_l (mul_le_l e1 a0) (show 0 ≤ 1 + η by grind)
  have η0 : 0 ≤ 1 + 1 / η := by have := one_div_pos hη; grind
  have d1 := mul_le_l (mul_le_l e1 d0) η0
  have d2 := mul_nn η0 d0
  rw [show (2 : Rat) ^ (C.P.lam + 128) = 2 ^ C.P.lam * 2 ^ 128 by grind]
  generalize 1 + 1 / η = s at *
  simp only [Rat.div_def, Rat.inv_mul_rev] at *
  push_cast at *
  grind

end Faest.QI
