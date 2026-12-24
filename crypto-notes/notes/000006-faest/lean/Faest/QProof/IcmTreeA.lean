import Faest.QProof.IcmTreeCall
import Faest.QProof.IcmTreeLink
/-! A2*: the real world against programmed uniform blocks. -/
namespace Faest.QI.Tr
open Prog hiding pure bind
open Ideal Ctx Swap MuA
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {B : C.QAdv C.TreeSig d Bool} {p c qs b K : Nat}

noncomputable abbrev realC (B : C.QAdv C.TreeSig d Bool) : Cont C.P.lam 128 d :=
  fun E ψ => runC H (flat (S := C.TreeSig) H (C.treeRealE E)) (ans E) (ans E) B () ψ Kb
noncomputable abbrev outC (w : Rat) (B : C.QAdv C.TreeSig d Bool) : Cont C.P.lam 128 d :=
  fun E ψ => w * runC H (hT C H) Cipher.answer Cipher.answer B E ψ Kb

theorem real_QF (B : C.QAdv C.TreeSig d Bool) (E) : QF (realC (H := H) B E) := runC_QF Kb_QF B ()
theorem out_nn {w : Rat} (hw : 0 ≤ w) (B : C.QAdv C.TreeSig d Bool) (E ψ) : 0 ≤ outC (H := H) w B E ψ :=
  mul_nn hw ((runC_QF Kb_QF B E).nonneg ψ)
theorem out_zero (w : Rat) (B : C.QAdv C.TreeSig d Bool) (E) : outC (H := H) w B E (fun _ => 0) = 0 := by
  have := QF.zero (runC_QF (H := H) (h := hT C H) (Gc := Cipher.answer) (Gq := Cipher.answer) Kb_QF B E)
  simp only [outC] at this ⊢
  rw [this, Rat.mul_zero]

theorem good_up {κ n : Nat} {A B D : Rat} {R : Rec κ n} {F F' G G' : Cont κ n d} (h : Good A B D R F G)
    (e : ∀ E ψ, F' E ψ = F E ψ) (e' : ∀ E ψ, G E ψ ≤ G' E ψ) : Good A B D R F' G' := fun Φ => by
  have : icm (fun E => G E (Φ E)) ≤ icm fun E => G' E (Φ E) := expect_mono _ fun _ => e' _ _
  simp only [e]
  exact tri_weak (h Φ) (by grind) Rat.le_refl

attribute [local irreducible] Good in
theorem main (hP : ParamsOK C.P) (hb : b < 2 ^ 128) {ρ : Nat}
    (ok : ∀ mu δ, C.isWideTree (.tree mu δ) = false → CallOK (tcall C H (mu, δ)) b K)
    (B : C.QAdv C.TreeSig d Bool) : ∀ (p c qs : Nat) (R : Rec C.P.lam 128), B.Calls p c → B.Asks C.isTree qs →
      B.Asks C.isWideTree 0 → R.length + c + qs * b ≤ ρ →
      Good ((ratio b ^ b) ^ qs * (qs * (b * (2 * K * ρ / (2 ^ C.P.lam * 2 ^ 128)))))
        (qs * ((ratio b ^ b) ^ qs * (qs * (b * b * K))))
        (qs * ((ratio b ^ b) ^ qs * (qs * (b * b * K)) * (p * (8 / (2 ^ C.P.lam * 2 ^ 128))))) R (realC (H := H) B)
        (outC (H := H) ((ratio b ^ b) ^ qs) B) := by
  have N0 : (0 : Rat) < 2 ^ C.P.lam * 2 ^ 128 := Rat.mul_pos (Rat.pow_pos (by decide)) (Rat.pow_pos (by decide))
  have n0 : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have h0 : (0 : Rat) ≤ b * (2 * K * ρ / (2 ^ C.P.lam * 2 ^ 128)) := by
    rw [Rat.div_def]
    exact mul_nn (n0 _) (mul_nn (mul_nn (mul_nn (by decide) (n0 _)) (n0 _)) (Rat.le_of_lt (Rat.inv_pos.2 N0)))
  have β0 : (0 : Rat) ≤ b * b * K := mul_nn (mul_nn (n0 _) (n0 _)) (n0 _)
  have e0 : (0 : Rat) ≤ 8 / (2 ^ C.P.lam * 2 ^ 128) := Rat.le_of_lt (div_pos' (by decide) N0)
  have g1 : 1 ≤ ratio b ^ b := pi_one_le_pow (one_le_ratio b) b
  generalize hh : (b : Rat) * (2 * K * ρ / (2 ^ C.P.lam * 2 ^ 128)) = h at h0 ⊢
  generalize hβ : (b : Rat) * b * K = β at β0 ⊢
  generalize he : (8 : Rat) / (2 ^ C.P.lam * 2 ^ 128) = e at e0 ⊢
  generalize hg : ratio b ^ b = g at g1 ⊢
  have w1 : ∀ j : Nat, 1 ≤ g ^ j := pi_one_le_pow g1
  have w0 : ∀ j : Nat, 0 ≤ g ^ j := fun j => Rat.le_trans (by decide) (w1 j)
  have a0 : ∀ j : Nat, 0 ≤ g ^ j * (j * h) := fun j => mul_nn (w0 j) (mul_nn (n0 _) h0)
  have x0 : ∀ j : Nat, 0 ≤ g ^ j * (j * β) := fun j => mul_nn (w0 j) (mul_nn (n0 _) β0)
  have b0 : ∀ j : Nat, 0 ≤ j * (g ^ j * (j * β)) := fun j => mul_nn (n0 _) (x0 j)
  have y0 : ∀ j p : Nat, 0 ≤ g ^ j * (j * β) * (p * e) := fun j p => mul_nn (x0 j) (mul_nn (n0 _) e0)
  have d0 : ∀ j p : Nat, 0 ≤ j * (g ^ j * (j * β) * (p * e)) := fun j p => mul_nn (n0 _) (y0 j p)
  induction B with
  | pure a =>
    exact fun p c qs R _ _ _ _ => good_up (Good.refl (F := fun _ => Kb a ()) (fun E => (Kb_QF a ()).nonneg) (a0 _) (b0 _) (d0 _ _))
      (fun _ _ => rfl) fun _ ψ => pi_one_le_mul (w1 _) ((Kb_QF a ()).nonneg ψ)
  | unif m k ih =>
    exact fun p c qs R h1 h2 h3 h4 => good_up (Good.avg fun i => ih i p c qs R ⟨h1.1 i, h1.2 i⟩ (h2 i) (h3 i) h4)
      (fun _ _ => rfl) fun _ _ => Std.le_of_eq (avg_mul_left _ _)
  | gate U hU k ih =>
    exact fun p c qs R h1 h2 h3 h4 => (ih p c qs R h1 h2 h3 h4).map (a0 _) (b0 _) (d0 _ _) hU (gate_short hU)
  | measure f k ih =>
    exact fun p c qs R h1 h2 h3 h4 => good_up ((ih true p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4).cut
      (ih false p c qs R ⟨h1.1 _, h1.2 _⟩ (h2 _) (h3 _) h4) f) (fun _ _ => rfl) fun _ _ => Std.le_of_eq (Rat.mul_add ..).symm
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
      exact Good.one z (F := fun r => realC (k r)) (G := fun r => outC (g ^ qs) (k r)) (b0 _)
        (fun r E => QF.zero (real_QF _ E)) (fun r E => out_zero _ _ E) fun r =>
          ih r p (c - 1) qs _ ⟨h1 _, h1' _⟩ (h2 _) (h3 _) (by simp only [List.length_cons]; omega)
    | ask q =>
      obtain ⟨h1, h1'⟩ : (∀ r, _) ∧ ∀ r, _ := h1
      cases q with
      | ro x => exact ih (H x) p c qs R ⟨h1 _, h1' _⟩ (h2 _) (h3 _) h4
      | tree mu δ =>
        obtain ⟨q1, h2⟩ : 1 ≤ qs ∧ ∀ r, _ := h2
        obtain ⟨j, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by omega⟩
        have hw : C.isWideTree (.tree mu δ) = false ∧ ∀ r, QProg.Asks (k r) C.isWideTree 0 := by
          unfold QProg.Asks QProg.AtMost at h3
          cases g : C.isWideTree (.tree mu δ) <;> simp only [g, ite_true, Bool.false_eq_true, ite_false] at h3
          · exact ⟨rfl, h3⟩
          · omega
        rw [Nat.succ_mul] at h4
        have t := good_call (R := R) (ok mu δ hw.1) hb (j := j) (ρ := ρ)
          (F := fun o => realC (H := H) (k o)) (G := fun o => outC (H := H) (g ^ j) (k o))
          (fun o E => real_QF _ E) (fun o => out_nn (w0 j) _) (fun o => out_zero _ _) (a0 j) (x0 j) (y0 j p)
          (fun o R' l => ih o p c j R' ⟨h1 _, h1' _⟩ (h2 _) (hw.2 _) (by omega)) (by omega)
        rw [hh, hβ, hg] at t
        have g0 : 0 ≤ g := by grind
        have s1 := mul_le_l (pi_one_le_mul (w1 j) h0) g0
        have s2 := mul_le_l (mul_le_l (pi_one_le_mul (w1 j) β0) g0) (n0 (j + 1))
        have s3 := mul_nn (n0 (j + 1)) (mul_nn (mul_nn (w0 (j + 1)) β0) (mul_nn (n0 p) e0))
        refine good_up (t.mono ?_ ?_ ?_) (fun E ψ => ?_) fun E ψ => Std.le_of_eq ?_
        · rw [Rat.pow_succ]; push_cast; grind
        · rw [Rat.pow_succ]; push_cast at s2 ⊢; grind
        · rw [Rat.pow_succ] at s3 ⊢; push_cast at s3 ⊢; grind
        · simp only [realC, runC, flat, expect_bind, expect_pure]
          exact link_real hP E mu δ _
        · simp only [outC, runC, hT, expect_bind, expect_pure, expect_mul_left, Rat.pow_succ]; grind

theorem treeA (hP : ParamsOK C.P) (h : Hyp C H B p c qs b K) {η : Rat} (hη : 0 < η) :
    icm (fun E => valG C H (C.treeRealE E) B E) ≤ gammaHidden b b qs * ((1 + η) * (icm (valT C H B) +
      2 * (K * qs * b / 2 ^ 128 : Rat) * (c + qs * b) / 2 ^ C.P.lam) +
      (1 + 1 / η) * (8 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128))) := by
  have n0 : ∀ x : Nat, (0 : Rat) ≤ x := fun _ => Rat.natCast_nonneg
  have k0 : (0 : Rat) < 2 ^ C.P.lam := Rat.pow_pos (by decide)
  have t := main (d := d) (H := H) hP h.b_lt (ρ := c + qs * b) h.ok B p c qs [] h.calls h.tree h.narrow (by simp)
    (fun _ => qinit d) η hη
  have e1 : nn (fun _ : C.Ciph => qinit d) ≤ 1 := expect_le _ fun _ => qn_qinit
  have e0 := MuA.nn_nonneg fun _ : C.Ciph => qinit d
  have gl : (ratio b ^ b) ^ qs ≤ gammaHidden b b qs := by
    have : ∀ j : Nat, (ratio b ^ b) ^ j = ratio b ^ (b * j) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [Rat.pow_succ, ih, Nat.mul_succ, pow_add']
    rw [this]; exact ratio_le h.few
  have g0 : 0 ≤ (ratio b ^ b) ^ qs := Rat.le_trans (by decide) (pi_one_le_pow (pi_one_le_pow (one_le_ratio b) b) qs)
  have v : icm (fun E => outC (H := H) ((ratio b ^ b) ^ qs) B E (qinit d)) = (ratio b ^ b) ^ qs * icm (valT C H B) :=
    expect_mul_left ..
  have v0 : 0 ≤ icm (valT C H B) := expect_nonneg _ fun E => (runC_QF Kb_QF B E).nonneg _
  rw [pot_const, v] at t
  refine Rat.le_trans t ?_
  clear t v
  have i0 : (0 : Rat) ≤ (2 ^ C.P.lam)⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 k0)
  have a0 := mul_nn (mul_nn (mul_nn (mul_nn (n0 qs) (n0 b)) (n0 K)) (n0 (c + qs * b))) i0
  have d0 := mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (mul_nn (n0 qs) (n0 b)) (n0 qs)) (n0 b)) (n0 K)) (n0 p)) i0
  have η1 : 0 ≤ 1 + η := by grind
  have η0 : 0 ≤ 1 + 1 / η := by have := one_div_pos hη; grind
  have a1 := mul_le_l (mul_le_l (mul_le_l e1 a0) η1) g0
  have d1 := mul_le_l (mul_le_l (mul_le_l e1 d0) η0) g0
  have r1 := mul_le_r gl (mul_nn η1 v0)
  have r2 := mul_le_r gl (mul_nn η1 a0)
  have r3 := mul_le_r gl (mul_nn η0 d0)
  rw [show (2 : Rat) ^ (C.P.lam + 128) = 2 ^ C.P.lam * 2 ^ 128 by grind]
  generalize 1 + 1 / η = s at *
  generalize (ratio b ^ b) ^ qs = g at *
  generalize gammaHidden b b qs = γ at *
  simp only [Rat.div_def, Rat.inv_mul_rev] at *
  push_cast at *
  grind

end Faest.QI.Tr
