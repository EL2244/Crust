import Aggregate.Unregistered.Proof.Inner.PinOk
import Aggregate.Unregistered.Proof.Inner.PinSound

open Finset

namespace Aggregate.Iop.Inner.Any.Pin

open Aggregate.Iop.Inner.Tables
open Aggregate.Iop.Inner.Tables.Tabs (ch)

namespace Packed
variable (P : Packed)

noncomputable def seen (r a : ℕ) (e : X) : Bool :=
  same (P.tabs.refX P.tabs.lab P.tabs.repl r 128 a) e

def InMult (a : ℕ) : Prop := P.mult ≤ a ∧ a < P.mult + 2 ^ P.lm

instance (a : ℕ) : Decidable (P.InMult a) := by unfold InMult; infer_instance

noncomputable def factorOk (x : ℕ) : Bool :=
  P.seen P.rankWE (P.fac 0 x) (v 9 5 x) && P.seen P.rankWE (P.fac 1 x) (v 9 4 x) &&
  P.seen 100000 (P.fac 2 x) (v 9 3 x) && P.seen 100000 (P.fac 3 x) (v 9 2 x) &&
  decide (P.InMult (P.fac 0 x) ∧ P.fac 1 x < 2 ^ P.lr ∧ P.InMult (P.fac 2 x) ∧ P.fac 3 x < 2 ^ P.lr)

noncomputable def powerOk (k : ℕ) : Bool :=
  P.seen 100000 P.r64 (.pow P.tabs.rX 64) && P.seen 100000 P.r128 (.pow P.tabs.rX 128) &&
  P.seen 100000 P.r192 (.pow P.tabs.rX 192) && P.seen 100000 P.zero (.num 0) &&
  (6 ≤ k || P.seen 100000 (P.wRow k) (.pow (ch 0) k) && decide (P.InMult (P.wRow k)))

def Ranges : Prop :=
  P.InMult P.r64 ∧ P.InMult P.r128 ∧ P.InMult P.r192 ∧ P.InMult P.one ∧ P.zero < 2 ^ P.lr ∧ P.rankWE < 100000 ∧
  (P.wec + 2 ^ (P.n + 2) ≤ P.wkc ∨ P.wkc + 2 ^ P.n ≤ P.wec) ∧
  (P.wac + 2 ^ (P.n + 3) ≤ P.wec ∨ P.wec + 2 ^ (P.n + 2) ≤ P.wac) ∧
  (P.wac + 2 ^ (P.n + 3) ≤ P.wkc ∨ P.wkc + 2 ^ P.n ≤ P.wac) ∧ P.we + 2 ^ (P.n + 2) ≤ 2 ^ P.lr ∧ P.lr ≤ P.le

instance : Decidable P.Ranges := by unfold Ranges; infer_instance

variable {P} {π : Fin 2}

theorem row_one (g : ℕ → F π) (ref : ℕ → X) {ρ c a e : ℕ} (h1 : P.cells ρ = [c])
    (h2 : P.cell c = .prod a (16 * e) 1) (h3 : P.mult ≤ a ∧ a < P.mult + 2 ^ P.lm)
    (h4 : e < 2 ^ P.le) : den g (P.tabs.rowX ref ρ) = den g (ref a) * den g (ref e) := by
  have e1 : P.tabs.cells ρ = [c] := h1
  have e2 : P.tabs.cell c = .prod a (16 * e) 1 := h2
  rw [Tabs.rowX, e1, if_pos (by simp), sumL, sumL, Tabs.cellX, strict_eq, e2]
  simp only [strict_eq]
  rw [if_pos (show P.tabs.mult ≤ a ∧ a < P.tabs.mult + 2 ^ P.tabs.lm from h3), Tabs.src, strict_eq,
    strict_eq, if_pos ⟨rfl, Nat.mul_mod_right _ _,
      Nat.mul_lt_mul_of_pos_left (show e < 2 ^ P.tabs.le from h4) (by norm_num)⟩,
    Nat.mul_div_cancel_left _ (by norm_num)]
  simp [den]

theorem factor_spec {x : ℕ} (h : P.factorOk x = true) :
    (P.seen P.rankWE (P.fac 0 x) (v 9 5 x) = true ∧ P.seen P.rankWE (P.fac 1 x) (v 9 4 x) = true ∧
      P.seen 100000 (P.fac 2 x) (v 9 3 x) = true ∧ P.seen 100000 (P.fac 3 x) (v 9 2 x) = true) ∧
    P.InMult (P.fac 0 x) ∧ P.fac 1 x < 2 ^ P.lr ∧ P.InMult (P.fac 2 x) ∧ P.fac 3 x < 2 ^ P.lr := by
  simp only [factorOk, Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, of_decide_eq_true h.2⟩

theorem power_spec {k : ℕ} (hk : k < 6) (h : P.powerOk k = true) :
    (P.seen 100000 P.r64 (.pow P.tabs.rX 64) = true ∧ P.seen 100000 P.r128 (.pow P.tabs.rX 128) = true ∧
      P.seen 100000 P.r192 (.pow P.tabs.rX 192) = true ∧ P.seen 100000 P.zero (.num 0) = true) ∧
    P.seen 100000 (P.wRow k) (.pow (ch 0) k) = true ∧ P.InMult (P.wRow k) := by
  simp only [powerOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩, h.2.resolve_left (by omega)⟩

theorem ref_we (hP : P.tabs.Places) (hR : P.Ranges) {j : ℕ} (hj : j < 2 ^ P.n) :
    P.tabs.refX P.tabs.lab P.tabs.repl 100000 128 (P.we + 4 * j) = v 10 j 0 := by
  have e4 : 2 ^ (P.n + 2) = 4 * 2 ^ P.n := by ring
  have r14 := hR.2.2.2.2.2.2.2.2.2.1
  have p1 : 3328 ≤ P.we := hP.2.2.2.2.2.1
  have p4 : P.one < P.we ∨ P.we + 2 ^ (P.n + 2) ≤ P.one := hP.2.2.2.2.2.2.2.2.1
  have hz : P.tabs.lab (P.we + 4 * j) = some (10, j, 0, P.rankWE) := by
    refine (if_pos (show P.we ≤ _ ∧ _ < P.we + 2 ^ (P.n + 2) by omega)).trans ?_
    change (if (P.we + _ - P.we) % 4 = 0 then some (10, (P.we + _ - P.we) / 4, 0, P.rankWE)
      else _) = _
    rw [Nat.add_sub_cancel_left, if_pos (Nat.mul_mod_right _ _),
      Nat.mul_div_cancel_left _ (by norm_num)]
  have n1 : P.we + 4 * j ≠ P.one := by omega
  have n2 : ¬ (P.we + 4 * j < 3328 ∨ 2 ^ P.lr ≤ P.we + 4 * j) := by omega
  rw [Tabs.refX, strict_eq, if_neg (show _ ≠ P.tabs.one from n1),
    if_neg (show ¬ (_ < 3328 ∨ 2 ^ P.tabs.lr ≤ _) from n2), hz]
  exact if_pos hR.2.2.2.2.2.1

def Wide (P : Packed) (ρ : ℕ) : Prop := (P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)) ∨ (P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n) ∨
  (P.wa ≤ ρ ∧ ρ < P.wa + 2 ^ (P.n + 3))

instance (ρ : ℕ) : Decidable (P.Wide ρ) := by unfold Wide; infer_instance

theorem good (hP : P.tabs.Places) (hR : P.Ranges)
    (hf : ∀ x < 2 ^ (P.n / 2), P.factorOk x = true) (hw : ∀ k < 6, P.powerOk k = true) {ρ : ℕ}
    (h : P.Wide ρ) : P.tabs.Good π ρ := by
  obtain ⟨r9, r10, r11, r1, r2, r12, r13, r3, r4, r14, r15⟩ := id hR
  have he : 2 ^ P.n = 2 ^ (P.n / 2) * 2 ^ (P.n / 2) := by
    rw [← pow_add, ← two_mul]; exact congrArg _ hP.1
  have e4 : 2 ^ (P.n + 2) = 4 * 2 ^ P.n := by ring
  have e8 : 2 ^ (P.n + 3) = 8 * 2 ^ P.n := by ring
  have hp : 0 < 2 ^ (P.n / 2) := by positivity
  have hle : 2 ^ P.lr ≤ 2 ^ P.le := Nat.pow_le_pow_right two_pos r15
  have f := fun x hx => factor_spec (hf x hx)
  have f0 := (power_spec (by norm_num) (hw 0 (by norm_num))).1
  intro L hL
  by_cases w : P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)
  · have hj : (ρ - P.we) / 4 < 2 ^ P.n := by omega
    have q1 := Nat.div_lt_of_lt_mul (he ▸ hj)
    have q2 := Nat.mod_lt ((ρ - P.we) / 4) hp
    have hc : P.cells ρ = [P.wec + (ρ - P.we)] := if_pos w
    have hx := (show P.cell (P.wec + (ρ - P.we)) = _ from if_pos (by omega))
    simp only [Nat.add_sub_cancel_left] at hx
    have hl := (show P.tabs.lab ρ = _ from if_pos w)
    by_cases h0 : (ρ - P.we) % 4 = 0
    · obtain rfl := Option.some.inj (hL.symm.trans (hl.trans (if_pos h0)))
      rw [if_pos h0] at hx
      exact ⟨rfl, fun g => (row_one g _ hc hx (f _ q1).2.1 ((f _ q2).2.2.1.trans_le hle)).trans
        (congrArg₂ (· * ·) (den_eq_of g (both_zero π) (f _ q1).1.1) (den_eq_of g (both_zero π) (f _ q2).1.2.1))⟩
    · obtain rfl := Option.some.inj (hL.symm.trans (hl.trans (if_neg h0)))
      rw [if_neg h0] at hx
      refine ⟨rfl, fun g => (row_one g _ hc hx (by split_ifs <;> assumption) (by omega)).trans ?_⟩
      rw [mul_comm]
      refine congrArg₂ (· * ·) (congrArg _ (ref_we hP hR hj)) ?_
      have h4 : (ρ - P.we) % 4 = 1 ∨ (ρ - P.we) % 4 = 2 ∨ (ρ - P.we) % 4 = 3 := by omega
      rcases h4 with e | e | e <;> change den g (P.tabs.refX _ _ 100000 128 _) =
        den g (.pow P.tabs.rX (64 * ((ρ - P.we) % 4))) <;> rw [e]
      · exact den_eq_of g (both_zero π) f0.1
      · exact den_eq_of g (both_zero π) f0.2.1
      · exact den_eq_of g (both_zero π) f0.2.2.1
  · by_cases w2 : P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n
    · have hj : ρ - P.wk < 2 ^ P.n := by omega
      have q1 := Nat.div_lt_of_lt_mul (he ▸ hj)
      have q2 := Nat.mod_lt (ρ - P.wk) hp
      have hc : P.cells ρ = [P.wkc + (ρ - P.wk)] := (if_neg w).trans (if_pos w2)
      have hx := (show P.cell (P.wkc + (ρ - P.wk)) = _ from
        (if_neg (by omega)).trans (if_pos (by omega)))
      rw [Nat.add_sub_cancel_left] at hx
      obtain rfl := Option.some.inj (hL.symm.trans
        (show P.tabs.lab ρ = _ from (if_neg w).trans (if_pos w2)))
      exact ⟨rfl, fun g => (row_one g _ hc hx (f _ q1).2.2.2.1 ((f _ q2).2.2.2.2.trans_le hle)).trans
        (congrArg₂ (· * ·) (den_eq_of g (both_zero π) (f _ q1).1.2.2.1)
          (den_eq_of g (both_zero π) (f _ q2).1.2.2.2))⟩
    · have w3 := (h.resolve_left w).resolve_left w2
      have hj : (ρ - P.wa) / 8 < 2 ^ P.n := by omega
      have hc : P.cells ρ = [P.wac + (ρ - P.wa)] := (if_neg w).trans ((if_neg w2).trans (if_pos w3))
      have hx := (show P.cell (P.wac + (ρ - P.wa)) = _ from
        (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos (by omega))))
      rw [Nat.add_sub_cancel_left] at hx
      obtain rfl := Option.some.inj (hL.symm.trans
        (show P.tabs.lab ρ = _ from (if_neg w).trans ((if_neg w2).trans (if_pos w3))))
      refine ⟨rfl, fun g => ?_⟩
      change _ = den g (if 16 ≤ (ρ - P.wa) / 8 ∧ (ρ - P.wa) % 8 < 6 then _ else _)
      split_ifs at hx ⊢ with c
      · have k := power_spec c.2 (hw _ c.2)
        exact (row_one g _ hc hx k.2.2 (by omega)).trans
          (congrArg₂ (· * ·) (den_eq_of g (both_zero π) k.2.1) (congrArg _ (ref_we hP hR hj)))
      · refine (row_one g _ hc hx r1 (by omega)).trans ?_
        have z : den g (P.tabs.refX P.tabs.lab P.tabs.repl 100000 128 P.zero) = 0 :=
          (den_eq_of g (both_zero π) f0.2.2.2).trans Int.cast_zero
        exact (mul_eq_zero_of_right _ z).trans Int.cast_zero.symm

noncomputable def rest (P : Packed) (ρ : ℕ) : Bool :=
  if P.Wide ρ then true else P.tabs.test ρ

theorem cells_all (hN : P.Numbers) (h : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rowCells ρ = true)
    (ρ : ℕ) : P.rowCells ρ = true := by
  obtain ⟨-, -, -, ⟨-, d2, -, d3, -, d4, -⟩, -⟩ := hN
  by_cases q : P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr
  · exact h ρ q.1 q.2
  · rw [rowCells, cells]
    split_ifs <;> simp <;> omega

theorem cell_all (hN : P.Numbers) (hP : P.tabs.Places) (hR : P.Ranges)
    (hf : ∀ x < 2 ^ (P.n / 2), P.factorOk x = true) (hw : ∀ k < 6, P.powerOk k = true)
    (h : ∀ c, P.c0 ≤ c → c < P.c0 + P.nc → P.cellOk c = true) (c : ℕ) : P.cellOk c = true := by
  obtain ⟨r9, r10, r11, r1, r2, -, -, -, -, r14, r15⟩ := hR
  have m : P.mult + 2 ^ P.lm ≤ 2 ^ P.lr := hN.2.1.2.2.2.2.2.1.2
  have he : 2 ^ P.n = 2 ^ (P.n / 2) * 2 ^ (P.n / 2) := by
    rw [← pow_add, ← two_mul]; exact congrArg _ hP.1
  have e4 : 2 ^ (P.n + 2) = 4 * 2 ^ P.n := by ring
  have e8 : 2 ^ (P.n + 3) = 8 * 2 ^ P.n := by ring
  have e6 : 2 ^ (P.le + 6) = 64 * 2 ^ P.le := by ring
  have hle : 2 ^ P.lr ≤ 2 ^ P.le := Nat.pow_le_pow_right two_pos r15
  have hp : 0 < 2 ^ (P.n / 2) := by positivity
  have one : ∀ a e, P.InMult a → e < 2 ^ P.lr →
      decide (a < 2 ^ P.lr ∧ a - P.mult < 2 ^ P.lm ∧ 16 * e + 1 * 8 < 2 ^ (P.le + 6)) = true :=
    fun a e ha he => decide_eq_true (by unfold InMult at ha; omega)
  by_cases q : P.c0 ≤ c ∧ c < P.c0 + P.nc
  · exact h c q.1 q.2
  · rw [cellOk, cell]
    by_cases w : P.wec ≤ c ∧ c < P.wec + 2 ^ (P.n + 2)
    · have q1 := Nat.div_lt_of_lt_mul (he ▸ (show (c - P.wec) / 4 < 2 ^ P.n by omega))
      have q2 := Nat.mod_lt ((c - P.wec) / 4) hp
      rw [if_pos w]
      simp only
      by_cases h0 : (c - P.wec) % 4 = 0
      · rw [if_pos h0]
        exact one _ _ (factor_spec (hf _ q1)).2.1 (factor_spec (hf _ q2)).2.2.1
      · rw [if_neg h0]
        exact one _ _ (by split_ifs <;> assumption) (by omega)
    · rw [if_neg w]
      split_ifs with w2 w3 w4
      · have q1 := Nat.div_lt_of_lt_mul (he ▸ (show c - P.wkc < 2 ^ P.n by omega))
        have q2 := Nat.mod_lt (c - P.wkc) hp
        exact one _ _ (factor_spec (hf _ q1)).2.2.2.1 (factor_spec (hf _ q2)).2.2.2.2
      · exact one _ _ (power_spec w4.2 (hw _ w4.2)).2.2 (by omega)
      · exact one _ _ r1 r2
      · rfl

theorem good_all (hP : P.tabs.Places) (hR : P.Ranges) (hf : ∀ x < 2 ^ (P.n / 2), P.factorOk x = true)
    (hw : ∀ k < 6, P.powerOk k = true) (ht : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rest ρ = true)
    (hk : P.r0 ≤ P.ck ∧ P.ck + 4 ≤ P.r0 + P.nr) (π : Fin 2) (ρ : ℕ) : P.tabs.Good π ρ := by
  by_cases w : P.Wide ρ
  · exact good hP hR hf hw w
  · by_cases q : P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr
    · exact Tabs.good_of ((if_neg w).symm.trans (ht ρ q.1 q.2))
    · intro L hL
      have : P.tabs.lab ρ = none := (if_neg fun c => w (Or.inl c)).trans
        ((if_neg fun c => w (Or.inr (Or.inl c))).trans ((if_neg fun c => w (Or.inr (Or.inr c))).trans
          ((if_neg (show ¬ (P.ck ≤ ρ ∧ ρ < P.ck + 4) by omega)).trans (if_neg q))))
      exact absurd (this.symm.trans hL) (by simp)

end Packed

end Aggregate.Iop.Inner.Any.Pin
