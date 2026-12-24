import Aggregate.Inner.Proof.TablesBase.Ok
import Aggregate.Inner.Proof.TablesBase.Sound

open Finset

namespace Aggregate.Iop.Inner.Tables

namespace Packed
variable (P : Packed)

noncomputable def seen (r a : ℕ) (e : X) : Bool :=
  same (P.tabs.refX P.tabs.lab P.tabs.repl r 128 a) e

noncomputable def factorOk (x : ℕ) : Bool :=
  P.seen P.rankWE (P.weHi + x) (v 9 5 x) && P.seen P.rankWE (P.weLo / 16 + x) (v 9 4 x) &&
  P.seen 100000 (P.wkHi + x) (v 9 3 x) && P.seen 100000 (P.wkLo / 16 + x) (v 9 2 x) &&
  P.seen 100000 P.r64 (.pow P.tabs.rX 64) && P.seen 100000 P.r128 (.pow P.tabs.rX 128) &&
  P.seen 100000 P.r192 (.pow P.tabs.rX 192)

def Ranges : Prop :=
  P.mult ≤ P.weHi ∧ P.weHi + 2 ^ (P.n / 2) ≤ P.mult + 2 ^ P.lm ∧ P.mult ≤ P.wkHi ∧
  P.wkHi + 2 ^ (P.n / 2) ≤ P.mult + 2 ^ P.lm ∧ P.weLo % 16 = 0 ∧ P.wkLo % 16 = 0 ∧
  P.weLo / 16 + 2 ^ (P.n / 2) ≤ 2 ^ P.le ∧ P.wkLo / 16 + 2 ^ (P.n / 2) ≤ 2 ^ P.le ∧
  (P.mult ≤ P.r64 ∧ P.r64 < P.mult + 2 ^ P.lm) ∧ (P.mult ≤ P.r128 ∧ P.r128 < P.mult + 2 ^ P.lm) ∧
  (P.mult ≤ P.r192 ∧ P.r192 < P.mult + 2 ^ P.lm) ∧ P.rankWE < 100000 ∧
  P.wec + 2 ^ (P.n + 2) ≤ P.wkCell ∧ P.we + 2 ^ (P.n + 2) ≤ 2 ^ P.lr ∧ P.lr ≤ P.le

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

theorem good (hP : P.tabs.Places) (hR : P.Ranges)
    (hf : ∀ x < 2 ^ (P.n / 2), P.factorOk x = true) {ρ : ℕ}
    (h : (P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)) ∨ (P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n)) :
    P.tabs.Good π ρ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ := hR
  have he : 2 ^ P.n = 2 ^ (P.n / 2) * 2 ^ (P.n / 2) := by
    rw [← pow_add, ← two_mul]; exact congrArg _ hP.1
  have e4 : 2 ^ (P.n + 2) = 4 * 2 ^ P.n := by ring
  have hp : 0 < 2 ^ (P.n / 2) := by positivity
  have f := fun x hx => by simpa only [factorOk, Bool.and_eq_true, and_assoc] using hf x hx
  have lo : ∀ y j, y % 16 = 0 → y + 16 * j = 16 * (y / 16 + j) := fun y j h => by omega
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
      rw [if_pos h0, lo _ _ r5] at hx
      exact ⟨rfl, fun g => (row_one g _ hc hx ⟨r1.trans (Nat.le_add_right _ _),
        (Nat.add_lt_add_left q1 _).trans_le r2⟩ (by omega)).trans (congrArg₂ (· * ·)
        (den_eq_of g (both_zero π) (f _ q1).1) (den_eq_of g (both_zero π) (f _ q2).2.1))⟩
    · obtain rfl := Option.some.inj (hL.symm.trans (hl.trans (if_neg h0)))
      rw [if_neg h0] at hx
      have hle : 2 ^ P.lr ≤ 2 ^ P.le := Nat.pow_le_pow_right two_pos r15
      refine ⟨rfl, fun g => (row_one g _ hc hx (by split_ifs <;> assumption) (by omega)).trans ?_⟩
      have p1 : 1792 ≤ P.we := hP.2.2.2.2.2.1
      have p4 : P.one < P.we ∨ P.we + 2 ^ (P.n + 2) ≤ P.one := hP.2.2.2.2.2.2.2.2.1
      have hz : P.tabs.lab (P.we + 4 * ((ρ - P.we) / 4)) = some (10, (ρ - P.we) / 4, 0, P.rankWE) := by
        refine (if_pos (show P.we ≤ _ ∧ _ < P.we + 2 ^ (P.n + 2) by omega)).trans ?_
        change (if (P.we + _ - P.we) % 4 = 0 then some (10, (P.we + _ - P.we) / 4, 0, P.rankWE)
          else _) = _
        rw [Nat.add_sub_cancel_left, if_pos (Nat.mul_mod_right _ _),
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · have n1 : P.we + 4 * ((ρ - P.we) / 4) ≠ P.one := by omega
        have n2 : ¬ (P.we + 4 * ((ρ - P.we) / 4) < 1792 ∨
            2 ^ P.lr ≤ P.we + 4 * ((ρ - P.we) / 4)) := by omega
        rw [Tabs.refX, strict_eq, if_neg (show _ ≠ P.tabs.one from n1),
          if_neg (show ¬ (_ < 1792 ∨ 2 ^ P.tabs.lr ≤ _) from n2), hz]
        exact congrArg _ (if_pos r12)
      · have f0 := f 0 hp
        have h4 : (ρ - P.we) % 4 = 1 ∨ (ρ - P.we) % 4 = 2 ∨ (ρ - P.we) % 4 = 3 := by omega
        rcases h4 with e | e | e <;> change den g (P.tabs.refX _ _ 100000 128 _) =
          den g (.pow P.tabs.rX (64 * ((ρ - P.we) % 4))) <;> rw [e]
        · exact den_eq_of g (both_zero π) f0.2.2.2.2.1
        · exact den_eq_of g (both_zero π) f0.2.2.2.2.2.1
        · exact den_eq_of g (both_zero π) f0.2.2.2.2.2.2
  · have w2 := h.resolve_left w
    have hj : ρ - P.wk < 2 ^ P.n := by omega
    have q1 := Nat.div_lt_of_lt_mul (he ▸ hj)
    have q2 := Nat.mod_lt (ρ - P.wk) hp
    have hc : P.cells ρ = [P.wkCell + (ρ - P.wk)] := (if_neg w).trans (if_pos w2)
    have hx := (show P.cell (P.wkCell + (ρ - P.wk)) = _ from
      (if_neg (by omega)).trans (if_pos (by omega)))
    rw [Nat.add_sub_cancel_left, lo _ _ r6] at hx
    obtain rfl := Option.some.inj (hL.symm.trans
      (show P.tabs.lab ρ = _ from (if_neg w).trans (if_pos w2)))
    exact ⟨rfl, fun g => (row_one g _ hc hx ⟨r3.trans (Nat.le_add_right _ _),
      (Nat.add_lt_add_left q1 _).trans_le r4⟩ (by omega)).trans (congrArg₂ (· * ·)
      (den_eq_of g (both_zero π) (f _ q1).2.2.1) (den_eq_of g (both_zero π) (f _ q2).2.2.2.1))⟩

noncomputable def rest (P : Packed) (ρ : ℕ) : Bool :=
  if (P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)) ∨ (P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n) then true
  else P.tabs.test ρ

theorem cells_all (hN : P.Numbers) (h : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rowCells ρ = true)
    (ρ : ℕ) : P.rowCells ρ = true := by
  obtain ⟨-, -, -, ⟨-, d2, d3, -⟩, -⟩ := hN
  by_cases q : P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr
  · exact h ρ q.1 q.2
  · rw [rowCells, cells]
    split_ifs <;> simp <;> omega

theorem cell_all (hN : P.Numbers) (hP : P.tabs.Places) (hR : P.Ranges)
    (h : ∀ c, P.c0 ≤ c → c < P.c0 + P.nc → P.cellOk c = true) (c : ℕ) : P.cellOk c = true := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, -, -, r14, r15⟩ := hR
  have m : P.mult + 2 ^ P.lm ≤ 2 ^ P.lr := hN.2.1.2.2.2.2.1.2
  have he : 2 ^ P.n = 2 ^ (P.n / 2) * 2 ^ (P.n / 2) := by
    rw [← pow_add, ← two_mul]; exact congrArg _ hP.1
  have e4 : 2 ^ (P.n + 2) = 4 * 2 ^ P.n := by ring
  have e6 : 2 ^ (P.le + 6) = 64 * 2 ^ P.le := by ring
  have hle : 2 ^ P.lr ≤ 2 ^ P.le := Nat.pow_le_pow_right two_pos r15
  have hp : 0 < 2 ^ (P.n / 2) := by positivity
  by_cases q : P.c0 ≤ c ∧ c < P.c0 + P.nc
  · exact h c q.1 q.2
  · rw [cellOk, cell]
    by_cases w : P.wec ≤ c ∧ c < P.wec + 2 ^ (P.n + 2)
    · have q1 := Nat.div_lt_of_lt_mul (he ▸ (show (c - P.wec) / 4 < 2 ^ P.n by omega))
      have q2 := Nat.mod_lt ((c - P.wec) / 4) hp
      rw [if_pos w]
      simp only
      generalize (c - P.wec) / 4 / 2 ^ (P.n / 2) = x at q1 ⊢
      split_ifs <;> exact decide_eq_true (by omega)
    · rw [if_neg w]
      split_ifs with w2
      · have q1 := Nat.div_lt_of_lt_mul (he ▸ (show c - P.wkCell < 2 ^ P.n by omega))
        have q2 := Nat.mod_lt (c - P.wkCell) hp
        generalize (c - P.wkCell) / 2 ^ (P.n / 2) = x at q1 ⊢
        exact decide_eq_true (by omega)
      · rfl

theorem good_all (hP : P.tabs.Places) (hR : P.Ranges) (hf : allFrom P.factorOk (P.n / 2) 0 = true)
    (ht : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rest ρ = true)
    (hk : P.r0 ≤ P.ck ∧ P.ck + 4 ≤ P.r0 + P.nr) (π : Fin 2) (ρ : ℕ) : P.tabs.Good π ρ := by
  by_cases w : (P.we ≤ ρ ∧ ρ < P.we + 2 ^ (P.n + 2)) ∨ (P.wk ≤ ρ ∧ ρ < P.wk + 2 ^ P.n)
  · exact good hP hR (fun x h => allFrom_spec hf x (Nat.zero_le _) (by omega)) w
  · by_cases q : P.r0 ≤ ρ ∧ ρ < P.r0 + P.nr
    · exact Tabs.good_of ((if_neg w).symm.trans (ht ρ q.1 q.2))
    · intro L hL
      have : P.tabs.lab ρ = none := (if_neg fun c => w (Or.inl c)).trans
        ((if_neg fun c => w (Or.inr c)).trans ((if_neg (show ¬ (P.ck ≤ ρ ∧ ρ < P.ck + 4) by
          omega)).trans (if_neg q)))
      exact absurd (this.symm.trans hL) (by simp)

theorem ok_means (hN : P.Numbers) (hP : P.tabs.Places) (hR : P.Ranges)
    (hr : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rowCells ρ = true)
    (hc : ∀ c, P.c0 ≤ c → c < P.c0 + P.nc → P.cellOk c = true)
    (hp : allFrom P.placeOk 9 0 = true) (hf : allFrom P.factorOk (P.n / 2) 0 = true)
    (ht : ∀ ρ, P.r0 ≤ ρ → ρ < P.r0 + P.nr → P.rest ρ = true)
    (hk : P.r0 ≤ P.ck ∧ P.ck + 4 ≤ P.r0 + P.nr) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (h1 : β 0 = 1) {s : ℕ} (l : Decode.InnerStmt)
    (hs : s < 2 ^ (P.n + 1)) (hb : l.bm ⊆ range (2 ^ P.n)) :
    (P.tabs.rm β l.bm s).Ok ∧ (s ≤ 2 ^ P.n → (P.tabs.rm β l.bm s).Means l P.nq) := by
  have hM := ok hN (fun ρ _ => cells_all hN hr ρ) (fun c _ => cell_all hN hP hR hc c)
    (fun i h => allFrom_spec hp i (Nat.zero_le _) (by omega)) β hs hb
  exact ⟨hM, fun hs' => Tabs.means hM h1 hP hs' (fun π ρ _ => good_all hP hR hf ht hk π ρ) l⟩

end Packed

end Aggregate.Iop.Inner.Tables
