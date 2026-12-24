import Aggregate.Kernel.Proof.Tables
open Aggregate.Iop.Inner.Tables

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Stack Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot.Each

theorem under_eq (n : ℕ) (g : ℕ → ℕ) (o : Option ℕ) :
    under (2 ^ n) g o = ((o.filter (· < 2 ^ n)).toList).map g := by
  cases o with
  | none => rfl
  | some a =>
    show cond (Nat.ble (2 ^ n) a) [] [g a] = _
    by_cases h : a < 2 ^ n
    · have : Nat.ble (2 ^ n) a = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
      simp [this, h, Option.filter]
    · simp [Nat.ble_eq_true_of_le (not_lt.1 h), h, Option.filter]

variable (T : Tabs) {R j h r : ℕ} (hj : j < 4) (hh : h < 2) (hr : r < 16)
include hj hh hr

theorem cuts : (4 * (32 * R + 16 * h + r) + j) % 4 = j ∧
    (4 * (32 * R + 16 * h + r) + j) / 4 = 32 * R + 16 * h + r ∧
    (let ρ := (32 * R + 16 * h + r) % 16 + 16 * j + 64 * ((32 * R + 16 * h + r) / 16);
      ρ / 64 % 2 = h ∧ ρ / 128 = R ∧ ρ % 64 = r + 16 * j) ∧
    (32 * R + 16 * h + r) % 16 + 16 * j + 64 * ((32 * R + 16 * h + r) / 32) = r + 16 * j + 64 * R ∧
    (32 * R + 16 * h + r).testBit 4 = decide (h = 1) := by
  refine ⟨by omega, by omega, ⟨by omega, by omega, by omega⟩, by omega, ?_⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide]; omega

omit hj hh hr

theorem eqT_eq : ∀ {a b}, eqT a b = true → a = b
  | .rot .., .rot .., h | .spread .., .spread .., h => by
    simp only [eqT, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1.1, BitVec.eq_of_toNat_eq h.1.2, h.2]
  | .rot .., .spread .., h | .spread .., .rot .., h => nomatch h

theorem eqTs_eq : ∀ {a b}, eqTs a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [eqTs, Bool.and_eq_true] at h
    rw [eqT_eq h.1, eqTs_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => nomatch h

def Same (c : CCirc) (e : ℕ → ℕ → WordExpr) (n : ℕ) : Prop := ∀ R < n, ∀ h < 2, exprAt c h R = e h R

theorem eqE_eq {a b : WordExpr} (h : eqE a b = true) : a = b := by
  simp only [eqE, Bool.and_eq_true, Nat.beq_eq] at h
  cases a; cases b
  exact congrArg₂ _ (eqTs_eq h.1) (BitVec.eq_of_toNat_eq h.2)

theorem walkE_at {e} {l : List GenRow} : ∀ {n g}, walkE e n g (l.drop g) = true →
    ∀ i, g ≤ i → i < g + n → ∀ k < 8, rowExpr l[i]? k = e 0 (8 * i + k)
  | 0, _, _, _, h1, h2, _, _ => by omega
  | n + 1, g, h, i, h1, h2, k, hk => by
    simp only [walkE, lit_at, Bool.cond_eq_ite, Bool.if_false_right, Bool.and_eq_true, decide_eq_true_eq,
      List.tail_drop, List.head?_drop] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | c
    · exact eqE_eq (below_lt h.1 k hk)
    · exact walkE_at h.2 i c (by omega) k hk

theorem same_of {c e} (u : unitsE c e = true)
    (g : ∀ i < 1024, ∀ k < 8, rowExpr c.genRows[i]? k = e 0 (8 * i + k)) : Same c e 8192 := by
  intro R hR h hh
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · have := g (R / 8) (by omega) (R % 8) (by omega)
    rw [Nat.div_add_mod] at this
    rw [← this, exprAt, if_neg (by decide)]
    cases c.genRows[R / 8]? <;> rfl
  · exact eqE_eq (below_lt u R hR)

theorem remap_twice (c : CCirc) (f : ℕ × ℕ → BitVec 64 → BitVec 64) (hf : ∀ p k, f p (f p k) = f p k) :
    remap (remap c f id) f id = remap c f id := by
  simp [remap, List.mapIdx_mapIdx, Function.comp_def, hf]

theorem kc_eq : kcCirc = eachCirc := remap_twice _ _ fun p k => by split_ifs <;> rfl

theorem gives8 {x} (hx : Same eachCirc x 8192) : (plan8 x).Gives (want T 8) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, ⟨c, d, e⟩, -⟩ := cuts (R := R) hj hh hr
  simp only [want, a, b, c, d, e, if_true, plan8, lit_at, Nat.add_eq, Nat.mul_eq]
  rw [hx R hR h hh]
  generalize (x h R).terms = l
  cases l <;> rfl

theorem gives9 {x} (hx : Same eachCirc x 8192) : (plan9 x).Gives (want T 9) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, ⟨c, d, e⟩, -⟩ := cuts (R := R) hj hh hr
  simp only [want, a, b, c, d, e, if_true, plan9, lit_at, Nat.add_eq, Nat.mul_eq,
    show ¬ 9 = 8 by decide, if_false, BitVec.getLsbD]
  rw [kc_eq, hx R hR h hh]
  generalize (x h R).konst.toNat = k
  cases k with
  | zero => simp
  | succ k => exact (Bool.cond_eq_ite _ _ _).symm

theorem gives13 : plan13.Gives (want T 13) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, -, c, d⟩ := cuts (R := R) hj hh hr
  have u := under_eq 9 id (omegaAt (r + 16 * j + 64 * R))
  simp only [want, a, b, c, d, if_true, plan13, lit_at, Nat.add_eq, Nat.mul_eq, show ¬ 13 = 8 by decide,
    show ¬ 13 = 9 by decide, show ¬ 13 = 10 by decide, if_false, Bool.cond_eq_ite, Nat.beq_eq,
    decide_eq_true_eq]
  rw [List.map_id] at u
  by_cases h1 : h = 1
  · simp [h1]
  · rw [if_neg h1, if_pos (show h = 0 by omega)]
    simp only [Nat.ble_eq]
    split_ifs <;> first | rfl | omega | exact u.symm

theorem givesCell {ty B : ℕ} {slot : Cell → ℕ → Option ℕ} {g : ℕ → ℕ}
    (hs : ∀ r, slot (.scal []) r = none)
    (c : ty = 11 ∧ slot = T.beta ∧ B = T.lm + Nat.clog 2 (2 ^ (T.lr - T.lm + 1) + 8) ∧ g = move11 T.lm ∨
      ty = 12 ∧ slot = Tabs.alpha ∧ B = 3 + T.le + 2 + 1 ∧ g = id) :
    (planCell T.cell slot (2 ^ T.lc) (2 ^ B) g).Gives (want T ty) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, -, e, d⟩ := cuts (R := R) hj hh hr
  have e1 : (r + 16 * j + 64 * R) / 16 = j + 4 * R := by omega
  have e2 : (r + 16 * j + 64 * R) % 16 = r := by omega
  have t : ¬ ty = 8 ∧ ¬ ty = 9 ∧ ¬ ty = 10 ∧ ¬ ty = 13 := by omega
  simp only [want, a, b, e, d, e1, e2, planCell, lit_at, Nat.add_eq, Nat.mul_eq, t.1, t.2.1, t.2.2.1,
    t.2.2.2, if_false, decide_eq_true_eq, under_eq]
  by_cases h1 : h = 1
  · subst h1; rfl
  obtain rfl : h = 0 := by omega
  rw [if_neg h1, show Nat.beq 0 0 = true from rfl, cond_true]
  have p : 2 ^ (T.lc + 4) = 16 * 2 ^ T.lc := by rw [pow_add]; omega
  by_cases hc : 2 ^ T.lc ≤ j + 4 * R
  · rw [Nat.ble_eq_true_of_le hc, if_pos (Or.inl (by omega))]; rfl
  have nb : Nat.ble (2 ^ T.lc) (j + 4 * R) = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact hc
  have lt : j + 4 * R < 2 ^ T.lc := not_le.1 hc
  have m := Nat.mul_le_mul_left (2 ^ T.lc) (show r ≤ 15 by omega)
  have k1 : (j + 4 * R + 2 ^ T.lc * r) % 2 ^ T.lc = j + 4 * R := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have k2 : (j + 4 * R + 2 ^ T.lc * r) / 2 ^ T.lc = r := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
  rw [nb, cond_false, if_neg (by omega), k1, k2, show (16 * (j + 4 * R) + r) / 16 = j + 4 * R by omega,
    show (16 * (j + 4 * R) + r) % 16 = r by omega]
  have fin : ∀ z : Cell, ((slot z r).filter (· < 2 ^ B)).toList.map g =
      cond (noSlot z) [] (((slot z r).filter (· < 2 ^ B)).toList.map g) := fun z => by
    rcases z with _ | _ | _
    · rfl
    · rw [hs]; rfl
    · rfl
  rw [← fin]
  rcases c with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_pos rfl]; rfl
  · rw [if_neg (by decide), List.map_id]

theorem gives10 {lens : ℕ} (h4 : 4 ≤ T.lmc) (hl : lensOk T.cells T.mc T.lmc lens = true) :
    (plan10 T.cells T.mc T.lmc (2 ^ T.lc) lens).Gives (want T 10) := by
  intro R hR j hj h hh r hr
  obtain ⟨a, b, -⟩ := cuts (R := R) hj hh hr
  obtain ⟨n, hn⟩ : ∃ n, T.lmc = n + 4 := ⟨T.lmc - 4, by omega⟩
  have dv : ∀ a b : ℕ, a.div b = a / b := fun _ _ => rfl
  have md : ∀ a b : ℕ, a.mod b = a % b := fun _ _ => rfl
  simp only [want, a, b, plan10, lit_at, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.sub_eq, dv, md, if_true,
    show ¬ 10 = 8 by decide, show ¬ 10 = 9 by decide, if_false, under_eq, hn, Nat.add_sub_cancel,
    Nat.succ_eq_add_one]
  by_cases j0 : j = 0
  swap
  · have : Nat.beq j 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact j0
    rw [this, if_neg fun c => j0 c.1]; rfl
  subst j0
  rw [show Nat.beq 0 0 = true from rfl, cond_true]
  have p1 : 2 ^ (n + 4 + 5) = 16 * 2 ^ (n + 4 + 1) := by ring
  by_cases hu : 2 ^ (n + 4 + 1) ≤ 2 * R + h
  · rw [Nat.ble_eq_true_of_le hu, if_neg fun c => by omega]; rfl
  have nb : Nat.ble (2 ^ (n + 4 + 1)) (2 * R + h) = false := by
    rw [← Bool.not_eq_true, Nat.ble_eq]; exact hu
  have p2 : 2 ^ (n + 4) = 16 * 2 ^ n := by ring
  have k32 : (32 * R + 16 * h + r) / 2 ^ (n + 4) < 32 :=
    Nat.div_lt_of_lt_mul (by rw [show 2 ^ (n + 4) * 32 = 2 ^ (n + 4 + 5) by ring]; omega)
  have q1 : (32 * R + 16 * h + r) / 2 ^ (n + 4) = (2 * R + h) / 2 ^ n := by
    rw [p2, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have q2 : (32 * R + 16 * h + r) % 2 ^ (n + 4) / 16 = (2 * R + h) % 2 ^ n := by
    rw [p2, Nat.mod_mul_right_div_self]; congr 1; omega
  have len := below_lt hl ((32 * R + 16 * h + r) % 2 ^ (n + 4)) (by rw [hn]; exact Nat.mod_lt _ (by positivity))
  simp only [lit_at, Nat.add_eq, Nat.ble_eq, dv, q2] at len
  rw [nb, cond_false, if_pos ⟨rfl, by omega⟩, ← q1]
  generalize (32 * R + 16 * h + r) / 2 ^ (n + 4) = k at *
  generalize (32 * R + 16 * h + r) % 2 ^ (n + 4) = i at *
  rw [show (32 * (T.mc + i) + k) / 32 = T.mc + i by omega, show (32 * (T.mc + i) + k) % 32 = k by omega]
  cases e : Nat.ble (lenAt lens ((2 * R + h) % 2 ^ n)) k with
  | false => rfl
  | true => rw [List.getElem?_eq_none (len.trans (Nat.le_of_ble_eq_true e))]; rfl

end Aggregate.Iop.Fidelity.Kernel
