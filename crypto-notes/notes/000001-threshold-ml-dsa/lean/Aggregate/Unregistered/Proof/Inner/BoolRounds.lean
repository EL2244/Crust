import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Unregistered.Statement.Inner.BoolDefs

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Unregistered (blockCirc sigCirc)
open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.Any.BoolK

variable {E : Type} [Field E]

def colExt (f : ℕ → ℕ → E) (p : ℕ → E) : E :=
  ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 17), eqv 17 p j * eqv 6 (drop 17 p) b * f j b

theorem colExt_eq (f : ℕ → ℕ → E) (p : ℕ → E) :
    colExt f p = ∑ y ∈ range (2 ^ 23), eqv 23 p y * f (y % 2 ^ 17) (y / 2 ^ 17) := by
  rw [show (23 : ℕ) = 17 + 6 from rfl, sum_eqv_add]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show (2 ^ 17 * b + j) % 2 ^ 17 = j by omega, show (2 ^ 17 * b + j) / 2 ^ 17 = b by omega]
  rfl

theorem aff_colExt (f : ℕ → ℕ → E) : AffOn (Set.Iio 23) (colExt f) := by
  rw [show colExt f = _ from funext (colExt_eq f)]; exact aff_ext1 23 _

theorem colExt_bits [CharP E 2] (f : ℕ → ℕ → E) {b j : ℕ} (hb : b < 2 ^ 6) (hj : j < 2 ^ 17) :
    colExt f (bitsOf (2 ^ 17 * b + j)) = f j b := by
  rw [colExt_eq, sum_eqv_bits (by omega),
    show (2 ^ 17 * b + j) % 2 ^ 17 = j by omega, show (2 ^ 17 * b + j) / 2 ^ 17 = b by omega]

theorem sum_top (m : ℕ) (q F : ℕ → E) : ∑ u ∈ range (2 ^ (m + 1)), eqv (m + 1) q u * F u =
    (1 + q m) * ∑ u ∈ range (2 ^ m), eqv m q u * F u + q m * ∑ u ∈ range (2 ^ m), eqv m q u * F (2 ^ m + u) := by
  rw [sum_pow_succ, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [eqv_low (mem_range.1 hu), eqv_high (mem_range.1 hu)]; ring

theorem sum_at0 (m : ℕ) (q F : ℕ → E) (h : ∀ u, 0 < u → u < 2 ^ m → F u = 0) :
    ∑ u ∈ range (2 ^ m), eqv m q u * F u = eqv m q 0 * F 0 := by
  rw [sum_eq_single 0]
  · intro u hu h0; rw [h u (Nat.pos_of_ne_zero h0) (mem_range.1 hu), mul_zero]
  · intro h; exact absurd (mem_range.2 (by positivity)) h

noncomputable def tAtPt (tl : ℕ) (c : CCirc) (zc p : ℕ → E) : E :=
  ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * ownExt tl (tOf E c ρ) p
noncomputable def kAtPt (c : CCirc) (zc : ℕ → E) : E := ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * kOf E c ρ

variable [CharP E 2]

theorem row_sig (ρ : ℕ) (p : ℕ → E) (lam : E) :
    ∑ u ∈ range (2 ^ 21), eqv 21 (fun k => if k < 19 then own 8 p k else if k = 19 then 0 else lam) u *
      wideTable E ρ u = (1 + lam) * ownExt 8 (tOf E sigCirc ρ) p + lam * eqv 19 (own 8 p) 0 * kOf E sigCirc ρ := by
  set q : ℕ → E := fun k => if k < 19 then own 8 p k else if k = 19 then 0 else lam with hq
  have e : ∀ u, eqv 19 q u = eqv 19 (own 8 p) u := eqv_congr fun b hb => by simp [hq, hb]
  have q19 : q 19 = 0 := by simp [hq]
  have q20 : q 20 = lam := by simp [hq]
  have s20 : ∀ F : ℕ → E, ∑ u ∈ range (2 ^ 20), eqv 20 q u * F u = ∑ u ∈ range (2 ^ 19), eqv 19 q u * F u :=
    fun F => (sum_top 19 q F).trans (by rw [q19, zero_mul, add_zero, add_zero, one_mul])
  rw [show (21 : ℕ) = 20 + 1 from rfl, sum_top 20, q20, s20, s20,
    sum_at0 19 q (fun u => wideTable E ρ (2 ^ 20 + u)) fun u h0 hu => by
      rw [wideTable, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)],
    wideTable, if_neg (by omega), if_neg (by omega), if_pos (by omega), e, mul_assoc]
  rw [add_left_inj, ownExt]
  refine congrArg _ (sum_congr rfl fun u hu => ?_)
  rw [e, wideTable, if_pos (mem_range.1 hu)]

theorem row_block (ρ : ℕ) (p : ℕ → E) (lam : E) :
    ∑ u ∈ range (2 ^ 21),
      eqv 21 (fun k => if k < 18 then own 7 p k else if k = 18 then 0 else if k = 19 then 1 else lam) u *
      wideTable E ρ u = (1 + lam) * ownExt 7 (tOf E blockCirc ρ) p + lam * eqv 18 (own 7 p) 0 * kOf E blockCirc ρ := by
  set q : ℕ → E := fun k => if k < 18 then own 7 p k else if k = 18 then 0 else if k = 19 then 1 else lam with hq
  have e : ∀ u, eqv 18 q u = eqv 18 (own 7 p) u := eqv_congr fun b hb => by simp [hq, hb]
  have q18 : q 18 = 0 := by simp [hq]
  have q19 : q 19 = 1 := by simp [hq]
  have q20 : q 20 = lam := by simp [hq]
  have two : (1 : E) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have s19 : ∀ F : ℕ → E, ∑ u ∈ range (2 ^ 19), eqv 19 q u * F u = ∑ u ∈ range (2 ^ 18), eqv 18 q u * F u :=
    fun F => (sum_top 18 q F).trans (by rw [q18, zero_mul, add_zero, add_zero, one_mul])
  have s20 : ∀ F : ℕ → E, ∑ u ∈ range (2 ^ 20), eqv 20 q u * F u =
      ∑ u ∈ range (2 ^ 18), eqv 18 q u * F (2 ^ 19 + u) :=
    fun F => (sum_top 19 q F).trans (by rw [q19, two, zero_mul, zero_add, one_mul, s19])
  rw [show (21 : ℕ) = 20 + 1 from rfl, sum_top 20, q20, s20, s20,
    sum_at0 18 q (fun u => wideTable E ρ (2 ^ 20 + (2 ^ 19 + u))) fun u h0 hu => by
      rw [wideTable, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)],
    wideTable, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e, mul_assoc]
  rw [add_left_inj, ownExt]
  refine congrArg _ (sum_congr rfl fun u hu => ?_)
  have := mem_range.1 hu
  rw [e, wideTable, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem leave_of (D : Data E) (h1 : D.rb 0 = 20) (h2 : D.cb 0 = 21) (h3 : D.tab 0 = wideTable E)
    (zc q : ℕ → E) (v lam e : E) (T Kc : ℕ → E)
    (h : ∀ ρ, ∑ u ∈ range (2 ^ 21), eqv 21 q u * wideTable E ρ u = (1 + lam) * T ρ + lam * e * Kc ρ) :
    Leaving.Holds D ⟨0, zc, q, v⟩ ↔ (1 + lam) * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * T ρ +
      lam * e * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * Kc ρ = v := by
  unfold Leaving.Holds
  simp only [h1, h2, h3]
  refine Eq.congr_left ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  have : ∑ u ∈ range (2 ^ 21), eqv 20 zc ρ * eqv 21 q u * wideTable E ρ u =
      eqv 20 zc ρ * ∑ u ∈ range (2 ^ 21), eqv 21 q u * wideTable E ρ u := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [this, h]; ring

theorem sig_iff (D : Data E) (h1 : D.rb 0 = 20) (h2 : D.cb 0 = 21) (h3 : D.tab 0 = wideTable E)
    (zc p : ℕ → E) (lam v : E) :
    Leaving.Holds D ⟨0, zc, fun k => if k < 19 then own 8 p k else if k = 19 then 0 else lam, v⟩ ↔
      (1 + lam) * tAtPt 8 sigCirc zc p + lam * eqv 19 (own 8 p) 0 * kAtPt sigCirc zc = v :=
  leave_of D h1 h2 h3 zc _ v lam _ _ _ fun ρ => row_sig ρ p lam

theorem block_iff (D : Data E) (h1 : D.rb 0 = 20) (h2 : D.cb 0 = 21) (h3 : D.tab 0 = wideTable E)
    (zc p : ℕ → E) (lam v : E) :
    Leaving.Holds D ⟨0, zc, fun k => if k < 18 then own 7 p k else if k = 18 then 0 else if k = 19 then 1 else lam,
      v⟩ ↔ (1 + lam) * tAtPt 7 blockCirc zc p + lam * eqv 18 (own 7 p) 0 * kAtPt blockCirc zc = v :=
  leave_of D h1 h2 h3 zc _ v lam _ _ _ fun ρ => row_block ρ p lam

omit [CharP E 2] in
theorem zero_own (p : ℕ → E) :
    eqv 23 p 0 = eqv 19 (own 8 p) 0 * ∏ k ∈ Ico 8 12, (1 + p k) ∧
    eqv 23 p 0 = eqv 18 (own 7 p) 0 * ∏ k ∈ Ico 7 12, (1 + p k) := by
  simp only [eqv, Nat.zero_testBit, Bool.false_eq_true, if_false, prod_range_succ, prod_range_zero, own,
    prod_Ico_eq_prod_range]
  norm_num
  constructor <;> ac_rfl

omit [CharP E 2] in
theorem point_iff {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (g : Group) (n lr0 : ℕ) (hl : lr0 ≤ 17) (hk : g.kappa = 17 - lr0) (hm : g.logMsg = n + lr0)
    (a : Tab K) (w : ℕ → ℕ → ℕ → E)
    (hw : ∀ i, ∀ j < 2 ^ 17, ∀ b : Fin 64, (bitE β (slot n lr0 a i j) b : E) = w i j b)
    (zo p : ℕ → E) (v : E) :
    PointClaim.Holds β g ⟨drop lr0 p, drop 17 p, fun k => if k < n then zo k else p (k - n), v⟩ a ↔
      colExt (fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) p = v := by
  unfold PointClaim.Holds Claim.Holds
  simp only [hk, hm]
  refine Eq.congr_left ?_
  have h17 : (17 : ℕ) = lr0 + (17 - lr0) := by omega
  have r1 : ∀ F : ℕ → E, ∑ j ∈ range (2 ^ 17), eqv 17 p j * F j = ∑ col ∈ range (2 ^ (17 - lr0)),
      ∑ l ∈ range (2 ^ lr0), eqv lr0 p l * eqv (17 - lr0) (drop lr0 p) col * F (2 ^ lr0 * col + l) :=
    fun F => by
      have := sum_eqv_add lr0 (17 - lr0) p F
      rw [← h17] at this
      exact this
  have r2 : colExt (fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) p =
      ∑ b : Fin 64, ∑ col ∈ range (2 ^ (17 - lr0)), ∑ l ∈ range (2 ^ lr0),
        eqv lr0 p l * eqv (17 - lr0) (drop lr0 p) col * (eqv 6 (drop 17 p) b *
          ∑ i ∈ range (2 ^ n), eqv n zo i * w i (2 ^ lr0 * col + l) b) := by
    rw [colExt, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      ∑ j ∈ range (2 ^ 17), eqv 17 p j * eqv 6 (drop 17 p) b *
        ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) 64]
    refine sum_congr rfl fun b _ => ?_
    rw [← r1 fun j => eqv 6 (drop 17 p) b * ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [r2, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun col hc => ?_
  rw [sum_pow_add n lr0]
  refine sum_congr rfl fun l hl' => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hl' := mem_range.1 hl'
  have hj : 2 ^ lr0 * col + l < 2 ^ 17 := by
    have hc := mem_range.1 hc
    have : 2 ^ 17 = 2 ^ lr0 * 2 ^ (17 - lr0) := by rw [← pow_add, ← h17]
    rw [this]
    calc 2 ^ lr0 * col + l < 2 ^ lr0 * col + 2 ^ lr0 := by omega
      _ = 2 ^ lr0 * (col + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  rw [eqv_add (mem_range.1 hi), ← hw i _ hj, slot,
    show (2 ^ lr0 * col + l) / 2 ^ lr0 = col by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl', add_zero],
    show (2 ^ lr0 * col + l) % 2 ^ lr0 = l by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl'],
    eqv_congr (p' := zo) (fun k hk => if_pos hk),
    eqv_congr (n := lr0) (p' := p) (fun k _ => by simp), add_comm i]
  ring

end Aggregate.Iop.Inner.Any.BoolK
