import Aggregate.Inner.Proof.RingCheckBase.Words
import Aggregate.Outer.Proof.Constraints.Aff
import Aggregate.Outer.Proof.Opening.Complete

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

section Curve
variable {E : Type} [Field E] [CharP E 2]

theorem curve (n : ℕ) : ∀ t : ℕ → E, ∃ P : E[X], P.natDegree < 2 ^ n ∧
    (∀ u, P.eval u = ∑ j ∈ range (2 ^ n), eqv n (fun k => u ^ 2 ^ k) j * t j) ∧
    (P = 0 → ∀ j < 2 ^ n, t j = 0) := by
  induction n with
  | zero =>
    intro t
    refine ⟨C (t 0), by simp, fun u => by simp [eqv], fun h j hj => ?_⟩
    have : j = 0 := by omega
    subst this; exact C_eq_zero.1 h
  | succ n ih =>
    intro t
    obtain ⟨P, hP, eP, zP⟩ := ih t
    obtain ⟨Q, hQ, eQ, zQ⟩ := ih fun j => t j + t (2 ^ n + j)
    refine ⟨P + X ^ 2 ^ n * Q, ?_, fun u => ?_, fun h => ?_⟩
    · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by rw [pow_succ]; omega) ?_)
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [natDegree_X_pow, pow_succ]; omega
    · rw [Front.sum_pow_succ, eval_add, eval_mul, eval_pow, eval_X, eP, eQ, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [Front.eqv_low (mem_range.1 hj), Front.eqv_high (mem_range.1 hj)]
      ring
    · have hP0 : P = 0 := by
        by_contra hn
        exact (monic_X_pow (2 ^ n)).not_dvd_of_natDegree_lt hn (by rwa [natDegree_X_pow])
          ⟨-Q, by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
      have hQ0 : Q = 0 := by
        rw [hP0, zero_add] at h
        exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero)
      intro j hj
      by_cases hjn : j < 2 ^ n
      · exact zP hP0 j hjn
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjn)
        have hi : i < 2 ^ n := by rw [pow_succ] at hj; omega
        have := zQ hQ0 i hi
        rwa [zP hP0 i hi, zero_add] at this

omit [CharP E 2] in
theorem eqv_split (a b : ℕ) (p : ℕ → E) {x : ℕ} (k : ℕ) (hx : x < 2 ^ a) :
    eqv (a + b) p (2 ^ a * k + x) = eqv a p x * eqv b (fun i => p (a + i)) k := by
  unfold eqv
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by
      rw [Nat.testBit_two_pow_mul_add _ hx, if_pos (mem_range.1 hi)]
  · exact prod_congr rfl fun i _ => by
      rw [Nat.testBit_two_pow_mul_add _ hx, if_neg (show ¬ a + i < a by omega),
        Nat.add_sub_cancel_left]

end Curve

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem sum_bits (w : K) : ∑ b : Fin 64, algebraMap K E (β b) * bitE β w b = algebraMap K E w := by
  conv_rhs => rw [← β.sum_repr w, map_sum]
  refine sum_congr rfl fun b _ => ?_
  unfold bitE bit
  generalize β.repr w b = z
  have : z = 0 ∨ z = 1 := by revert z; decide
  rcases this with rfl | rfl <;> simp

noncomputable def gapTable (l : Decode.InnerStmt) (n lr0 : ℕ) (a : Tab K) (j : ℕ) : E :=
  if IsClear (j % 512) then algebraMap K E (slot n lr0 a (j / 512) (7168 + j % 512) -
    wordOf β (l.clear (j / 512) (j % 512)).toNat) else 0

theorem holds_iff (l : Decode.InnerStmt) {n : ℕ} (hn : 4 ≤ n) (lr0 : ℕ) (a : Tab K) (u : E) :
    (linkAt β l u).Holds β n lr0 9 a ↔
      ∑ j ∈ range (2 ^ 13), eqv 13 (fun k => u ^ 2 ^ k) j * gapTable β l n lr0 a j = 0 := by
  have e1 : ∀ i, ∑ j ∈ range (2 ^ 9), ∑ b : Fin 64, eqv n (linkAt β l u).pl i *
      (linkAt β l u).wt b j * bitE β (slot n lr0 a i (7168 + j)) b =
      eqv n (linkAt β l u).pl i * ∑ j ∈ range (2 ^ 9), eqv 9 (fun k => u ^ 2 ^ k) j *
        if IsClear j then algebraMap K E (slot n lr0 a i (7168 + j)) else 0 := fun i => by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : IsClear j
    · rw [if_pos hj, ← sum_bits β, mul_sum, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [linkAt, dif_pos (And.intro b.2 hj)]
      ring
    · simp [linkAt, hj]
  unfold Link.Holds
  rw [sum_congr rfl fun i _ => e1 i,
    Front.sum_eqv_pad (P := (linkAt β l u).pl) (y := fun k => u ^ 2 ^ (9 + k)) hn (fun b hb => if_pos hb)
      (fun b hb _ => if_neg (by omega)), ← sub_eq_zero,
    show (2 : ℕ) ^ 13 = 2 ^ 9 * 2 ^ 4 by norm_num, Front.sum_mul_range]
  refine Eq.congr_left ?_
  have e2 : (linkAt β l u).val = ∑ k ∈ range (2 ^ 4), eqv 4 (fun i : ℕ => u ^ 2 ^ (9 + i)) k *
      ∑ x ∈ range (2 ^ 9), eqv 9 (fun i : ℕ => u ^ 2 ^ i) x *
        if IsClear x then algebraMap K E (wordOf β (l.clear k x).toNat) else 0 := by
    rw [show (2 : ℕ) ^ 4 = 16 by norm_num, show (2 : ℕ) ^ 9 = 512 by norm_num]; rfl
  rw [e2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x < 2 ^ 9 := mem_range.1 hx
  have h1 : (2 ^ 9 * k + x) % 512 = x := by omega
  have h2 : (2 ^ 9 * k + x) / 512 = k := by omega
  rw [show 13 = 9 + 4 from rfl, eqv_split 9 4 _ k hx', gapTable, h1, h2]
  split
  · rw [map_sub]; ring
  · ring

theorem clear_iff (l : Decode.InnerStmt) (n lr0 : ℕ) (a : Tab K) :
    l.Clear (slots β n lr0 a) ↔ ∀ j < 2 ^ 13, gapTable (E := E) β l n lr0 a j = 0 := by
  have key : ∀ (w : K) (c : BitVec 64), BitVec.ofNat 64 (wordNat β w) = c ↔
      algebraMap K E (w - wordOf β c.toNat) = 0 := fun w c => by
    rw [map_eq_zero, sub_eq_zero]
    constructor
    · rintro rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordNat_lt β w), wordOf_wordNat]
    · rintro rfl
      rw [wordNat_wordOf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt c.isLt]
  constructor
  · intro h j hj
    unfold gapTable
    split
    · rename_i hc
      exact (key _ _).1 (h (j / 512) (by omega) (j % 512) hc)
    · rfl
  · intro h k hk x hx
    have hx' : x < 512 := by
      simp only [mem_union, mem_Icc] at hx; omega
    have := h (512 * k + x) (by omega)
    rw [gapTable, show (512 * k + x) % 512 = x by omega, show (512 * k + x) / 512 = k by omega,
      if_pos (show IsClear x from hx)] at this
    exact (key _ _).2 this

theorem link_one : LinkOneStmt := by
  intro K E _ _ _ _ _ _ β l n lr0 κ a hn hκ hc
  obtain ⟨P, hP, eP, zP⟩ := curve 13 (gapTable (E := E) β l n lr0 a)
  have h0 : P ≠ 0 := fun e => hc ((clear_iff β l n lr0 a).2 (zP e))
  refine doomed_draw_of {u : E | P.eval u = 0} ((Front.chance_roots P h0 hP.le).trans ?_)
    fun u hu => ?_
  · exact_mod_cast hκ
  · rw [doomed_ret, holds_iff β l hn, ← eP]; exact hu

theorem link_one_live [Fintype E] {l : Decode.InnerStmt} {n lr0 : ℕ} {a : Tab K} {δ : ℚ} (hn : 4 ≤ n)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (hc : l.Clear (slots β n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun k : Link E => k.Holds β n lr0 9 a) (link1 β l) := by
  refine Complete.nd_draw Set.univ h0 (by rwa [Complete.chance_univ]) fun u _ => ?_
  rw [doomed_ret, not_not, holds_iff β l hn]
  exact sum_eq_zero fun j hj => by rw [(clear_iff β l n lr0 a).1 hc j (mem_range.1 hj), mul_zero]

theorem sum_eqv_pow {E : Type} [Field E] [CharP E 2] (x : E) (p : ℕ → E) (n : ℕ) :
    ∑ b ∈ range (2 ^ n), eqv n p b * x ^ b = ∏ k ∈ range n, (1 + p k * (1 + x ^ 2 ^ k)) := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [Front.sum_pow_succ, prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [Front.eqv_low (mem_range.1 hj), Front.eqv_high (mem_range.1 hj)]
    ring

theorem sum_eqv_eqv {E : Type} [Field E] [CharP E 2] (p q : ℕ → E) (n : ℕ) :
    ∑ b ∈ range (2 ^ n), eqv n p b * eqv n q b = ∏ k ∈ range n, (1 + p k + q k) := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [Front.sum_pow_succ, prod_range_succ, ← ih, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [Front.eqv_low hj', Front.eqv_high hj', Front.eqv_low hj', Front.eqv_high hj']
    linear_combination (eqv n p j * eqv n q j * p n * q n) * (Front.one_add_one (E := E))

theorem link_weight : LinkWeightStmt := by
  intro K E _ _ _ _ _ β x l u ps pj hβ
  have e1 : ∀ b ∈ range 64, ∀ j, eqv 6 ps b * eqv 9 pj j * (linkAt β l u).wt b j =
      eqv 6 ps b * algebraMap K E x ^ b *
        if IsClear j then eqv 9 (fun k => u ^ 2 ^ k) j * eqv 9 pj j else 0 := fun b hb j => by
    by_cases hj : IsClear j
    · simp only [linkAt, dif_pos (And.intro (mem_range.1 hb) hj), if_pos hj, hβ, map_pow]; ring
    · simp [linkAt, hj]
  have e2 : ∑ b ∈ range 64, eqv 6 ps b * algebraMap K E x ^ b =
      ∏ k ∈ range 6, (1 + ps k * (1 + algebraMap K E x ^ 2 ^ k)) := sum_eqv_pow _ ps 6
  have e3 : ∀ G : ℕ → E, ∑ j ∈ range 512, G j = ∑ h ∈ range 32, ∑ i ∈ range (2 ^ 4), G (2 ^ 4 * h + i) :=
    fun G => by rw [← Front.sum_mul_range, show (2 : ℕ) ^ 4 * 32 = 512 by norm_num]
  have e4 : Icc 7 14 ∪ Icc 20 24 ⊆ range 32 := fun h hh => by
    simp only [mem_union, mem_Icc] at hh
    exact mem_range.2 (by omega)
  refine (sum_congr rfl fun b hb => sum_congr rfl fun j _ => e1 b hb j).trans ?_
  rw [← sum_mul_sum, e2, mul_assoc]
  refine congrArg _ ?_
  rw [e3, ← sum_eqv_eqv, mul_sum, ← sum_subset e4 fun h _ hh => sum_eq_zero fun i hi => by
      have := mem_range.1 hi
      rw [if_neg (by unfold IsClear; rwa [show (2 ^ 4 * h + i) / 16 = h by omega])]]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  have s1 := eqv_split 4 5 (fun k => u ^ 2 ^ k) h hi'
  have s2 := eqv_split 4 5 pj h hi'
  rw [if_pos (by unfold IsClear; rwa [show (2 ^ 4 * h + i) / 16 = h by omega]), s1, s2]
  ring

end Aggregate.Iop.Inner.FrontProof
