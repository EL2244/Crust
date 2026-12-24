import LookupBox.ByteCode
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Chebyshev
/-! The segmented code on bytes, and the chance that it is singular. -/
open Finset
set_option linter.unusedSectionVars false
namespace LookupBox.SegmentedCode
open BoxByteCode
variable {ι Wd : Type*} [Fintype ι] [DecidableEq ι] {c d : ℕ}
abbrev Coin (c : ℕ) := Fin c × Fin 256

/-- One segment: row r goes to slot (o r).1, each 16-byte word times Y^((o r).2); sums mod 257. -/
def seg (o : ι → Coin c) (X : ι → Wd → Fin 16 → Byte) (s : Fin c) (y : Wd) (p : Fin 16) : F :=
  ∑ r with (o r).1 = s, res ((mulY (l := 15))^[(o r).2] (X r y) p)
/-- Two different contents of the asked rows give the same d c slots. -/
def Fail (Wd : Type*) (ω : Fin d → ι → Coin c) : Prop := ∃ X X' : ι → Wd → Fin 16 → Byte, X ≠ X' ∧ ∀ j, seg (ω j) X = seg (ω j) X'
def Ker (ζ : F) (κ : ι → F) (o : ι → Coin c) : Prop := ∀ s, ∑ r with (o r).1 = s, ζ ^ ((o r).2 : ℕ) * κ r = 0
instance (ζ : F) (κ : ι → F) : DecidablePred (Ker (c := c) ζ κ) := fun _ => by unfold Ker; infer_instance
def Z : Finset F := {ζ | ζ ^ 16 = 2}
theorem card_Z : #Z = 16 := by decide +kernel
theorem order_Z {ζ : F} (h : ζ ∈ Z) : orderOf ζ = 256 := order_two_pow (i := 4) (mem_filter.1 h).2
/-- The code is singular at some root of Y^16 - 2. -/
def Sing (ω : Fin d → ι → Coin c) : Prop := ∃ ζ ∈ Z, ∃ κ ≠ 0, ∀ j, Ker ζ κ (ω j)

theorem Fail.sing {ω : Fin d → ι → Coin c} (h : Fail Wd ω) : Sing ω := by
  obtain ⟨X, X', ne, e⟩ := h
  by_contra hs
  refine ne (funext fun r => funext fun y => funext fun p => res_inj (congrFun (of_points (K := F) (l := 15)
    (v := fun p => res (X r y p)) (w := fun p => res (X' r y p)) Z (fun ζ m => ?_) fun i hi => ?_) p))
  · by_contra n
    refine hs ⟨ζ, m, fun r => (ev (l := 15) ζ fun p => res (X r y p)) - ev (l := 15) ζ fun p => res (X' r y p),
      fun z => n (sub_eq_zero.1 (congrFun z r)), fun j s => ?_⟩
    have := congrArg (ev (l := 15) ζ) (congrFun (congrFun (e j) s) y)
    unfold seg at this
    rw [ev_sum, ev_sum] at this
    simp only [ev_iter (l := 15) (mem_filter.1 m).2] at this
    simp only [mul_sub, sum_sub_distrib, this, sub_self]
  · rw [card_Z] at hi; omega

/-- Subsets of a regular set are regular. -/
theorem Sing.mono {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (f : ι' ↪ ι) {ω : Fin d → ι → Coin c} (h : Sing fun j r => ω j (f r)) : Sing ω := by
  obtain ⟨ζ, m, κ, ne, k⟩ := h
  refine ⟨ζ, m, Function.extend f κ 0, fun z => ne (funext fun r => ?_), fun j s => ?_⟩
  · simpa [f.injective.extend_apply] using congrFun z (f r)
  · rw [← k j s, sum_filter, sum_filter]
    exact (Fintype.sum_of_injective f f.injective _ _ (fun r hr => by simp [Function.extend_apply' _ _ _ hr])
      fun r => by simp [f.injective.extend_apply]).symm

/-- The same over Z, in the shape of BuildRelation.box_verdict: column = sum of coded bytes less 128. -/
def enc (ω : Fin d → ι → Coin c) (X : ι → Wd → Fin 16 → Byte) (z : Fin d × Fin c × Wd × Fin 16) : ℤ :=
  ∑ r with (ω z.1 r).1 = z.2.1, ((((mulY (l := 15))^[(ω z.1 r).2] (X r z.2.2.1) z.2.2.2).val : ℤ) - 128)
theorem enc_le (ω : Fin d → ι → Coin c) (X : ι → Wd → Fin 16 → Byte) (z) : |enc ω X z| ≤ Fintype.card ι * 128 :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 128 fun r _ => by
    have := ((mulY (l := 15))^[(ω z.1 r).2] (X r z.2.2.1) z.2.2.2).2; rw [abs_le]; omega).trans (by
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (by norm_num)))
theorem solve_enc {ω : Fin d → ι → Coin c} (h : ¬ Sing ω) :
    ∃ solve : (Fin d × Fin c × Wd × Fin 16 → ZMod 257) → ι → Wd → Fin 16 → Byte, ∀ X, solve (fun z => enc ω X z) = X :=
  ⟨_, Function.leftInverse_invFun (f := fun X z => (enc ω X z : ZMod 257)) fun X X' e => by_contra fun n => h (Fail.sing ⟨X, X', n, fun j => by
    funext s y p
    have := congrFun e (j, s, y, p)
    simp only [enc, Int.cast_sum, Int.cast_sub, Int.cast_natCast, sum_sub_distrib, sub_left_inj] at this
    simp only [seg, res, sum_add_distrib, this]⟩)⟩

def wt (κ : ι → F) : ℕ := #{r | κ r ≠ 0}
theorem sum_wt {R : Type*} [CommRing R] (G : ℕ → R) :
    ∑ κ : ι → F, G (wt κ) = ∑ a ∈ range (Fintype.card ι + 1), (Fintype.card ι).choose a * (256 ^ a * G a) := by
  have e (A : Finset ι) : #{κ : ι → F | ({r | κ r ≠ 0} : Finset ι) = A} = 256 ^ #A := by
    have : ({κ : ι → F | ({r | κ r ≠ 0} : Finset ι) = A} : Finset _) = Fintype.piFinset fun r => if r ∈ A then univ.erase 0 else {0} := by
      ext κ; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff]
      exact forall_congr' fun r => by by_cases h : r ∈ A <;> simp [h]
    rw [this, Fintype.card_piFinset]
    simp [apply_ite card]
  have := sum_powerset_apply_card (fun a => 256 ^ a * G a) (x := (univ : Finset ι))
  simp only [nsmul_eq_mul, card_univ] at this
  rw [← this, powerset_univ, ← sum_fiberwise univ fun κ : ι → F => ({r | κ r ≠ 0} : Finset ι)]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_congr rfl fun κ m => show G (wt κ) = G #A by rw [wt, (mem_filter.1 m).2], sum_const, e, nsmul_eq_mul]; simp

/-- Union over roots, supports and vectors up to scale, for segments drawn independently from any finite coin set. -/
theorem union {Ω : Type*} [Fintype Ω] (σ : Ω → ι → Coin c) (p : ℕ → ℝ)
    (hp : ∀ ζ ∈ Z, ∀ κ, (#{o | Ker ζ κ (σ o)} : ℝ) ≤ p (wt κ) * Fintype.card Ω) [DecidablePred fun ω : Fin d → Ω => Sing fun j => σ (ω j)] :
    (#{ω : Fin d → Ω | Sing fun j => σ (ω j)} : ℝ) ≤
      (16 * ∑ a ∈ range (Fintype.card ι), (Fintype.card ι).choose (a+1) * (256 ^ a * p (a+1) ^ d)) * Fintype.card Ω ^ d := by
  classical
  have one : ∀ ζ ∈ Z, (#{ω : Fin d → Ω | ∃ κ ≠ 0, ∀ j, Ker ζ κ (σ (ω j))} : ℝ) ≤
      (∑ a ∈ range (Fintype.card ι), (Fintype.card ι).choose (a+1) * (256 ^ a * p (a+1) ^ d)) * Fintype.card Ω ^ d := fun ζ m => by
    have dc : #{ω : Fin d → Ω | ∃ κ ≠ 0, ∀ j, Ker ζ κ (σ (ω j))} * 256 ≤ ∑ κ : ι → F, if κ = 0 then 0 else #{o | Ker ζ κ (σ o)} ^ d := by
      have e (κ : ι → F) : (if κ = 0 then 0 else #{o | Ker ζ κ (σ o)} ^ d) = ∑ ω : Fin d → Ω, if κ ≠ 0 ∧ ∀ j, Ker ζ κ (σ (ω j)) then 1 else 0 := by
        rw [← card_filter]
        split
        · next h => simp [h]
        · next h => rw [← Fintype.card_piFinset_const]; congr 1; ext ω; simp [h]
      rw [sum_congr rfl fun κ _ => e κ, sum_comm, card_filter, sum_mul]
      refine sum_le_sum fun ω _ => ?_
      split
      · next h =>
        obtain ⟨κ, ne, k⟩ := h
        rw [← card_filter, one_mul]
        refine (show 256 = #(univ.erase (0 : F)) by simp).trans_le <| card_le_card_of_injOn (fun t => t • κ) (fun t ht => ?_) fun t _ t' _ h => smul_left_injective F ne h
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, smul_ne_zero (ne_of_mem_erase ht) ne, fun j s => ?_⟩)
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum, k j s, mul_zero]
      · simp
    have dc' := (Nat.cast_le (α := ℝ)).2 dc
    push_cast at dc'
    have := dc'.trans (sum_le_sum (g := fun κ => if wt κ = 0 then 0 else (p (wt κ) * Fintype.card Ω) ^ d) fun κ _ => by
      have : wt κ = 0 ↔ κ = 0 := by simp [wt, funext_iff]
      simp only [this]
      split
      · rfl
      · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hp ζ m κ) d)
    rw [sum_wt fun a => if a = 0 then 0 else (p a * Fintype.card Ω) ^ d, sum_range_succ'] at this
    refine le_of_mul_le_mul_right (this.trans_eq ?_) (by norm_num : (0 : ℝ) < 256)
    simp only [sum_mul, Nat.succ_ne_zero, ite_true, ite_false, mul_zero, add_zero]
    exact sum_congr rfl fun a _ => by ring
  have : #{ω : Fin d → Ω | Sing fun j => σ (ω j)} ≤ ∑ ζ ∈ Z, #{ω : Fin d → Ω | ∃ κ ≠ 0, ∀ j, Ker ζ κ (σ (ω j))} :=
    le_trans (card_le_card fun ω h => by simpa [Sing] using (mem_filter.1 h).2) card_biUnion_le
  have h := (Nat.cast_le (α := ℝ)).2 this
  rw [Nat.cast_sum] at h
  refine h.trans ((sum_le_card_nsmul _ _ _ one).trans_eq ?_)
  rw [card_Z, nsmul_eq_mul]; push_cast; ring

/-- u -> zeta^u is a bijection from bytes onto F^*. -/
theorem sum_pow {R : Type*} [AddCommMonoid R] {ζ : F} (h : ζ ∈ Z) (g : F → R) : ∑ u : Fin 256, g (ζ ^ (u : ℕ)) = ∑ y ∈ univ.erase 0, g y := by
  have z : ζ ≠ 0 := by rintro rfl; exact absurd (mem_filter.1 h).2 (by decide)
  have mem : ∀ u ∈ (univ : Finset (Fin 256)), ζ ^ (u : ℕ) ∈ univ.erase (0 : F) := fun u _ => mem_erase.2 ⟨pow_ne_zero _ z, mem_univ _⟩
  have inj (a b : Fin 256) (e : ζ ^ (a : ℕ) = ζ ^ (b : ℕ)) : a = b :=
    Fin.ext (pow_injOn_Iio_orderOf (by rw [order_Z h]; exact a.2) (by rw [order_Z h]; exact b.2) e)
  refine sum_bij (fun u _ => ζ ^ (u : ℕ)) mem (fun a _ b _ => inj a b) (fun y hy => ?_) fun _ _ => rfl
  obtain ⟨u, hu, e⟩ := surj_on_of_inj_on_of_card_le (fun (u : Fin 256) _ => ζ ^ (u : ℕ)) mem (fun a b _ _ => inj a b) (by simp) y hy
  exact ⟨u, hu, e.symm⟩

noncomputable abbrev ψ := ZMod.stdAddChar (N := 257)
theorem ms (b : F) : ∑ t, ψ (t * b) = if b = 0 then 257 else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar 257)]; simp
theorem ps {J : Type*} (s : Finset J) (f : J → F) : ψ (∑ j ∈ s, f j) = ∏ j ∈ s, ψ (f j) := by
  induction s using Finset.cons_induction <;> simp only [sum_empty, prod_empty, sum_cons, prod_cons, AddChar.map_add_eq_mul, AddChar.map_zero_eq_one, *]
theorem ind (ζ : F) (κ : ι → F) (o : ι → Coin c) :
    (257 : ℂ) ^ c * (if Ker ζ κ o then 1 else 0) = ∑ χ : Fin c → F, ∏ r, ψ (ζ ^ ((o r).2 : ℕ) * (χ (o r).1 * κ r)) := by
  have : (257 : ℂ) ^ c * (if Ker ζ κ o then 1 else 0) = ∏ s, ∑ t, ψ (t * ∑ r with (o r).1 = s, ζ ^ ((o r).2 : ℕ) * κ r) := by
    simp only [ms, Fintype.prod_ite_zero]
    by_cases k : Ker ζ κ o
    · rw [ite_eq_left k, ite_eq_left (by exact k)]; simp
    · rw [ite_eq_right k, ite_eq_right (by exact k)]; simp
  rw [this, Fintype.prod_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [← ps, ← ps, ← sum_fiberwise univ fun r => (o r).1]
  congr 1
  exact sum_congr rfl fun s _ => by rw [mul_sum]; exact sum_congr rfl fun r m => by rw [(mem_filter.1 m).2]; ring
theorem inner {ζ : F} (h : ζ ∈ Z) (w : F) : ∑ u : Fin 256, ψ (ζ ^ (u : ℕ) * w) = 256 - if w ≠ 0 then 257 else 0 := by
  rw [sum_pow h fun y => ψ (y * w), sum_erase_eq_sub (mem_univ _), ms]
  by_cases z : w = 0 <;> simp [z] <;> norm_num

def Nn (c a : ℕ) : ℤ := ∑ i ∈ range (c+1), c.choose i * (256 ^ (c - i) * (257 * i - c) ^ a)
/-- The character count: 257^c #{coins with all c sums zero} = (256 c)^(Q - a) sum_i C(c,i) 256^(c-i) (257 i - c)^a. -/
theorem count {ζ : F} (h : ζ ∈ Z) (κ : ι → F) :
    (257 ^ c * #{o : ι → Coin c | Ker ζ κ o} : ℤ) = (256 * c) ^ (Fintype.card ι - wt κ) * Nn c (wt κ) := by
  have row (χ : Fin c → F) (k : F) : ∑ z : Coin c, ψ (ζ ^ (z.2 : ℕ) * (χ z.1 * k)) = if k ≠ 0 then 256 * c - 257 * (wt χ : ℂ) else 256 * c := by
    rw [Fintype.sum_prod_type]
    simp only [inner h, sum_sub_distrib]
    by_cases z : k = 0
    · simp [z, mul_comm]
    · simp only [ne_eq, mul_eq_zero, z, or_false, wt, ← sum_filter]; simp [mul_comm]
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [card_filter, Nat.cast_sum, mul_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ind]
  rw [sum_comm]
  have (χ : Fin c → F) : ∑ o : ι → Coin c, ∏ r, ψ (ζ ^ ((o r).2 : ℕ) * (χ (o r).1 * κ r)) =
      (256 * c) ^ (Fintype.card ι - wt κ) * (256 * c - 257 * (wt χ : ℂ)) ^ wt κ := by
    rw [← Fintype.prod_sum fun r (z : Coin c) => ψ (ζ ^ (z.2 : ℕ) * (χ z.1 * κ r))]
    simp only [row]
    rw [prod_ite, prod_const, prod_const, mul_comm]
    congr 2
    have := card_filter_add_card_filter_not (s := univ) fun r => κ r ≠ 0
    rw [card_univ] at this; unfold wt; omega
  simp only [this, ← mul_sum]
  rw [sum_wt fun k => (256 * c - 257 * (k : ℂ)) ^ wt κ, Fintype.card_fin, ← sum_flip, Nn]
  push_cast
  refine congrArg _ (sum_congr rfl fun i m => ?_)
  have hi := Nat.lt_succ_iff.1 (mem_range.1 m)
  rw [Nat.choose_symm hi, Nat.cast_sub hi]; congr 3; ring

/-- The quantity P(a). -/
noncomputable def P (c a : ℕ) : ℝ := (257 ^ c)⁻¹ * ∑ i ∈ range (c+1), c.choose i * (256 ^ (c - i) * ((257 * i - c) / (256 * c) : ℝ) ^ a)
theorem P_eq (c a : ℕ) : P c a = Nn c a / (257 ^ c * (256 * c) ^ a) := by
  rw [P, Nn]; push_cast
  rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by rw [div_pow]; ring
theorem wt_le (κ : ι → F) : wt κ ≤ Fintype.card ι := card_le_univ _
theorem count_P (hc : 0 < c) {ζ : F} (h : ζ ∈ Z) (κ : ι → F) : (#{o : ι → Coin c | Ker ζ κ o} : ℝ) = P c (wt κ) * (256 * c) ^ Fintype.card ι := by
  have := congrArg (Int.cast : ℤ → ℝ) (count (c := c) h κ)
  push_cast at this
  rw [P_eq, ← Nat.sub_add_cancel (wt_le κ), pow_add]
  field_simp
  linear_combination this
/-! Binomial coefficient via descFactorial, for kernel arithmetic. -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
/-! The regular form: slot = sl (rank under a uniform permutation of all R = c m rows), every slot has m ranks. -/
section
variable {Rw : Type*} [Fintype Rw] [DecidableEq Rw] {m : ℕ} (sl : Rw → Fin c) (hs : ∀ s, #{x | sl x = s} = m) (ρ : ι ↪ Rw)
include hs
/-- Exact chance of a slot assignment h on A: prod_s (m)_(n_s) / (R)_a. -/
theorem assign (h : ι → Fin c) (A : Finset ι) :
    #{π : Equiv.Perm Rw | ∀ r ∈ A, sl (π (ρ r)) = h r} * (Fintype.card Rw).descFactorial #A =
      Fintype.card (Equiv.Perm Rw) * ∏ s, m.descFactorial #{r ∈ A | h r = s} := by
  induction A using Finset.induction with
  | empty => simp
  | insert r0 A n ih =>
    have pr : ∏ s, m.descFactorial #{r ∈ insert r0 A | h r = s} = (m - #{r ∈ A | h r = h r0}) * ∏ s, m.descFactorial #{r ∈ A | h r = s} := by
      rw [← mul_prod_erase univ _ (mem_univ (h r0)), ← mul_prod_erase univ _ (mem_univ (h r0)), filter_insert, ite_eq_left rfl,
        card_insert_of_notMem (fun c => n (mem_filter.1 c).1), Nat.descFactorial_succ, mul_assoc]
      congr 2
      exact prod_congr rfl fun s m => by rw [filter_insert, ite_eq_right (ne_of_mem_erase m).symm]
    have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := ({π | ∀ r ∈ A, sl (π (ρ r)) = h r} : Finset (Equiv.Perm Rw)))
      (t := (A.map ρ)ᶜ) fun π x => sl (π x) = h r0
    have l : ∀ π ∈ ({π | ∀ r ∈ A, sl (π (ρ r)) = h r} : Finset (Equiv.Perm Rw)),
        #(((A.map ρ)ᶜ).bipartiteAbove (fun π x => sl (π x) = h r0) π) = m - #{r ∈ A | h r = h r0} := fun π p => by
      have e1 : #{x | sl (π x) = h r0} = m := (card_equiv π (by simp)).trans (hs (h r0))
      have e2 : #{x ∈ A.map ρ | sl (π x) = h r0} = #{r ∈ A | h r = h r0} := by
        rw [filter_map, card_map]; exact congrArg _ (filter_congr fun r m => by simp [(mem_filter.1 p).2 r m])
      rw [← union_compl (A.map ρ), filter_union, card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), e2] at e1
      exact Nat.eq_sub_of_add_eq' e1
    have r : ∀ x ∈ (A.map ρ)ᶜ, #(({π | ∀ r ∈ A, sl (π (ρ r)) = h r} : Finset (Equiv.Perm Rw)).bipartiteBelow (fun π x => sl (π x) = h r0) x)
        = #{π : Equiv.Perm Rw | ∀ r ∈ insert r0 A, sl (π (ρ r)) = h r} := fun x hx => by
      refine card_equiv (Equiv.mulRight (Equiv.swap x (ρ r0))) fun π => ?_
      have (r) (m : r ∈ A) : Equiv.swap x (ρ r0) (ρ r) = ρ r :=
        Equiv.swap_apply_of_ne_of_ne (fun e => mem_compl.1 hx (e ▸ mem_map_of_mem ρ m)) fun e => n (ρ.injective e ▸ m)
      simp +contextual [this, and_comm]
    rw [sum_congr rfl l, sum_congr rfl r, sum_const, sum_const, card_compl, card_map, smul_eq_mul, smul_eq_mul] at dc
    rw [pr, card_insert_of_notMem n, Nat.descFactorial_succ, ← mul_assoc, mul_comm #_, ← dc, mul_right_comm, ih]; ring

omit hs in
theorem desc_le (hm : 0 < m) (n : ℕ) : (m.descFactorial n : ℝ) ≤ m ^ n * Real.exp (-((n ^ 2 - n) / (2 * m))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m0 : (0 : ℝ) < m := by exact_mod_cast hm
    have : ((m - n : ℕ) : ℝ) ≤ m * Real.exp (-(n / m)) := by
      rcases le_total n m with h | h
      · rw [Nat.cast_sub h]
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(n / m))) m0.le
        rwa [show (m : ℝ) * (-(n / m) + 1) = m - n by field_simp; ring] at this
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul]
    refine (mul_le_mul this ih (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← pow_succ']; congr 2; push_cast; field_simp; ring
omit hs in
theorem le_desc {R : ℕ} (hR : 0 < R) (a : ℕ) (h : 2 * a ≤ R) :
    (R : ℝ) ^ a ≤ R.descFactorial a * Real.exp ((a ^ 2 - a) / (2 * R) + a ^ 3 / (3 * R ^ 2)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have R0 : (0 : ℝ) < R := by exact_mod_cast hR
    have h' : (2 : ℝ) * a ≤ R := by exact_mod_cast (by omega : 2 * a ≤ R)
    have : (R : ℝ) ≤ (R - a : ℕ) * Real.exp (a / R + (a / R) ^ 2) := by
      rw [Nat.cast_sub (by omega), show (R : ℝ) - a = R * (1 - a / R) by field_simp, mul_assoc]
      have x0 : (0 : ℝ) ≤ a / R := by positivity
      have x1 : (a : ℝ) / R ≤ 1 / 2 := by rw [div_le_iff₀ R0]; linarith
      generalize (a : ℝ) / R = x at x0 x1
      refine le_mul_of_one_le_right R0.le (le_trans ?_ (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg (by positivity)) (by linarith)))
      have : 0 ≤ x ^ 2 * (1 - x - x ^ 2 - x ^ 3) := mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg x0 x0, mul_nonneg x0 (mul_nonneg x0 x0)])
      nlinarith
    rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
    refine (mul_le_mul this (ih (by omega)) (by positivity) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    push_cast
    rw [← sub_nonneg]
    have : (((a : ℝ) + 1) ^ 2 - (a + 1)) / (2 * R) + (a + 1) ^ 3 / (3 * R ^ 2) - (a / R + (a / R) ^ 2 + ((a ^ 2 - a) / (2 * R) + a ^ 3 / (3 * R ^ 2)))
      = (3 * a + 1) / (3 * R ^ 2) := by field_simp; ring
    rw [this]; positivity

/-- factor on c^-a; below exp(ac/2R + a^3/2R^2) -/
noncomputable def fac (R c a : ℕ) : ℝ := Real.exp (a * (c - 1) / (2 * R) + a ^ 3 / (3 * R ^ 2))
theorem assign_le (hc : 0 < c) (hm : 0 < m) (h : ι → Fin c) (A : Finset ι) (hA : 2 * #A ≤ Fintype.card Rw) :
    (#{π : Equiv.Perm Rw | ∀ r ∈ A, sl (π (ρ r)) = h r} * c ^ #A : ℝ) ≤ fac (Fintype.card Rw) c #A * Fintype.card (Equiv.Perm Rw) := by
  have hR : Fintype.card Rw = c * m := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := sl) (t := univ) fun _ _ => mem_univ _]; simp [hs]
  have ha : (#A : ℝ) = ∑ s, (#{r ∈ A | h r = s} : ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (f := h) (t := univ) fun _ _ => mem_univ _
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e := congrArg (Nat.cast : ℕ → ℝ) (assign sl hs ρ h A)
  push_cast at e
  have p : ∏ s, (m.descFactorial #{r ∈ A | h r = s} : ℝ) ≤ m ^ #A * Real.exp (-((#A ^ 2 / c - #A) / (2 * m))) := by
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun s _ => desc_le hm _).trans ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [sum_neg_distrib, ← sum_div, sum_sub_distrib, ← ha]
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun s => (#{r ∈ A | h r = s} : ℝ))
    rw [← ha, card_univ, Fintype.card_fin, ← div_le_iff₀' c0] at this
    gcongr
  have q := mul_le_mul_of_nonneg_left (le_desc (by rw [hR]; positivity) _ hA) (Nat.cast_nonneg (α := ℝ) #{π : Equiv.Perm Rw | ∀ r ∈ A, sl (π (ρ r)) = h r})
  rw [← mul_assoc, e] at q
  have q2 := q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  refine le_of_mul_le_mul_right ?_ (pow_pos m0 #A)
  rw [mul_assoc, ← mul_pow, ← Nat.cast_mul, ← hR]
  refine q2.trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, fac, mul_comm (Real.exp _), mul_assoc, mul_comm (Real.exp _)]
  congr 3
  rw [hR]; push_cast; field_simp; ring

def reg (o : Equiv.Perm Rw × (ι → Fin 256)) (r : ι) : Coin c := (sl (o.1 (ρ r)), o.2 r)
theorem count_reg (hc : 0 < c) (hm : 0 < m) {ζ : F} (hζ : ζ ∈ Z) (κ : ι → F) (hQ : 2 * wt κ ≤ Fintype.card Rw) :
    (#{o | Ker ζ κ (reg sl ρ o)} : ℝ) ≤ fac (Fintype.card Rw) c (wt κ) * P c (wt κ) * Fintype.card (Equiv.Perm Rw × (ι → Fin 256)) := by
  set A : Finset ι := {r | κ r ≠ 0} with hA
  have c0 : (0 : ℝ) < c := by exact_mod_cast hc
  let rel (o : Equiv.Perm Rw × (ι → Fin 256)) (z : ι → Coin c) : Prop := (∀ r ∈ A, sl (o.1 (ρ r)) = (z r).1) ∧ o.2 = fun r => (z r).2
  have dc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := {o | Ker ζ κ (reg sl ρ o)}) (t := {z | Ker ζ κ z}) rel
  have l : ∀ o ∈ ({o | Ker ζ κ (reg sl ρ o)} : Finset _), c ^ (Fintype.card ι - #A) ≤ #(({z | Ker ζ κ z} : Finset _).bipartiteAbove rel o) := fun o ho => by
    have : c ^ (Fintype.card ι - #A) = #(Fintype.piFinset fun r => (if r ∈ A then {sl (o.1 (ρ r))} else univ : Finset (Fin c)) ×ˢ {o.2 r}) := by
      simp only [Fintype.card_piFinset, card_product, card_singleton, mul_one, apply_ite card, card_univ, Fintype.card_fin, prod_ite, prod_const,
        one_pow, one_mul, ← card_compl]
      congr 2; ext; simp
    rw [this]
    refine card_le_card fun z hz => ?_
    have hz := fun r => mem_product.1 (Fintype.mem_piFinset.1 hz r)
    have z1 (r) (m : r ∈ A) : sl (o.1 (ρ r)) = (z r).1 := by have := (hz r).1; rw [ite_eq_left m] at this; exact (mem_singleton.1 this).symm
    have z2 (r) : o.2 r = (z r).2 := (mem_singleton.1 (hz r).2).symm
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun s => ?_⟩, z1, funext z2⟩
    rw [← (mem_filter.1 ho).2 s, sum_filter, sum_filter]
    refine sum_congr rfl fun r _ => ?_
    by_cases k : κ r = 0
    · simp [k]
    · simp only [reg, z1 r (mem_filter.2 ⟨mem_univ _, k⟩), z2]
  have r : ∀ z ∈ ({z | Ker ζ κ z} : Finset (ι → Coin c)), (#(({o | Ker ζ κ (reg sl ρ o)} : Finset _).bipartiteBelow rel z) * c ^ #A : ℝ) ≤
      fac (Fintype.card Rw) c #A * Fintype.card (Equiv.Perm Rw) := fun z _ => by
    refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
      (assign_le sl hs ρ hc hm (fun r => (z r).1) A hQ)
    exact card_le_card_of_injOn Prod.fst (fun o ho => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 ho).2.1⟩))
      fun o ho o' ho' e => Prod.ext e ((mem_filter.1 ho).2.2.trans (mem_filter.1 ho').2.2.symm)
  have s1 := (card_nsmul_le_sum _ _ _ l).trans_eq dc
  have s2 := sum_le_card_nsmul _ _ _ r
  rw [← sum_mul, ← Nat.cast_sum, nsmul_eq_mul, count_P hc hζ] at s2
  have s3 := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 s1) (pow_pos c0 #A).le).trans s2
  rw [smul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel (card_le_univ A)] at s3
  refine le_of_mul_le_mul_right (s3.trans_eq ?_) (pow_pos c0 (Fintype.card ι))
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, wt, ← hA]; push_cast; ring

end
end LookupBox.SegmentedCode
