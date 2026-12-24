import Aggregate.Inner.Proof.RingCheckBase.Link
import Aggregate.Inner.Statement.RingCheck

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open Aggregate.Iop.Inner.FrontProof hiding gapTable holds_iff clear_iff link_one link_one_live link_weight
open scoped Classical

namespace Aggregate.Iop.Mod.FrontA

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E]
  (β : Module.Basis (Fin 64) (ZMod 2) K) (s : Shape)

noncomputable def gapTable (l : InnerStmt) (n lr0 : ℕ) (a : Tab K) (j : ℕ) : E :=
  if IsClear (j % 512) then algebraMap K E (slot n lr0 a (j / 512) (7168 + j % 512) -
    wordOf β (clearWord s l (j / 512) (j % 512)).toNat) else 0

theorem holds_iff (l : InnerStmt) {n c : ℕ} (hn : c ≤ n) (lr0 : ℕ) (a : Tab K) (u : E) :
    (linkAt s β c l u).Holds β n lr0 9 a ↔ ∑ j ∈ range (2 ^ (9 + c)),
      eqv (9 + c) (fun k => u ^ 2 ^ k) j * gapTable β s l n lr0 a j = 0 := by
  have e1 : ∀ i, ∑ j ∈ range (2 ^ 9), ∑ b : Fin 64, eqv n (linkAt s β c l u).pl i *
      (linkAt s β c l u).wt b j * bitE β (slot n lr0 a i (7168 + j)) b =
      eqv n (linkAt s β c l u).pl i * ∑ j ∈ range (2 ^ 9), eqv 9 (fun k => u ^ 2 ^ k) j *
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
    Front.sum_eqv_pad (P := (linkAt s β c l u).pl) (y := fun k => u ^ 2 ^ (9 + k)) hn
      (fun b hb => if_pos hb) (fun b hb _ => if_neg (by omega)), ← sub_eq_zero, pow_add,
    Front.sum_mul_range]
  refine Eq.congr_left ?_
  have e2 : (linkAt s β c l u).val = ∑ k ∈ range (2 ^ c), eqv c (fun i : ℕ => u ^ 2 ^ (9 + i)) k *
      ∑ x ∈ range (2 ^ 9), eqv 9 (fun i : ℕ => u ^ 2 ^ i) x *
        if IsClear x then algebraMap K E (wordOf β (clearWord s l k x).toNat) else 0 := by
    rw [show (2 : ℕ) ^ 9 = 512 by norm_num]; rfl
  rw [e2, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' : x < 2 ^ 9 := mem_range.1 hx
  have h1 : (2 ^ 9 * k + x) % 512 = x := by omega
  have h2 : (2 ^ 9 * k + x) / 512 = k := by omega
  rw [eqv_split 9 c _ k hx', gapTable, h1, h2]
  split
  · rw [map_sub]; ring
  · ring

theorem clear_slots (l : InnerStmt) (T : ℕ → ℕ → BitVec 64) :
    Clear s l T ↔ ∀ x < s.s0, ∀ y, IsClear y → Decode.blk (T x) y = clearWord s l x y := by
  constructor
  · intro h x hx y hy
    simp only [IsClear, mem_union, mem_Icc] at hy
    unfold clearWord
    generalize hρ : (2 * x + if y / 16 < 19 then 0 else 1) = ρ
    have h1 : ρ / 2 = x ∧ start ρ ≤ y ∧ y < start ρ + 96 := by
      unfold start; split_ifs at hρ <;> omega
    have := h ρ (by omega) (y - start ρ) (by omega)
    rw [h1.1, show start ρ + (y - start ρ) = y by omega] at this
    rw [this]
    simp only
    split_ifs <;> rfl
  · intro h ρ hρ y hy
    have h1 : (2 * (ρ / 2) + if (start ρ + y) / 16 < 19 then 0 else 1) = ρ := by
      unfold start; split_ifs <;> omega
    rw [h (ρ / 2) (by omega) _ (by simp only [IsClear, mem_union, mem_Icc, start]; omega), clearWord]
    simp only [h1, Nat.add_sub_cancel_left]
    split_ifs <;> rfl

theorem clear_iff (l : InnerStmt) {c : ℕ} (hc : s.s0 = 2 ^ c) (n lr0 : ℕ) (a : Tab K) :
    Clear s l (slots β n lr0 a) ↔ ∀ j < 2 ^ (9 + c), gapTable (E := E) β s l n lr0 a j = 0 := by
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
  rw [clear_slots, hc, pow_add, show (2 : ℕ) ^ 9 = 512 by norm_num]
  generalize 2 ^ c = C
  constructor
  · intro h j hj
    unfold gapTable
    split
    · rename_i hc
      exact (key _ _).1 (h (j / 512) (by omega) (j % 512) hc)
    · rfl
  · intro h k hk x hx
    have hx' : x < 512 := by
      simp only [IsClear, mem_union, mem_Icc] at hx; omega
    have := h (512 * k + x) (by omega)
    rw [gapTable, show (512 * k + x) % 512 = x by omega, show (512 * k + x) / 512 = k by omega,
      if_pos hx] at this
    exact (key _ _).2 this

theorem link_one : LinkOneStmt := by
  intro K E _ _ _ _ _ _ β s c l n lr0 κ a hc hn hκ hbad
  obtain ⟨P, hP, eP, zP⟩ := curve (9 + c) (gapTable (E := E) β s l n lr0 a)
  have h0 : P ≠ 0 := fun e => hbad ((clear_iff β s l hc n lr0 a).2 (zP e))
  refine doomed_draw_of {u : E | P.eval u = 0} ((Front.chance_roots P h0 hP.le).trans ?_)
    fun u hu => ?_
  · exact_mod_cast hκ
  · rw [doomed_ret, holds_iff β s l hn, ← eP]; exact hu

theorem link_one_live [Fintype E] {l : InnerStmt} {n lr0 c : ℕ} {a : Tab K} {δ : ℚ} (h0 : 0 ≤ δ)
    (hc : s.s0 = 2 ^ c) (hn : c ≤ n) (h1 : δ < 1) (h : Clear s l (slots β n lr0 a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun k : Link E => k.Holds β n lr0 9 a) (link1 s β c l) := by
  refine Complete.nd_draw Set.univ h0 (by rwa [Complete.chance_univ]) fun u _ => ?_
  rw [doomed_ret, not_not, holds_iff β s l hn]
  exact sum_eq_zero fun j hj => by
    rw [(clear_iff β s l hc n lr0 a).1 h j (mem_range.1 hj), mul_zero]

theorem link_weight : LinkWeightStmt := by
  intro K E _ _ _ _ _ β x s c l u ps pj hβ
  have e1 : ∀ b ∈ range 64, ∀ j, eqv 6 ps b * eqv 9 pj j * (linkAt s β c l u).wt b j =
      eqv 6 ps b * algebraMap K E x ^ b *
        if IsClear j then eqv 9 (fun k => u ^ 2 ^ k) j * eqv 9 pj j else 0 := fun b hb j => by
    by_cases hj : IsClear j
    · simp only [linkAt, dif_pos (And.intro (mem_range.1 hb) hj), if_pos hj, hβ, map_pow]; ring
    · simp [linkAt, hj]
  have e2 : ∑ b ∈ range 64, eqv 6 ps b * algebraMap K E x ^ b =
      ∏ k ∈ range 6, (1 + ps k * (1 + algebraMap K E x ^ 2 ^ k)) := sum_eqv_pow _ ps 6
  have e3 : ∀ G : ℕ → E, ∑ j ∈ range 512, G j = ∑ h ∈ range 32, ∑ i ∈ range (2 ^ 4), G (2 ^ 4 * h + i) :=
    fun G => by rw [← Front.sum_mul_range, show (2 : ℕ) ^ 4 * 32 = 512 by norm_num]
  have e4 : Icc 9 14 ∪ Icc 19 24 ⊆ range 32 := fun h hh => by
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

end Aggregate.Iop.Mod.FrontA
