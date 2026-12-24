import Refine.RimeEarned.Proof.Pieces.Base
import Rime.Witness.Live.SampBase
/-! # Row 5, its sets, and streams on which its draws are zero -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Toy
open Classical Rust Fips204 Finset RimeCapped
open RimeCappedAny (holding)
open Rime.Live (zeroBits)
open Rime.Lemmas.Sampler (Blk blk ladder ladSum half magOf)
set_option maxRecDepth 100000

/-! ## Sets -/
section
variable {ρ : Row} {i j l m : ℕ}
theorem mem_held : m ∈ ρ.held i ↔ m < ρ.holders.length ∧ i ∈ ρ.holders[m]! := by simp [Row.held, holding]
theorem holder_in (h : m < ρ.holders.length) (hl : l ∈ ρ.holders[m]!) : l ∈ List.range' 1 ρ.N := by
  rw [getElem!_pos ρ.holders m h] at hl
  exact ((Picks.mem_subsets _ _ _).1 (List.getElem_mem h)).1.subset hl
theorem dealt_held (h : m ∈ ρ.dealt i l) : m ∈ ρ.held i := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  exact mem_held.2 ⟨(mem_held.1 a).1, List.mem_of_mem_head? (of_decide_eq_true b).2⟩
theorem dealt_self : ρ.dealt i i = [] := List.filter_eq_nil_iff.2 fun _ _ h => (of_decide_eq_true h).1 rfl
theorem dealt_le : (ρ.dealt i l).length ≤ (ρ.held l).length := List.length_filter_le _ _
theorem head_in (h : m ∈ ρ.held i) : ρ.holders[m]!.head? = some ρ.holders[m]!.head! := by
  cases e : ρ.holders[m]! with
  | nil => have := (mem_held.1 h).2; rw [e] at this; cases this
  | cons a t => rfl
theorem erase_sum (f : ℕ → ℕ) (h : i ∈ List.range' 1 ρ.N) (z : f i = 0) :
    (((List.range' 1 ρ.N).erase i).map f).sum = ((List.range' 1 ρ.N).map f).sum := by
  rw [((List.perm_cons_erase h).map f).sum_eq, List.map_cons, List.sum_cons, z, Nat.zero_add]
theorem below_sum (f : ℕ → ℕ) (a : 1 ≤ i) (b : i ≤ ρ.N) :
    ((List.range' 1 (i - 1)).map f).sum + f i ≤ ((List.range' 1 ρ.N).map f).sum := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, e⟩ : ∃ r, ρ.N = n + 1 + r := ⟨ρ.N - (n + 1), by omega⟩
  rw [e, ← List.range'_append_1, List.map_append, List.sum_append, List.range'_concat, List.map_append, List.sum_append]
  simp [Nat.add_comm 1 n]
end

/-! ## The row -/
def five : Row := RimeEarned.rows[2]'(by decide)
theorem five_mem : five ∈ RimeEarned.rows := List.getElem_mem _
theorem five_find : Row.find 5 = some five := rfl
@[simp] theorem five_N : five.N = 10 := rfl
@[simp] theorem five_l : five.l = 5 := rfl
@[simp] theorem five_k : five.k = 6 := rfl
@[simp] theorem five_nP : five.nP = 1536 := rfl
theorem five_facts : five.number = 5 ∧ five.kind = .pieces ∧ five.nc ≠ 0 ∧
    1 ≤ five.X1 ∧ 1 ≤ five.X2 ∧ five.den / 2 / five.den = 0 := by decide +kernel
theorem held_le' (i : ℕ) : (five.held i).length ≤ 84 := (held_le five i).trans (by decide)

/-! ## Draws -/
/-- The bytes of equal strings of 680 bytes with the bits b. -/
def stream (b : ℕ → Bool) (y : ℕ) : Fin 256 := .ofNat 256 (Nat.ofBits fun t : Fin 8 => b (8 * (y % 680) + t))
/-- Bits on which each lane is zero at the variances for v. -/
def bits (v : ℕ) : ℕ → Bool := zeroBits (ladder (v * five.P1) 256) (ladder (v * five.P2) 256)
def Calm (v : ℕ) : Prop := let m₁ := ladder (v * five.P1) 256; let m₂ := ladder (v * five.P2) 256
  (∀ B ∈ [blk (v * five.P1) 256, blk (v * five.P2) 256], B.thr.getD 0 0 = 0 ∧ B.al.getD 0 0 = 0) ∧
  (∀ g < 44, Gauss.index 44 (bits v) g = 0 ∧ Gauss.high 44 (bits v) g = 1) ∧
  (∀ g < 20, ladSum m₁ (fun r => bits v (48 * 44 + 177 + 20 * r + g)) = half m₁) ∧
  ∀ g < 24, ladSum m₂ (fun r => bits v (48 * 44 + 177 + 20 * m₁.sum + 24 * r + g)) = half m₂
theorem calm_piece : Calm 1286 := by unfold Calm; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem calm_one : Calm 5141 := by unfold Calm; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem calm_two : Calm 3872 := by unfold Calm; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem calm_three : Calm 4996 := by unfold Calm; dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem calm_group {n : ℕ} (h : n < five.groups.length) : Calm (five.v five.groups[n]!.length) := by
  rw [getElem!_pos five.groups n h]
  obtain ⟨s, hs, m⟩ := List.mem_flatMap.1 (List.getElem_mem h)
  rw [((Picks.mem_subsets _ _ _).1 m).2]
  have : ∀ s ∈ five.sizes, five.v s.k = 5141 ∨ five.v s.k = 3872 ∨ five.v s.k = 4996 := by decide +kernel
  obtain e | e | e := this s hs <;> rw [e]
  exacts [calm_one, calm_two, calm_three]
theorem lane_zero {X : ℕ → Bool} {B : Blk} {g : ℕ} (h : B.thr.getD 0 0 = 0 ∧ B.al.getD 0 0 = 0)
    (e : Gauss.index 44 X g = 0 ∧ Gauss.high 44 X g = 1) :
    Gauss.tied 44 X B g = false ∧ ∀ rung, ladSum B.m rung = half B.m → Gauss.lane 44 X B g rung = 0 := by
  refine ⟨by rw [Gauss.tied, e.1, e.2, h.1]; decide, fun rung c => ?_⟩
  rw [Gauss.lane, magOf, e.1, h.2, ite_self, c]; simp
theorem blk_m (a b : ℕ) : (blk a b).m = ladder a b := rfl
/-- The vector is zero on both parts. -/
def Nil (x : ℕ → ℤ) : Prop := ∀ p < 2816, x p = 0
attribute [local irreducible] blk ladSum half Gauss.lane Gauss.tied zeroBits
theorem drawn_zero {v : ℕ} (h : Calm v) : ∃ y, five.gaussian v (stream (bits v)) = some y ∧ Nil y := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold Row.gaussian
  rw [five_l, five_k]
  extract_lets per B₁ B₂ X
  have eX (i : ℕ) (hi : i < 64) : X i = bits v := funext fun p => by
    simp only [X, show per = 5 from rfl]
    by_cases c : p < 5440
    · have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have := Nat.ofBits_lt_two_pow fun t : Fin 8 => bits v (8 * ((136 * 5 * i + p / 8) % 680) + t)
      rw [decide_eq_true ⟨hi, by omega⟩, Bool.true_and]
      simp only [stream, Fin.ofNat]
      rw [Nat.mod_eq_of_lt this, Nat.testBit_ofBits_lt _ _ h8]
      congr 1; simp only; omega
    · rw [decide_eq_false (by omega), Bool.false_and, bits]
      unfold zeroBits; exact (if_pos (by omega)).symm
  have b₁ := h₁ B₁ (.head _)
  have b₂ := h₁ B₂ (.tail _ (.head _))
  rw [← blk_m] at h₃ h₄
  rw [← blk_m (v * five.P1)] at h₄
  change ∀ g < 20, ladSum B₁.m _ = half B₁.m at h₃
  change ∀ g < 24, ladSum B₂.m (fun r => bits v (48 * 44 + 177 + 20 * B₁.m.sum + 24 * r + g)) = half B₂.m at h₄
  clear_value X B₁ B₂
  have f : Gauss.fails 5 6 X B₁ B₂ = false := List.any_eq_false.2 fun i hi => by
    rw [eX i (List.mem_range.1 hi), List.filter_eq_nil_iff.2 fun g hg => by
      rw [Bool.not_eq_true]
      refine (lane_zero ?_ (h₂ g (List.mem_range.1 hg))).1
      split <;> assumption]
    decide
  refine ⟨_, if_neg (by rw [f]; decide), fun p hp => ?_⟩
  have e := eX (p % 256 % 64) (Nat.mod_lt _ (by norm_num))
  split
  · rw [Gauss.first, e]
    exact (lane_zero b₁ (h₂ _ (by omega))).2 _ (h₃ _ (by omega))
  · rw [Gauss.second, e]
    exact (lane_zero b₂ (h₂ _ (by omega))).2 _ (h₄ _ (by omega))
end Refine.RimeEarned.Pieces.Toy
