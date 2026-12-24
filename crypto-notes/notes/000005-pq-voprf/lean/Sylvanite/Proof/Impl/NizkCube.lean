import Sylvanite.Proof.Impl.Ntt
import Sylvanite.Proof.Math.Nizk.Cube
import Sylvanite.Proof.Impl.Merkle
import Sylvanite.Gen.NizkA
/-! The points of the cube. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk

theorem shl32 (n : U32) (h : n.val ≤ 11) : (1#usize <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val ⦄ :=
  Merkle.shl_spec n (by omega)

theorem pow_le_2048 {n : ℕ} (h : n ≤ 11) : 2 ^ n ≤ 2048 :=
  (Nat.pow_le_pow_right (by norm_num) h).trans (by norm_num)

theorem cast_u32 (j : U32) : (UScalar.cast .Usize j).val = j.val := by
  have := usize_max_ge
  apply UScalar.cast_val_mod_pow_greater_numBits_eq
  simp only [UScalarTy.U32_numBits_eq, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> omega

@[step] theorem reserved_spec (mu : U32) (i : Usize) (h1 : 1 ≤ mu.val) (h2 : mu.val ≤ 11) :
    nizk_a.reserved mu i ⦃ r => r.val = (reserved mu.val i.val).getD (2 * mu.val) ⦄ := by
  unfold nizk_a.reserved nizk_a.reserved_loop
  have hp := pow_le_2048 h2
  have h0 : 0 < 2 ^ mu.val := by positivity
  have := usize_max_ge
  step with shl32 as ⟨n, hn⟩
  step as ⟨f, hf⟩
  split
  · rename_i hi; simp [hi, reserved_zero]
  split
  · rename_i hi; simp only [WP.spec_ok]; rw [hi, hf, hn, reserved_top h1]; rfl
  rename_i hi0 hif
  have hi0 : i.val ≠ 0 := fun h => hi0 (UScalar.eq_of_val_eq h)
  have hif : i.val ≠ 2 ^ mu.val - 1 := fun h => hif (UScalar.eq_of_val_eq (by omega))
  simp only [lift, bind_tc_ok]
  have := cast_u32 mu
  step as ⟨o, ho⟩
  apply loop.spec_decr_nat (fun (p : Usize × U32) => mu.val - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ mu.val ∧ p.1.val = match reserved mu.val i.val with
      | some c => if c < 2 * p.2.val then c else 2 * mu.val
      | none => 2 * mu.val)
  · rintro ⟨out, j⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    unfold nizk_a.reserved_loop.body
    split
    · have hj : j.val < mu.val := by scalar_tac
      have hc := cast_u32 j
      step as ⟨d, hd⟩
      step with shl32 as ⟨u, hu⟩
      have hu2 : 2 * 2 ^ (mu.val - j.val) ≤ 2 ^ mu.val := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hu0 : 0 < 2 ^ (mu.val - j.val) := by positivity
      rw [hd] at hu
      simp only [lift, bind_tc_ok]
      split
      · rename_i e
        step as ⟨x, hx⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hj1]
        rw [e, hu, reserved_unit a1 hj]; simp; omega
      · rename_i e
        have e : i.val ≠ 2 ^ (mu.val - j.val) := fun h => e (UScalar.eq_of_val_eq (by omega))
        simp only [bind_assoc]
        step as ⟨v, hv⟩
        split
        · rename_i e'
          simp only [bind_assoc]
          step as ⟨x, hx⟩
          step as ⟨y, hy⟩
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hj1]
          rw [e', hv, hf, hn, hu, reserved_compl a1 hj]; dsimp only; rw [if_pos (by omega)]; omega
        · rename_i e'
          have e' : i.val ≠ 2 ^ mu.val - 1 - 2 ^ (mu.val - j.val) :=
            fun h => e' (UScalar.eq_of_val_eq (by omega))
          simp only [bind_tc_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hj1]
          rw [a3]
          cases hr : reserved mu.val i.val with
          | none => rfl
          | some c =>
            have : c ≠ 2 * j.val ∧ c ≠ 2 * j.val + 1 := by
              rcases reserved_cases hr with h | h | ⟨j', _, _, h | h⟩
              · omega
              · omega
              · refine ⟨fun h' => e ?_, by omega⟩
                obtain rfl : j' = j.val := by omega
                exact h.1
              · refine ⟨by omega, fun h' => e' ?_⟩
                obtain rfl : j' = j.val := by omega
                exact h.1
            simp only; split_ifs <;> omega
    · have : j.val = mu.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [a3]
      cases hr : reserved mu.val i.val with
      | none => rfl
      | some c => have := reserved_lt h1 hr; simp; omega
  · refine ⟨by simp, by simpa using h1, ?_⟩
    dsimp only
    cases hr : reserved mu.val i.val with
    | none => simp; omega
    | some c =>
      have : 2 ≤ c := by rcases reserved_cases hr with h | h | ⟨j', _, _, h | h⟩ <;> omega
      simp; rw [if_neg (by omega)]; omega

@[step] theorem slots_spec (mu : U32) (m : Usize) (h1 : 1 ≤ mu.val) (h2 : mu.val ≤ 11)
    (hm : m.val + 2 * mu.val ≤ 2 ^ mu.val) :
    nizk_a.slots mu m ⦃ r => r.val.length = m.val ∧ ∀ i < m.val, r.val[i]!.val = slot mu.val i ⦄ := by
  unfold nizk_a.slots nizk_a.slots_loop
  have hp := pow_le_2048 h2
  have := usize_max_ge
  have hc := cast_u32 mu
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Usize × Usize) => 2 ^ mu.val - p.2.val)
    (fun p => p.2.val ≤ 2 ^ mu.val ∧ p.1.val.map (·.val) =
      ((List.range p.2.val).filter fun i => (reserved mu.val i).isNone).take m.val)
  · rintro ⟨out, i⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have hl := congrArg List.length a2
    simp only [List.length_map, List.length_take] at hl
    unfold nizk_a.slots_loop.body
    step with shl32 as ⟨n, hn⟩
    split
    · have hi : i.val < 2 ^ mu.val := by scalar_tac
      simp only [lift, bind_tc_ok]
      split
      · have hlt : out.val.length < m.val := by scalar_tac
        simp only [bind_assoc]
        step as ⟨c, hc'⟩
        step as ⟨t, ht⟩
        rw [List.take_of_length_le (by omega)] at a2
        split
        · rename_i e
          have : (reserved mu.val i.val).isNone := by
            cases hr : reserved mu.val i.val with
            | none => rfl
            | some c' => have := reserved_lt h1 hr; rw [hr] at hc'; simp at hc'; scalar_tac
          step as ⟨o1, ho1⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi1, List.range_succ, List.filter_append, ← a2, ho1, List.take_of_length_le (by
            simp only [List.length_append, List.length_map, List.filter_cons, this]; simp; omega)]
          simp [this]
        · rename_i e
          have : ¬ (reserved mu.val i.val).isNone := by
            intro h; rw [Option.isNone_iff_eq_none.1 h] at hc'
            exact e (UScalar.eq_of_val_eq (by simp at hc'; omega))
          simp only [bind_tc_ok]
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hi1, List.range_succ, List.filter_append, ← a2]
          simp only [List.filter_cons, this]
          simp; omega
      · have hlt : ¬ out.val.length < m.val := by scalar_tac
        simp only [bind_tc_ok]
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1, List.range_succ, List.filter_append, List.take_append_of_le_length (by omega), a2]
    · have : i.val = 2 ^ mu.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at a2 hl
      have h3 := length_unreserved h1
      refine ⟨by omega, fun j hj => ?_⟩
      have := congrArg (·.getD j 0) a2
      rw [getElem!_pos _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj, if_true] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa [slot] using this
  · simp [alloc.vec.Vec.with_capacity]

/-- The reserved point with column `c`. -/
def resPoint (μ c : ℕ) : ℕ :=
  if c = 0 then 0 else if c % 2 = 0 then 2 ^ (μ - c / 2) else if c = 1 then 2 ^ μ - 1
  else 2 ^ μ - 1 - 2 ^ (μ - c / 2)

theorem resPoint_lt {μ c : ℕ} (h1 : 1 ≤ μ) (hc : c < 2 * μ) : resPoint μ c < 2 ^ μ := by
  have : 0 < 2 ^ μ := by positivity
  unfold resPoint; split_ifs
  · omega
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · omega
  · exact (Nat.sub_le _ _).trans_lt (by omega)

theorem reserved_iff {μ i c : ℕ} (h1 : 1 ≤ μ) : reserved μ i = some c ↔ c < 2 * μ ∧ i = resPoint μ c := by
  constructor
  · intro h
    refine ⟨reserved_lt h1 h, ?_⟩
    unfold resPoint
    rcases reserved_cases h with h | h | ⟨j, _, _, h | h⟩
    · simp [h]
    · simp [h]
    · rw [if_neg (by omega), if_pos (by omega), h.1]; congr 2; omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h.1]; congr 3; omega
  · rintro ⟨hc, rfl⟩
    unfold resPoint; split_ifs with a b d
    · rw [a, reserved_zero]
    · rw [reserved_unit (by omega) (by omega)]; congr 1; omega
    · rw [d, reserved_top h1]
    · rw [reserved_compl (by omega) (by omega)]; congr 1; omega

@[step] theorem reserved_points_spec (mu : U32) (h1 : 1 ≤ mu.val) (h2 : mu.val ≤ 11) :
    nizk_a.reserved_points mu ⦃ r => r.val.length = 2 * mu.val ∧
      ∀ c < 2 * mu.val, r.val[c]!.val = resPoint mu.val c ⦄ := by
  unfold nizk_a.reserved_points nizk_a.reserved_points_loop
  have hp := pow_le_2048 h2
  have h0 : 0 < 2 ^ mu.val := by positivity
  have := usize_max_ge
  have hc := cast_u32 mu
  step with shl32 as ⟨n, hn⟩
  step as ⟨f, hf⟩
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht⟩
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨o1, ho1⟩
  step as ⟨o2, ho2⟩
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Usize × U32) => mu.val - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ mu.val ∧
      p.1.val.map (·.val) = (List.range (2 * p.2.val)).map (resPoint mu.val))
  · rintro ⟨out, j⟩ ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3 ⊢
    have hl := congrArg List.length a3
    simp only [List.length_map, List.length_range] at hl
    unfold nizk_a.reserved_points_loop.body
    split
    · have hj : j.val < mu.val := by scalar_tac
      step as ⟨d, hd⟩
      step with shl32 as ⟨u, hu⟩
      have hu2 : 2 * 2 ^ (mu.val - j.val) ≤ 2 ^ mu.val := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hu0 : 0 < 2 ^ (mu.val - j.val) := by positivity
      rw [hd] at hu
      step as ⟨p1, hp1⟩
      step as ⟨v, hv⟩
      step as ⟨p2, hp2⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hj1, mul_add, mul_one, List.range_succ, List.range_succ, hp2, hp1]
      simp only [List.map_append, a3, List.map_cons, List.map_nil, hv, hu, hf, hn]
      congr 2
      · congr 1; unfold resPoint; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
      · unfold resPoint; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 3; omega
    · have : j.val = mu.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at a3 hl
      refine ⟨hl, fun c hc => ?_⟩
      have := congrArg (·[c]?) a3
      rw [getElem!_pos _ _ (by omega)]
      simp only [List.getElem?_map, List.getElem?_range hc] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      simpa using this
  · refine ⟨by simp, by simpa using h1, ?_⟩
    simp [ho2, ho1, hf, hn, List.range_succ, resPoint]

end Sylvanite.Impl
