import Sylvanite.Proof.Impl.NizkVerifyOff
/-! The tests of tail A on the lists of a whole transcript. -/
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
namespace Sylvanite.Impl
open Nizk TailA
variable {F K St X : Type} [Field F] [Field K] [Algebra F K] [DecidableEq F] [DecidableEq K] [Inhabited X]
  {m k l η e nz : ℕ} (T : TailA F K St X m k l η e nz) (x : ℕ → X)

theorem getD_chals {n i : ℕ} (h : i < n) : ((List.range n).map x).getD i default = x i := by simp [h]

omit [DecidableEq F] [DecidableEq K] [Inhabited X] in
theorem chalr_range : T.chalr ((List.range (T.μ + 3)).map x) =
    (List.range T.μ).map fun j => (T.decr (x (3 + j))).getD 0 := by
  unfold chalr
  rw [add_comm, List.range_add, List.map_append, List.drop_left' (by simp)]
  simp

theorem check_iff (st : St) (ms : List (Msg F K (k + l) η nz)) :
    T.iop.check st ms ((List.range (T.μ + 3)).map x) = true ↔ (T.decΓ (x 0)).isSome ∧
      T.front.zok st (getZ ms) = true ∧ (T.decγ (x 2)).isSome ∧
      (∀ j < T.μ, ∃ r, T.decr (x (3 + j)) = some r ∧ r ≠ 0 ∧ r ≠ 1) ∧
      T.final st ms ((List.range (T.μ + 3)).map x) = true := by
  have key : ∀ i < T.μ + 3, T.ok st (ms.take (i + 1)) (((List.range (T.μ + 3)).map x).take (i + 1)) =
      if i = 0 then (T.decΓ (x 0)).isSome else if i = 1 then T.front.zok st (getZ ms)
      else if i = 2 then (T.decγ (x 2)).isSome else match T.decr (x i) with
        | some r => decide (r ≠ 0 ∧ r ≠ 1)
        | none => false := fun i hi => by
    rw [← List.map_take, List.take_range, min_eq_left (by omega)]
    unfold ok
    have : ((List.range (i + 1)).map x).getLastD default = x i := by simp [List.range_succ]
    simp only [this, List.length_map, List.length_range, Nat.add_eq_right, Nat.reduceEqDiff]
    rcases i with _ | _ | _ | i
    · rfl
    · simp [getZ]
    · rfl
    · rfl
  simp only [Iop.check, iop, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h, hf⟩
    refine ⟨(key 0 (by omega)).symm.trans (h 0 (by omega)), (key 1 (by omega)).symm.trans (h 1 (by omega)),
      (key 2 (by omega)).symm.trans (h 2 (by omega)), fun j hj => ?_, hf⟩
    have := (key (3 + j) (by omega)).symm.trans (h (3 + j) (by omega))
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    split at this
    · exact ⟨_, ‹_›, of_decide_eq_true this⟩
    · cases this
  · rintro ⟨a, b, c, d, hf⟩
    refine ⟨fun i hi => ?_, hf⟩
    rw [key i hi]
    split_ifs with h0 h1 h2
    exacts [a, b, c, by
      obtain ⟨r, hr, h⟩ := d (i - 3) (by omega)
      rw [show 3 + (i - 3) = i by omega] at hr
      simp only [hr, decide_eq_true h]]

end Sylvanite.Impl
