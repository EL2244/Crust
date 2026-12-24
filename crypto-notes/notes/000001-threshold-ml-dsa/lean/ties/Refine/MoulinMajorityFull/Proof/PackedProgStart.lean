import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.PackedProgStartBase
import Refine.MoulinMajorityFull.Proof.PackedProgStartRecords
open Refine.MoulinMajorityFull.Prog.Round Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

theorem dealt_make (a : Usize) : Prog.dealtOf (Array.make 2#usize [a, 0#usize] (by simp)) = fun b => if b then 0 else a.val := by
  funext b; cases b <;> simp [Prog.dealtOf]
theorem dealt_make' (a : Usize) : Prog.dealtOf (Array.make 2#usize [0#usize, a] (by simp)) = fun b => if b then a.val else 0 := by
  funext b; cases b <;> simp [Prog.dealtOf]

theorem dealtVal_lastFirst (b : Bool) (P values : List field.Fp) (cnt first : ℕ) (vals : ℕ → Fp)
    (hv : values.map fpOf = (List.range cnt).map vals) (hf : first ≤ cnt) (hP : P = values.drop first ++ values.take first)
    (d : Bool → ℕ) (hd : d b = cnt ∧ d (!b) = 0) (w : ℕ) :
    Prog.dealtVal d (Prog.ptsOf P d) w =
      Prog.dealtVal d (fun b' j => if b' = b then vals (lastFirst cnt first j) else 0) w := by
  have hl : values.length = cnt := by simpa using congrArg List.length hv
  have hget : ∀ i < cnt, fpOf (values.getD i 0#u64) = vals i := by
    intro i hi
    have := congrArg (fun l => l.getD i 0) hv
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, hl, hi] using this
  have hdl : (values.drop first).length = cnt - first := by simp [hl]
  have hPget : ∀ w < cnt, fpOf (P.getD w 0#u64) = vals (lastFirst cnt first w) := by
    intro w hw
    rw [hP]
    unfold lastFirst
    by_cases h2 : w < cnt - first
    · rw [if_pos h2, List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop,
        ← List.getD_eq_getElem?_getD, hget _ (by omega)]
    · rw [if_neg h2, List.getD_append_right _ _ _ _ (by omega), hdl, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, hget _ (by omega)]
  cases b
  · have hd0 : d false = cnt := hd.1
    have hd1 : d true = 0 := hd.2
    simp only [Prog.dealtVal, Prog.ptsOf, hd0, hd1, Nat.add_zero, Bool.false_eq_true, if_false, Nat.zero_add, if_true]
    by_cases h1 : w < cnt
    · have := hPget w h1
      rw [List.getD_eq_getElem?_getD] at this
      simp [h1, this]
    · simp [h1]
  · have hd0 : d false = 0 := hd.2
    have hd1 : d true = cnt := hd.1
    simp only [Prog.dealtVal, Prog.ptsOf, hd0, hd1, Nat.zero_add, if_true, Nat.sub_zero]
    by_cases h1 : w < cnt
    · have := hPget w h1
      rw [List.getD_eq_getElem?_getD] at this
      simp [h1, this]
    · simp [h1]

theorem prog_start_spec (hw : System.Platform.numBits = 64) (b holds : Bool) (values : secret.Secret (alloc.vec.Vec field.Fp))
    (signs room : Usize) (dealt : Array Usize 2#usize) (firstR : Result Usize) (cnt first : ℕ) (vals : ℕ → Fp)
    (hv : wordsP values = if holds then (List.range cnt).map vals else []) (hok : OkP values) (hc : 0 < cnt)
    (hfR : firstR ⦃ i => i.val = first ⦄) (hf : first ≤ cnt) (hd : Prog.dealtOf dealt b = cnt ∧ Prog.dealtOf dealt (!b) = 0)
    (pre : Prog.PreStart signs.val (Prog.dealtOf dealt)) :
    (if (values : alloc.vec.Vec field.Fp).val.isEmpty = true then program.Program.public signs dealt room
     else do
       let i ← firstR
       let s1 ← packed.program.last_first (alloc.vec.Vec.deref values) i
       program.Program.new s1 signs dealt room) ⦃ c =>
      Prog.Is c (Prog.start (!holds) (fun b' j => if b' = b then vals (lastFirst cnt first j) else 0) signs.val (Prog.dealtOf dealt)) ∧
      (∀ r ∈ c.claims.val, 0 < r.len.val) ∧ c.claims.val.map (·.len.val) = (if signs.val = 0 then [] else [signs.val]) ∧
      c.claims.val.map (·.per.val) = (if signs.val = 0 then [] else [1]) ⦄ := by
  have hl : (values : alloc.vec.Vec field.Fp).val.length = if holds then cnt else 0 := by
    have := congrArg List.length hv; split_ifs at this ⊢ <;> simpa [wordsP] using this
  cases holds
  · have he : (values : alloc.vec.Vec field.Fp).val = [] := by simpa using hl
    simp only [he, List.isEmpty_nil, if_true]
    exact public_records_spec hw signs room dealt pre _
  · have hne : (values : alloc.vec.Vec field.Fp).val.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff_exists_mem]
      have hl' : (values : alloc.vec.Vec field.Fp).val.length = cnt := by simpa using hl
      exact ⟨_, List.getElem_mem (by omega : 0 < _)⟩
    simp only [hne, Bool.false_eq_true, if_false]
    step with hfR as ⟨i, hi⟩
    have hl' : (values : alloc.vec.Vec field.Fp).val.length = cnt := by simpa using hl
    have hder : (alloc.vec.Vec.deref (values : alloc.vec.Vec field.Fp)).val = (values : alloc.vec.Vec field.Fp).val :=
      Prog.Vec.deref_val _
    have hif : i.val ≤ cnt := hi ▸ hf
    step with last_first_spec (alloc.vec.Vec.deref values) i (by rw [hder]; omega) as ⟨s1, hs1⟩
    rw [hder] at hs1
    have hs1l : (s1 : alloc.vec.Vec field.Fp).val.length = Prog.dealtOf dealt false + Prog.dealtOf dealt true := by
      rw [hs1]
      have hd' := hd
      cases b <;> simp only [Bool.not_false, Bool.not_true] at hd' <;>
        simp [hl', hd'.1, hd'.2, Nat.min_eq_left hif] <;> omega
    have hs1ok : ∀ x ∈ (s1 : alloc.vec.Vec field.Fp).val, FpOk x := by
      rw [hs1]; intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hok x (List.mem_of_mem_drop hx)
      · exact hok x (List.mem_of_mem_take hx)
    step with new_records_spec hw s1 signs room dealt pre hs1l hs1ok as ⟨c, hc1, hc2, hc3, hc4⟩
    refine ⟨?_, hc2, hc3, hc4⟩
    have hvals : (values : alloc.vec.Vec field.Fp).val.map fpOf = (List.range cnt).map vals := by
      simpa [wordsP] using hv
    rw [start_congr false _ _ fun w => dealtVal_lastFirst b _ _ cnt first vals hvals hf (by rw [hs1, hi])
      (Prog.dealtOf dealt) hd w] at hc1
    exact hc1

end Refine.MoulinMajorityFull.Packed
