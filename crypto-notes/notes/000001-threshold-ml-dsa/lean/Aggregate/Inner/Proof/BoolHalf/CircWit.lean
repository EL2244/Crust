import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Statement.MessageRows
import Aggregate.Inner.Statement.Basics
import Aggregate.Outer.Statement.FieldInstances
open Aggregate.Circuit.Rounds.Zerocheck Aggregate.Iop.Fields

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.Fields
open Aggregate.Circuit.Rounds.Circ.Slot.Each (remap pub eachCirc)

namespace Aggregate.Iop.Inner.BoolProof

theorem ofNat_wordNat (w : W) : BitVec.ofNat 64 (wordNat Fields.β (word w.toNat)) = w := by
  have h : ∀ (k v : ℕ), ∑ z : Fin k, 2 ^ (z : ℕ) * (if v.testBit z then 1 else 0) = v % 2 ^ k := by
    intro k v
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      rw [Nat.mod_pow_succ]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with e | e <;> simp [e]
  have e : wordNat Fields.β (word w.toNat) = w.toNat := by
    refine Eq.trans (sum_congr rfl fun z _ => ?_) ((h 64 w.toNat).trans (Nat.mod_eq_of_lt w.isLt))
    rw [bit_word]
    split_ifs <;> rfl
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem evalTerms_zero : ∀ l : List Term, evalTerms (fun _ => 0#64) l = 0#64
  | [] => rfl
  | t :: l => by
    rw [evalTerms, evalTerms_zero l]
    cases t <;> simp [Term.eval, rotl_zero_bv]

theorem zero_slot (c : CCirc) : (remap c (fun _ _ => 0) fun _ => 0).check fun _ => 0 := by
  refine ⟨fun u hu r hr => ?_, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hu
    have s0 : ∀ a t, state a (fun _ => (0 : W)) t = fun _ _ _ => false := fun a t => by
      funext x y s; simp [state]
    have p0 : Call.prev ⟨c.units[i].t0, c.units[i].rc.map fun _ => 0,
        fun l => ⟨(c.units[i].input l).terms, 0⟩⟩ c.tl (fun _ => 0) r = fun _ _ _ => false := by
      unfold Call.prev
      split_ifs
      · funext x y s; simp [Call.inp, WordExpr.eval, evalTerms_zero]
      · exact s0 _ _
    show state c.tl _ _ = rnd (Call.prev _ c.tl _ r) _
    rw [p0, s0, List.getElem_map]
    funext x y s
    simp [rnd, Zerocheck.iota, chiStep, Zerocheck.lin, piStep, Zerocheck.rho, theta, colPar, rcBit]
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hg
    simp [GenRow.Ok, WordExpr.eval, evalTerms_zero]

end Aggregate.Iop.Inner.BoolProof
