import Refine.MoulinMajorityFull.Proof.Quorum
import Rust.MoulinMajorityFull.Funs.Wire
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

def isNewSide : Side → Bool | .New => true | _ => false
def isSigners : Side → Bool | .Signers => true | _ => false
def readersOf (cs : List wire.Field) : Side :=
  if !cs.isEmpty && cs.all (isNewSide ·.to) then .New else if !cs.isEmpty && cs.all (isSigners ·.to) then .Signers else .All

@[step] theorem wire_readers_spec (cs : Slice wire.Field) : wire.readers cs ⦃ s => s = readersOf cs.val ⦄ := by
  unfold wire.readers
  have he : core.slice.Slice.is_empty cs = ok cs.val.isEmpty := by
    simp only [core.slice.Slice.is_empty]
    congr 1
    rcases h : cs.val with _ | ⟨a, l⟩ <;> simp [h]
  simp only [he, bind_tc_ok]
  refine spec_bind (Pₘ := fun b => b.1 = (!cs.val.isEmpty && cs.val.all (isNewSide ·.to)) ∧
    b.2 = (!cs.val.isEmpty && cs.val.all (isSigners ·.to))) ?_ ?_
  · unfold wire.readers_loop
    refine loop.spec_decr_nat (fun x => cs.val.length - x.2.2.val) (fun x => x.2.2.val ≤ cs.val.length ∧
      x.1 = (!cs.val.isEmpty && (cs.val.take x.2.2.val).all (isNewSide ·.to)) ∧
      x.2.1 = (!cs.val.isEmpty && (cs.val.take x.2.2.val).all (isSigners ·.to))) _ _ _ ?_ ⟨by simp, by cases cs.val <;> simp⟩
    rintro ⟨b, k, i⟩ ⟨a1, a2, a3⟩
    unfold wire.readers_loop.body
    dsimp only at *
    split
    · rename_i hi
      have hi' : i.val < cs.val.length := by scalar_tac
      have e : List.take (i.val + 1) cs.val = List.take i.val cs.val ++ [cs.val[i.val]] :=
        List.take_succ_eq_append_getElem hi'
      obtain ⟨f, ef, hf⟩ := spec_imp_exists (Slice.index_usize_spec cs i hi')
      obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hj' : j.val = i.val + 1 := hj
      have k1 : (!cs.val.isEmpty && (cs.val.take j.val).all (isNewSide ·.to)) = (b && isNewSide f.to) := by
        rw [hj', e, List.all_append, ← Bool.and_assoc, ← a2, hf]; simp
      have k2 : (!cs.val.isEmpty && (cs.val.take j.val).all (isSigners ·.to)) = (k && isSigners f.to) := by
        rw [hj', e, List.all_append, ← Bool.and_assoc, ← a3, hf]; simp
      clear a2 a3
      simp only [ef, ej, bind_tc_ok]
      cases b <;> cases k <;> cases hto : f.to <;> rw [hto] at k1 k2 <;>
        simp only [bind_tc_ok, Bool.false_eq_true, if_false, if_true, spec_ok] <;> exact ⟨⟨by omega, k1.symm, k2.symm⟩, by omega⟩
    · rename_i hi
      have : i.val = cs.val.length := by scalar_tac
      simp only [spec_ok]
      rw [a2, a3, this, List.take_length]; exact ⟨rfl, rfl⟩
  · rintro ⟨b, k⟩ ⟨hb, hk⟩
    unfold readersOf
    rw [← hb, ← hk]
    cases b <;> cases k <;> simp
end Refine.MoulinMajorityFull
