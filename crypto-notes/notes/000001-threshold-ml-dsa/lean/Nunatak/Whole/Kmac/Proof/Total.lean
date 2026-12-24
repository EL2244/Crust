import Nunatak.Whole.Kmac.Proof.Join
import Nunatak.Whole.Kmac.Proof.Asks
/-! # The queries of the solvers that the forgery bounds name -/
noncomputable section
namespace Nunatak.Whole.Kmac
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine

theorem fewer : Fewer := fun _ _ X Y _ _ _ _ f S m n h => by
  have l {A B : Type} [Fintype B] [Nonempty B] (T : A → Option B) (a : A) :
      (Suite.lookup T a : Prog (Empty ⊕ X) (Two (fun _ => Unit) fun _ => Y) _).Calls Sum.isRight 0 := by
    unfold Suite.lookup; split
    · trivial
    · exact fun _ => trivial
  rw [← one_mul n]
  refine .map (Prog.Calls.serve (fun x s => ?_) h _)
  rcases x with e | y
  · exact e.elim
  simp only [around1]
  split_ifs
  · exact .map ((l _ _).mono (Nat.zero_le _))
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact .map ((l _ _).mono (Nat.zero_le _))
theorem askReads : AskReads := fun H expandA F M L C Fw c O α RO a s piece keys p N h =>
  ⟨((batches_reads c Fw H expandA C (r := Sum.isLeft) (a := 1) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl) a s piece keys h).of_le
      (by rintro (_ | _ | _) g <;> exact g)).mono (by omega),
    ((batches_reads c Fw H expandA C (r := Sum.isRight) (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) a s piece keys h).of_le
      (by rintro (_ | _ | _) g <;> exact g)).mono (by omega)⟩
theorem handedReads : HandedReads := fun H expandA _ _ e e' _ C Fw c _ _ _ k u v _ _ bytes link off h =>
  handed_reads c e e' Fw H expandA C bytes link k u v off h
theorem runReads : RunReads := fun H expandA _ _ _ _ e e' _ C Fw prf c strong B j _ h =>
  (oneRun_reads c e e' Fw H expandA C prf strong j B h).of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
theorem total : Total := fun H expandA G κ F M e e' L C ι K c strong B j b sign m h => by
  intro prf A
  have s : A.Calls (fun x => x matches .inr (.start _)) 1 :=
    (((others_starts c expandA prf j _ []).mono (by simp)).map (f := Prod.fst)).of_le (by rintro (_ | _ | _ | _ | _ | _) g <;> exact g)
  have := queries G κ L ι prf c expandA A 1 _ sign s (runReads H expandA G κ F M e e' L C _ prf c strong B j _ h.2.2.2.2.1)
  exact ⟨fewer _ _ _ _ K _ m _ this.1, fewer _ _ _ _ K _ m _ this.2⟩
end Nunatak.Whole.Kmac
