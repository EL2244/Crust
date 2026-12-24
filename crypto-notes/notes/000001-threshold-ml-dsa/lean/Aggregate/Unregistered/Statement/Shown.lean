import Aggregate.RingForm.Statement.SampleData
import Aggregate.Unregistered.Statement.Sample
import Aggregate.Unregistered.Statement.SampleData

/-! # A witness at system 111, on an aggregate of the prover's code -/

namespace Aggregate.Unregistered.Sample
open Aggregate.Iop Aggregate.Hashed Aggregate.Honest.Sample

/-- The words of a list, and zero past its end. -/
def wordsAt (l : List UInt64) {n : ℕ} (i : Fin n) : Fin (2 ^ 64) := (l.getD i 0).toFin
/-- The submission: four keys with the message of the ring form's sample, system 111, and one inner proof for all four. -/
def sub : Sub := ⟨[key0, key1, key2, key3].map (·, RingForm.Sample.message), fun _ => wordsAt salt, wordsAt id,
  111 :: 15 :: Aggregate.Outer.bytesOf (shownWords.map (·.toFin))⟩

/-- Let these bytes be the list of system 111, and let its key and the commitment to the table of pairs be those of the sample. Then the check's tests
pass, the relation has a witness, and some prover, not the code's, is accepted. The list is free here, no signature is read, and `Honest.Registered.serves` gives a
table with this commitment. The script run/aggregate-sample-unregistered.sh proves this in the kernel at the list 109.trw. -/
def Shown (list : List UInt8) : Prop := ∀ ts key file P T, file 111 = list → key 111 = wordsAt systemKey →
  let F := fixed ts key file P
  F.top 6 T = wordsAt top → sub.Passes F ∧ (∃ w, (More.system F.Ms len).rel (sub.claim F T) w) ∧
    Completes (More.capped F.Ms len) (sub.claim F T) (2 ^ 34) (1 / 2 ^ 35)

end Aggregate.Unregistered.Sample
