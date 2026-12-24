import Rime.Mldsa87.Model.Functions
import Rime.Proof.Functions
namespace Rime.Mldsa87
open Finset Function
open Common (q Fq Vec unif)
theorem Wide.xor_comm (a b : Wide) : a.xor b = b.xor a := funext fun _ => Fin.ext (Nat.xor_comm ..)
@[simp] theorem Wide.xor_xor (a b : Wide) : Wide.xor (Wide.xor a b) b = a :=
  funext fun _ => Fin.ext (by simp [Wide.xor])
@[simp] theorem Wide.xor_xor_left (a b : Wide) : Wide.xor a (Wide.xor a b) = b := by
  rw [Wide.xor_comm, Wide.xor_comm a b, Wide.xor_xor]
theorem Wide.of_val (v : Vec 8 Fq) (i) : (Wide.of v i).val = (v i).val :=
  Nat.mod_eq_of_lt ((val_lt_q _).trans (by norm_num [q]))
@[simp] theorem Wide.read_of (v : Vec 8 Fq) : Wide.read (Wide.of v) = some v := by
  unfold Wide.read
  rw [if_pos fun i => by rw [Wide.of_val]; exact val_lt_q _]
  exact congrArg some (funext fun i => by rw [Wide.of_val, ZMod.natCast_zmod_val])
theorem Wide.of_injective : Injective Wide.of := fun a b h => by simpa using congrArg Wide.read h
end Rime.Mldsa87
