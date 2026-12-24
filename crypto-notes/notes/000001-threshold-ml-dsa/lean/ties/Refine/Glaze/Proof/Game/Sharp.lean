import Refine.Glaze.Statement.GameSharp
import Refine.Glaze.Proof.Game.Precise
import Refine.Glaze.Proof.Tables.Sharp
/-! # The series of the code are sharp -/
noncomputable section
namespace Refine.Glaze.Play
open Rust
open Common (Bytes)

theorem opening_all (b : Bytes) : Refine.Mldsa.read (opening b) 0 b.length = b :=
  List.ext_getElem (Nm.read_length ..) fun i _ _ => by simp [Refine.Mldsa.read, opening]
theorem sharpened : Sharpened := fun ρ t h => by
  refine ⟨fun x k => ?_, fun s hs u => sharp.2 s hs _ 0 u ?_, keeps t, h⟩
  · have e := opening_all (le 24 x)
    rw [le_length] at e
    obtain ⟨z, a, b⟩ := sharp.1 (opening (le 24 x)) 0 x (by rw [e, number_le]; exact Nat.mod_eq_of_lt (x.isLt.trans_le (by norm_num))) k
    simpa only [series, a, Option.map_some, Option.getD_some] using b
  · have e := opening_all (le 8 (u / 2 ^ 64) ++ le 8 (u % 2 ^ 64))
    rw [List.length_append, le_length, le_length] at e
    have := u.isLt
    rw [e, Normal.wide, List.take_left' (le_length ..), List.drop_left' (le_length ..), List.take_of_length_le (le_length ..).le,
      number_le, number_le]
    omega

end Refine.Glaze.Play
