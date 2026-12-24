import Refine.GlazeNamed.Statement.Programs
import Refine.GlazeNamed.Proof.Game.Precise
import Refine.GlazeNamed.Proof.Tables.Sharp
import Glaze.Centred.Game.Fixed.Main
/-! # The series of the code are sharp -/
noncomputable section
namespace Refine.Glaze.Play
open Rust
open Common (Bytes)

theorem opening_all (b : Bytes) : Refine.Mldsa.read (opening b) 0 b.length = b :=
  List.ext_getElem (Nm.read_length ..) fun i _ _ => by simp [Refine.Mldsa.read, opening]
theorem sharpened (ρ) (t : Shape) (h : t.Sharp ρ) : (series t).Sharp ρ := by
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
theorem tabled : Tabled := fun _ _ t r h s =>
  precise _ (t r) _ (sharpened _ _ s) (Glaze.Game.Fixed.Main.programsMeet _ h _ (sharpened _ _ s))

end Refine.Glaze.Play
