import NistP.Word.RowsSound
/-!
# Results of a word function, case by case

For each listed value of some input bits, the chosen results of `f` are those of a function that depends on the value.
-/
namespace NistP.Cores.P384Adx
open Isa NistP.Word

/-- The number made of the named bits of the inputs. -/
def bitsVal (x : List W) (bits : List Bits) : Nat := catNat (x.getD · 0) (bits.map (·.slice))

/-- Rows `0 .. n-1`, whose bits lie in the first eight inputs. -/
def rowsOk (f : Fn) (n : Nat) (outs : Nat → List Nat) (bits : Nat → List Bits) (vals : Nat → List Nat)
    (g : Nat → Nat → Fn) : Bool :=
  match normAt true .nil 0 f f.nIn (idArgs f.nIn) with
  | some f' => Rows.rowsBy f' 8 n outs bits vals g
  | none => false

theorem rowsOk_sound {F f n outs bits vals g} (e : rowsOk f n outs bits vals g = true) (x : List W) (i : Nat)
    (hi : i < n) (hv : bitsVal x (bits i) ∈ vals i) :
    (outs i).map ((f.eval F x).getD · 0) = (g i (bitsVal x (bits i))).eval F x := by
  unfold rowsOk at e
  split at e
  case h_2 => cases e
  rename_i f' hf
  rw [← eval_idArgs F f x, ← normAt_sound (Inlines.nil F) hf]
  exact Rows.rowsBy_sound e x i hi hv

end NistP.Cores.P384Adx
