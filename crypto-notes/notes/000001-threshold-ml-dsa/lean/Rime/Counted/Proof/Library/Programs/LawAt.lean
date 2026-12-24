import Common.Hops.Proof.Eval
import Cost.Proof.BoxDraw
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Programs.At
open Classical Function Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)

theorem law_bytes (E : Library) [Flips E] (n : ℕ) {_ : Fintype (Fin n → Fin 256)} {_ : Nonempty (Fin n → Fin 256)} (key : Val) :
    (E.law 1 (pair key (num (8 * n)))).map (fun w (i : Fin n) => Fin.ofNat 256 (w.nat / 256 ^ i.val)) = unif (Fin n → Fin 256) := by
  rw [← law_bits (E := E) (k := 8 * n) (d := bytesOf n) key]
  congr 1
  funext w i
  exact Fin.ext (by simp [pow8])
end Rime.Counted.Library.Programs.At
