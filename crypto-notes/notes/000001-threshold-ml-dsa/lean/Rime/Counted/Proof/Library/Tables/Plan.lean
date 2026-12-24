import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Tables
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Nothing)

def Since (κ : ℕ) (w₀ w : Val) : Prop := w₀.fst.nat ≤ w.fst.nat ∧ ∃ K : Finset Val, #K ≤ w.fst.nat - w₀.fst.nat ∧
  (∀ k ∈ K, k.size ≤ κ) ∧ ∀ k ∉ K, w₀.snd.get k.path = w.snd.get k.path
def Tab (κ b n : ℕ) (w : Val) : Prop := (∃ m ≤ n, w.fst = num m) ∧ Lean [] w.snd ∧
  (∀ k : Val, ∃ i, w.snd.get k.path = num i ∧ i.size ≤ b) ∧ Since κ (num 0) w

end Rime.Counted.Library.Tables
