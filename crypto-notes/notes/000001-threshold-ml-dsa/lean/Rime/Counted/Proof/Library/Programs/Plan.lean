import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.Port
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Cost.Chain (onto)
variable {I Q α I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

@[reducible] def split (L : Layer I R α I' R' α') (ν : (z : Z') → PMF (V' z)) (route : (z : L.Z) → Prog Z' V' (L.V z)) :
    Layer I R α I' R' α' :=
  let g : (x : Q' ⊕ L.Z) → Prog (Q' ⊕ Z') (Two R' V') (Two R' L.V x) :=
    fun | .inl x => call (R := Two R' V') (Sum.inl x) | .inr z => (route z).via fun y => call (R := Two R' V') (Sum.inr y)
  ⟨L.σ, Z', V', ν, fun i => (L.first i).via g, fun x s => (L.host x s).via g, fun a s => (L.last a s).via g⟩
def asking (U : Port Q R) (W : Port Z V) : Port (Q ⊕ Z) (Two R V) where
  call | .inl x, u => ∃ v, u = .inl (pair (num 0) v) ∧ U.call x (.inl v) | .inr z, u => ∃ v, u = .inl (pair (num 1) v) ∧ W.call z (.inl v)
  reply | .inl x => U.reply x | .inr z => W.reply z
  fee | .inl x => U.fee x | .inr z => W.fee z
abbrev atop (E : Library) (U : Port Q R) : Port (Q ⊕ Empty) (Two R Nothing) := onto E U 64 Empty.elim fun e => e.elim

def nothing : Port Empty Nothing := ⟨fun e => e.elim, fun e => e.elim, fun e => e.elim⟩
end Rime.Counted.Library.Programs
