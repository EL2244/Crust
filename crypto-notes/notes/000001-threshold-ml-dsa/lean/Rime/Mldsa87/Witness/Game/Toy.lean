import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.Mldsa87.Masked.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Function
def toySeed (n : ℕ) (i : Fin n) : Key := fun b => if b.val = 0 then Fin.ofNat _ i.val else 0
theorem toySeed_inj {n : ℕ} (h : n ≤ 256) : Injective (toySeed n) := fun i j e => by
  have := congrArg (fun k : Key => (k 0).val) e
  have := i.2; have := j.2
  simp only [toySeed, Fin.val_zero, if_true, Fin.ofNat] at *
  ext; omega
end Rime.Mldsa87.MaskedForm.Witness
