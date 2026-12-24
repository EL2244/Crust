import Rime.Mldsa87.Masked.Proof.Box.Call
import Rime.Mldsa87.Masked.Proof.Box.Flip
import Rime.Mldsa87.Masked.Proof.Box.Ghost
import Rime.Mldsa87.Masked.Proof.Box.Join
import Rime.Mldsa87.Masked.Proof.Box.ManyEarly
import Rime.Mldsa87.Masked.Proof.Box.ManyFresh
import Rime.Mldsa87.Masked.Proof.Box.ManyJoin
import Rime.Mldsa87.Masked.Proof.Box.ManyLate
import Rime.Mldsa87.Masked.Proof.Box.ManyLaw
import Rime.Mldsa87.Masked.Proof.Box.ManyPeel
import Rime.Mldsa87.Masked.Proof.Box.ManySamp
import Rime.Mldsa87.Proof.ForgeMu
namespace Rime.Mldsa87.MaskedForm.Core
theorem ends (T : Tools) : Ends := ends_of (loops T) guards (keys T) flips (ghosts T) (calls T) (solved T) (forged T)
theorem boundMasked (T : Tools) : Many.BoundMasked :=
  Many.bound_of (ends T) (Many.early T) Many.guards (Many.samples T) (Many.freshens T) Many.stages Many.rejects Many.peels (Many.joins T)
end Rime.Mldsa87.MaskedForm.Core
