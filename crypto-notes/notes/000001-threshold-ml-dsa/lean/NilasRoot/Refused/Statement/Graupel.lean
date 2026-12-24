import NilasRoot.Refused.Statement.Born
import Graupel.Heeded.Statement.Claim
/-! # Graupel as a root whose key counts from its birth

Graupel's game has one committee and a dealt key, and its parties refuse each command to reshare. The join on `Root.born` ends at
the chance that `Graupel.Heeded` bounds for fewer than `T` corrupt parties. -/
noncomputable section
namespace NilasRoot.Refused
open Classical Finset Function Common Common.Threshold

def UnderGraupel : Prop := ∀ E (F : Graupel.Primitives E) T N C B,
  (Root.born graupelHash (Graupel.model F T N) C id 4).forge B ≤ Graupel.Heeded.forge F T N C .opened (inScheme B)
/-- At the end of each play the line of a key is its first holding alone, whatever commands were logged, so no command changes what
excuses a string. -/
def GraupelLine : Prop := ∀ E (F : Graupel.Primitives E) T N C α (A : Adversary (Graupel.scheme F T N) α),
  Leaves (fun r => ∀ strict h h', (Graupel.model F T N).Line r.2.log strict h h' → h' = h) ((Graupel.model F T N).play C A)
end NilasRoot.Refused
