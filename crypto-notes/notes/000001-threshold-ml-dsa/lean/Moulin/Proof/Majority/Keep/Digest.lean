import Moulin.Proof.Majority.Flow.Base
import Moulin.Proof.Majority.Game
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
variable {G : Setup} {d d' : Digest G} {n n' : ℕ} {t : Task G}

@[simp] theorem Digest.upto_t (d : Digest G) (n) : (d.upto n).t = d.t := rfl

end Moulin.Engine.Maj
