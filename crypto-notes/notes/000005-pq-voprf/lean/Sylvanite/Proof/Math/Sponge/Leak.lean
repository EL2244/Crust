import Sylvanite.Proof.Math.Sponge.Lazy
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Uc.LeakCosts
/-! A refinement for the lazy form of the parties that show what the code declassifies, and `S.mapLeak id = S`. -/
namespace Sylvanite.Final
open Bridge Consts Nizk

theorem Scheme.mapLeak_id {Q R Leak} (S : Scheme Q R Leak) : S.mapLeak id = S := by
  simp only [Scheme.mapLeak, Prod.map_id, id_map]

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

noncomputable def lazy_refinesL (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)
    (Good O) : (lazy (bridge h (proofBytes h f)) (C.wire c k)
      (Leak.parties (shows _ c k) (C.wire c k)) Good).Refines (scheme (C.wire c k)
      (Leak.parties (shows _ c k) (C.wire c k)) Good (bridge h (proofBytes h f))) O :=
  have z := lazierL h f s z Good
  (z.hS O).refines (z.hι O) (z.hι' O) (z.hd _)

end Sylvanite.Final
