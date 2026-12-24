import Common.Hops.Proof.Eval
import Graupel.Proof.SignLabelOut
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Common.Hop Graupel.Lock
noncomputable section
namespace Graupel.Proof
namespace Sign
namespace Labels
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops (Tools rank)
open Common (Nothing)
open Graupel.Lock (told told_map told_sample fixed_told with_via with_call)
open Common (via_sample via_each)
open Common.Reprogram (unif_prod)
variable {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} (E : Engine)

theorem via_rewrite (r : (x : Q) → Prog Q' R' (R x)) (make : Prog Q R (Streams × β)) (x T) :
    (rewrite make x T).via r = rewrite (make.via r) x T := by
  simp only [rewrite, Hop.via_bind, Hop.via_map, Hop.via_pure, via_sample, via_each]
theorem rewritten_apart (p : PMF Streams) (q : PMF β) (x T) : rewritten (p.bind fun α => q.map (α, ·)) x T =
    (each (x.nb + 1) fun _ => q).bind fun b => (rewritten (p.map (·, ())) x T).map fun r => (r.1, List.ofFn b, r.2.2) := by
  have one : ((unif Seed).bind fun n => (p.bind fun α => q.map (α, ·)).map (n, ·)) =
      q.bind fun b => ((unif Seed).bind fun n => (p.map (·, ())).map (n, ·)).map fun r => (r.1, r.2.1, b) := by
    simp only [PMF.map_bind, PMF.map_comp, comp_def]
    rw [PMF.bind_comm q]
    exact congrArg (PMF.bind _) (funext fun n => PMF.bind_comm ..)
  rw [rewritten, one]
  simp only [rewritten, each_bind, each_pmf_map, PMF.map_bind, PMF.map_comp, comp_def]
  exact PMF.bind_comm ..
theorem making_top (K : GeneratorSeed) : making E false K = (unif Streams).bind fun α => E.dist.map (α, ·) := rfl
def turn : (z : Mid) → Two Label.Ans Inner.Ans z.swap → z.Ans | .inl _, y => y | .inr _, y => y
end Labels
end Sign
end Graupel.Proof
