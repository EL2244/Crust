import Nunatak.Engine.Proof.Links.Asks
import Nunatak.Engine.Proof.Hosts.Defs
/-! # The table of the engine's oracles

In the world with a fixed hash, the host of the engine's oracles is the random oracle on its table. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Function Common Nunatak.Protocol
open scoped ENNReal

section Oracles
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac}
theorem oracles_inr (q : Call F M) (T : Table F M) : oracles H E (.inr q) T = ro (ν F M) q T := by
  cases e : T q with
  | some v => rw [ro_some _ e]; simp only [oracles, keeps, e]; exact LowerBounds.Exact.law_pure _
  | none =>
    rw [ro_none _ e]; simp only [oracles, keeps, e]
    exact (LowerBounds.Exact.law_map _ _).trans (congrArg _ (LowerBounds.Exact.law_sample _))
/-- A program of the world and the engine's oracles, as a program of the engine's oracles: this world has no calls. -/
def down {α : Type} (p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) α) : Ask F M α :=
  p.via fun | .inl e => Empty.elim e | .inr q => call q
theorem lawWith_oracles {α : Type} (p : Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) α) (T : Table F M) :
    lawWith (oracles H E) p T = lawWith (ro (ν F M)) (down H E p) T := by
  rw [down, lawWith_via]
  congr 1
  funext y T
  rcases y with e | q
  · exact Empty.elim e
  · rw [oracles_inr]; exact (lawWith_call _ _ _).symm
end Oracles
end Nunatak.Engine.Links
