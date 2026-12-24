import LedgerRules.NodeGames
import LedgerRules.ServiceAllGames
/-! A device that refuses more (any test ok on seed and request) keeps integrity and graft, for any words and hash. Keys stay the box's. -/
namespace LedgerRules.Safe.X
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat}
def Kind.less {Hs} (Y : Kind P Hs) (ok : (W : Type) → W → SReq W → Bool) : Kind P Hs := fun W _ o =>
  { Y W o with sign := fun sd q => ((Y W o).sign sd q).filter fun _ => ok W sd q }
theorem any_device (hP : P.Ok) (hv : P.vt.on = false) (hl : two = true → P.lag = 0) (ok mde) :
    ∀ Y ∈ [Nd.kind P (hGap P two R) true none, BuiltSlotGames.kind P (hGap P two R) true], ∀ g ∈ .graft :: integrity, MeetsNC (Y.less ok).design mde g (Y.less ok).calls := fun Y m =>
  meets_X hP hv hl (Y.less ok) (fun W _ o => have l : Like (Y W o) := by rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exact Nd.like; exact BuiltSlotGames.like
    ⟨l.ar, l.chs, l.apply, l.moves, fun h => l.sign (Option.filter_eq_some_iff.1 h).1, l.wd⟩) mde
end LedgerRules.Safe.X
#print axioms LedgerRules.Safe.X.any_device
