import Rime.Proof.Closed.All
import Rime.Proof.Flags.Top
import Rime.Proof.Wanted.All
open Rime.Bound Rime.Model.Closed Rime.Model.Wanted
noncomputable section
namespace Rime.Model
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime Rime.Model.Closed

def Flags.Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Model.Closed.Capped W →
  ∀ (x : Tests) (k : Counts) weak q N w (A : Flags.Player (both (code w)) (Output ρ W)), x.Ok ρ → k.Under W → Flags.Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) C' ld weak (inner h (Flags.lifted A)) ε (a h)) →
      Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, Model.Closed.side ρ W weak ε (a h)) ∧
    ∀ a, Covers C' ld weak (direct (Flags.lifted A)) ε a → Flags.chance x _ k False weak A ≤ Model.Closed.side ρ W weak ε a
def Wanted.Closed : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Model.Closed.Capped W →
  ∀ (x : Tests) (k : Counts) q N w (A : Player (both (code w)) (Output ρ W)), x.Ok ρ → k.Under W → Wired w →
    (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) C' ld true (inner h (dropped A)) ε (a h)) →
      chance x _ k True true A ≤ ∑ h ∈ univ \ W.C, Model.Closed.side ρ W true ε (a h)) ∧
    ∀ a, Covers C' ld true (direct (dropped A)) ε a → chance x _ k False true A ≤ Model.Closed.side ρ W true ε a
theorem Flags.closed : Flags.Closed := fun ρ h W C' ld f cap x k weak q N w A ok u hw c n => by
  have st := ((steadies ρ W).2 w hw.masked).2
  have p := Flags.passes ρ W _ _ A
  simp only [Flags.chance_eq st]
  exact Model.Closed.claims.1 ρ h W C' ld f cap x k weak q N w _ ok u hw.masked (p.2.2 q c) (p.2.1 N n)
theorem Wanted.closed : Wanted.Closed := fun ρ h W C' ld f cap x k q N w A ok u hw c n => by
  have st := ((steadies ρ W).2 w hw).2
  have p := passes ρ W _ _ A
  simp only [chance_eq st]
  exact Model.Closed.claims.1 ρ h W C' ld f cap x k true q N w _ ok u hw (p.2.2 q c) (p.2.1 N n)
theorem closed_forms : Flags.Closed ∧ Wanted.Closed := ⟨Flags.closed, closed⟩
end Rime.Model
