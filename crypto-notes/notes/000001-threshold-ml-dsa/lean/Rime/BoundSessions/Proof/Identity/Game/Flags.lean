import Rime.BoundSessions.Proof.Game.FlagsAll
import Rime.BoundSessions.Proof.Identity.Game.All
/-! # Bound sessions with accept bits first: the classical bound with numbers, with hedged identity keys -/
open Rime.Model.Closed
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions Rime.BoundSessions.Model.Closed
open Rime.Bound (Fit)
open Rime.Model.Identity (Rarely added)
/-- The classical bound with numbers for accept bits first, on both functions, with a flag counted as a release. The
numbers cover the advantages of the reductions run on the lifted adversary. The right side, its values and its limits
are those of Closed. -/
def FlagsClosed : Prop := ∀ ρ ∈ Rime.allowed, ∀ (W : World ρ.n) (C' : PieceSet (setting ρ W)) ld, Bound.Fit C' ld → Model.Closed.Capped W →
  ∀ δ d (x : Tests) (k : Counts) weak q N w (A : Flags.Player (_root_.Rime.BoundSessions.Model.both (code w)) (Output ρ W)), Rarely W.identity δ → x.Ok ρ →
    k.Under W → Flags.Wired w → (∀ i, Law.Calls Sum.isLeft (A i) q) → Sends Sum.isLeft A N → let ε := eps (Model.Closed.size ρ q N)
    (∀ a : Fin ρ.n → Advantages, (∀ h ∉ W.C, Covers (W := counting W h) d C' ld weak (inner h (Flags.lifted A)) ε (a h)) →
      Flags.chance x _ k True weak A ≤ ∑ h ∈ univ \ W.C, (Model.Closed.side ρ W weak ε (a h) + added ρ W N δ ε)) ∧
    ∀ a, Covers d C' ld weak (Model.Closed.direct (Flags.lifted A)) ε a → Flags.chance x _ k False weak A ≤ Model.Closed.side ρ W weak ε a + added ρ W N δ ε
theorem flagsClosed : FlagsClosed := fun ρ h W C' ld f cap δ d x k weak q N w A u ok uu hw c n => by
  have eq := ((Flags.claims.2.1 ρ W).2 w hw).2
  have p := Flags.claims.2.2.1 ρ W _ _ A
  simp only [fun l => (eq x k l weak A).1]
  exact all.2.2.2.2.2.2.2.1 ρ h W C' ld f cap δ d x k weak q N w _ u ok uu ⟨hw.1, hw.2.1, .inr hw.2.2⟩ (p.2.2 q c) (p.2.1 N n)
end Rime.BoundSessions.Model.Identity
