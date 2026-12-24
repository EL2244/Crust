import ExactSeeds.SlotRuns.Proof.StepReplyDefs
import ExactSeeds.SlotRuns.Proof.SpeaksSound
/-! The log of true replies against the tested values. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has Reach Keeps)
open Protocol (MayPass Sent Shows)
variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st st' st₁ st₁' : X.St} {L : BoxLog X.G} {T : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G} {p : X.Pub} {pend : X.Pend} {u v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {i j : X.G.H} {n a g : ℕ}
  {k : Check} {c : Rg}

theorem Inv.sound_iff (I : Inv μ none ((m, st), L, T) ((m, x), (st', W), T))
    (h : (pub ((m, st), L, T) ((m, x), (st', W), T)).Whole u) (q : u.check X.t = some (k, a)) (_w : u.Tests X.t c) :
    (∀ i, (X.vals μ m st').tested u k a c i = 0) ↔ x.Sound X.t u c :=
  (Setup.sound_iff I.order h I.tied.safe q (fun u a y d _ => I.tied.record u a y d) I.tied.blank).symm
end ExactSeeds.SlotRuns.Proof.Setup
