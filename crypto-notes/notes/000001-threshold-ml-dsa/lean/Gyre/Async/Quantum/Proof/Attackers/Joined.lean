import Gyre.Async.Quantum.Proof.Attackers.Reach
import Gyre.Async.Quantum.Proof.Attackers.TwoLive
import Gyre.Async.Quantum.Statement.Joined
import Quantum.Proof.BuiltSame
import Quantum.Proof.CloserTop
noncomputable section
namespace Quantum
open Classical Shared.Games Common
variable {I Q α : Type} {R : Q → Type}
theorem Attacker.joined [Nonempty α] (A : Attacker I Q R α) {o j q d h a} (ok : ∀ {V : Type}, Prog Q R V → Prop)
    {claim : (I → Coin.Prog Q R α) → Prop} (n : A.Counts o ok q d h a) (plain : ∀ V (f : Prog Q R V), ok f → Law.Plain o f j)
    (holds : ∀ (B : Attacker I Q R α) c, A.Like B → B.Counts o ok q d h a → B.Plays c → claim c) : A.Joined o j q d h a claim := by
  intro η hη
  have caps : A.Caps o j q d h := n.1.weaken (plain _)
  obtain ⟨B, c, like, plays, near, games⟩ := reaches I Q α R A o j q d h η caps hη
  have nB : B.Counts o ok q d h a := by
    obtain ⟨s, t, rfl, keep⟩ := like
    exact ⟨keep _ _ _ _ _ n.1, keep _ _ _ _ _ n.2⟩
  have capsB : B.Caps o j q d h := nB.1.weaken (plain _)
  refine ⟨B, c, ⟨like, plays, near, fun i => (plays.counts nB (plain _) i).2, games, ?_⟩, holds B c like nB plays⟩
  rintro G β RG K mark k m P F ⟨w, hw, all⟩
  refine ⟨w, hw, all,
    fun σ g s => ((all c).1 σ g s).trans ((builds _ _ _ _ _ _ _ _ w B _ o mark j k q d h hw capsB plays).1 σ g s),
    Nearby.same_left (all c).1 (closer _ _ _ _ _ _ _ _ w A _ o mark j k q d h η hw caps near), fun D hD => ?_, fun pc =>
    buildsTwo _ _ _ _ _ _ _ _ w B _ o mark j k q d h m hw capsB plays ((all c).2 pc).2⟩
  have capsD : D.Caps o j q d h := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl <;> assumption
  exact (builds _ _ _ _ _ _ _ _ w D _ o mark j k q d h hw capsD fun _ => .refl _).2.1
end Quantum
