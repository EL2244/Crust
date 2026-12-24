import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Quantum.At228.Proof.Argument.Places
import Glaze.Game.Quantum.Proof.Argument.Agreed.Owns
/-! # An opening that checks against an honest root has the statement of the honest proof -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Agree
export Glaze.Game.Quantum.Argument.Agree (Placed walks_map)
end Glaze.Game.At228.Quantum.Argument.Agree
namespace Glaze.Game.At228.Quantum.Argument.Agree.Placed
export Glaze.Game.Quantum.Argument.Agree.Placed (unique)
end Glaze.Game.At228.Quantum.Argument.Agree.Placed
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting}

theorem owns : Owns := by
  intro Γ C V D γ W seen g id i m c o ok fit spine shut stands h yes
  rw [walks_reads] at h
  obtain ⟨lt, -, up, ok', h, yes⟩ := opening_read h yes
  obtain ⟨y, -, a, ha, ⟨u, block, hu⟩, leaves, up'⟩ := stands _ (Nat.div_lt_of_lt_mul (mul_comm m.B _ ▸ lt))
  obtain ⟨γ', γm, e, w, h₁, -, -, -, h₅, -, zero, -, all⟩ := proof_read h yes
  have eb : o.block = widen y.2.digest := (up.mono fun _ _ _ => says_tree spine).start (fit.joined spine) up'
  obtain ⟨u', block', hu'⟩ := (says_block ha).1 h₁
  have same := fit.same block' block (by rw [hu', hu, eb, At228.Argument.narrow_widen])
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at same
  have shown (p) (hp : p ∈ w.2) : g.leaf ((id, i, c.1 / Γ.ρ.K), p) ≠ none := fun no => by
    obtain ⟨top, salt, u, rd, l⟩ := all p hp
    obtain ⟨l', x, lab, e⟩ := leaves p
    have : u = y.1 p := (l.mono fun _ _ _ => says_node.1).start fit.nodes (same.1 ▸ l')
    simp only [Says, Bench.read, show short (id, i, c.1 / Γ.ρ.K) = some a from ha, Option.elim_some, salted, no, Option.filter_none,
      Option.elim_none, walks_map, walks_stored] at rd
    obtain ⟨z, hz, rfl⟩ := rd
    exact fit.clean _ _ _ (fit.hash _ _ hz) lab (this.trans e)
  simp only [Says, Bench.read] at h₅
  generalize hf : Option.filter _ (g.toil _) = f at h₅
  obtain _ | x := f
  swap
  · obtain ⟨k, k'⟩ := Option.filter_eq_some_iff.1 hf
    exact .inl ⟨x, k, congrArg (·.1.2.1) (of_decide_eq_true k').1⟩
  replace h₅ := (walks_apart ..).1 h₅
  have card : #w.2 = 32 := At228.Argument.finish_card (Trail.told_law h₅)
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #w.2 by omega)
  obtain ⟨-, P, placed, -⟩ := shut _ p (shown p hp)
  have sub : w.2 ⊆ P := fun p hp => by
    obtain ⟨-, P', placed', k⟩ := shut _ p (shown p hp)
    have e : P' = P := by
      refine Placed.unique ?_ placed' placed
      exact fun j w w' a b => (fit.told _ _ a).symm.trans (fit.told _ _ b)
    exact e ▸ k
  have card' : #P = 32 := placed.elim fun j k => At228.Argument.finish_card (w := (0, P)) (Trail.told_law k.2)
  refine .inr ⟨.finish .., trivial, w, h₅, fun D γ fit => ⟨zero, .inr ?_⟩⟩
  rw [eq_of_subset_of_card_le sub (by omega)]
  exact placed.imp fun j w => fit.told _ _

end Glaze.Game.At228.Quantum.Argument.Agree
