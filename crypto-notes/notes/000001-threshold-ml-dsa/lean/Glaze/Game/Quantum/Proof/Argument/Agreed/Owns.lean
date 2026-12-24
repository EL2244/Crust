import Glaze.Game.Quantum.Proof.Argument.Agreed.Tools
import Glaze.Game.Proof.Argument.Places
/-! # An opening that checks against an honest root has the statement of the honest proof -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting}

/-- Tries with one value each give one set of positions. -/
theorem Placed.unique {try' : ℕ → Fin 4096 × Finset (Fin 8192) → Prop} (one : ∀ j w w', try' j w → try' j w' → w = w') {P P'}
    (h : Placed try' P) (h' : Placed try' P') : P = P' := by
  obtain ⟨j, low, hit⟩ := h
  obtain ⟨j', low', hit'⟩ := h'
  rcases lt_trichotomy j j' with c | rfl | c
  · obtain ⟨w, a, ne⟩ := low' j c
    exact absurd (congrArg Prod.fst (one _ _ _ a hit)) ne
  · exact congrArg Prod.snd (one _ _ _ hit hit')
  · obtain ⟨w, a, ne⟩ := low j' c
    exact absurd (congrArg Prod.fst (one _ _ _ a hit')) ne
theorem Placed.imp {try' try'' : ℕ → Fin 4096 × Finset (Fin 8192) → Prop} (k : ∀ j w, try' j w → try'' j w) {P} (h : Placed try' P) :
    Placed try'' P := let ⟨j, h⟩ := h; ⟨j, fun j' c => (h.1 j' c).imp fun _ a => ⟨k _ _ a.1, a.2⟩, k _ _ h.2⟩

theorem owns : Owns := by
  intro Γ C V D γ W seen g id i m c o ok fit spine shut stands h yes
  rw [walks_reads] at h
  obtain ⟨lt, -, up, ok', h, yes⟩ := opening_read h yes
  obtain ⟨y, -, a, ha, ⟨u, block, hu⟩, leaves, up'⟩ := stands _ (Nat.div_lt_of_lt_mul (mul_comm m.B _ ▸ lt))
  obtain ⟨γ', γm, e, w, h₁, -, -, -, h₅, -, zero, -, all⟩ := proof_read h yes
  have eb : o.block = widen y.2.digest := (up.mono fun _ _ _ => says_tree spine).start (fit.joined spine) up'
  obtain ⟨u', block', hu'⟩ := (says_block ha).1 h₁
  have same := fit.same block' block (by rw [hu', hu, eb, Game.Argument.narrow_widen])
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
  have card : #w.2 = 27 := Game.Argument.finish_card (Trail.told_law h₅)
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < #w.2 by omega)
  obtain ⟨-, P, placed, -⟩ := shut _ p (shown p hp)
  have sub : w.2 ⊆ P := fun p hp => by
    obtain ⟨-, P', placed', k⟩ := shut _ p (shown p hp)
    have e : P' = P := by
      refine Placed.unique ?_ placed' placed
      exact fun j w w' a b => (fit.told _ _ a).symm.trans (fit.told _ _ b)
    exact e ▸ k
  have card' : #P = 27 := placed.elim fun j k => Game.Argument.finish_card (w := (0, P)) (Trail.told_law k.2)
  refine .inr ⟨.finish .., trivial, w, h₅, fun D γ fit => ⟨zero, .inr ?_⟩⟩
  rw [eq_of_subset_of_card_le sub (by omega)]
  exact placed.imp fun j w => fit.told _ _

end Glaze.Game.Quantum.Argument.Agree
