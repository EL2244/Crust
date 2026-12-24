import MoulinMajority.Sealed.Identify.Statement
/-! # A run beside the honest coordinator

At chosen oracles and draws, the coordinator leads a plain batch under the layer and an online phase to the last messages of all parties. The cheaters
approve one request and else only answer. They name the same processes for the second batch, so its starts are refused and its finding holds
silent parties alone. The three parties are honest. In the proof the run is the degenerate one of `Sealed/Witness`, and the caps of its set-up leave
room for one step alone, so the run lies outside the premise on room of the claims. It bounds no chance from below, beyond 0. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
open MoulinMajority.Sessions (types startsBatch)
variable {G : Setup} {V : Type}

/-- Cheaters that give the answer a each time. They approve the request r at all machines when the coordinator first asks for a request. -/
def calm (D : Form G V) (a : Answer G) (r : Request (types G V)) : Cheaters D where
  σ := Bool
  first _ := false
  act x s := if s = false ∧ x.1.procs ≠ [] ∧ x.2.task = none ∧ x.2.salt = none ∧ ∀ j, x.2.given j = none then
    (fun _ => (a, true)) <$> each G.n fun i => Sealed.tell D i 1 (.inl (.sign r)) else pure (a, s)
  apart x s := by
    split_ifs
    · refine Law.calls_map.2 ?_
      have (n : ℕ) (e : Fin n → Party G) : Law.Calls (fun z => decide (x.1.Holds z)) (each n fun i => Sealed.tell D (e i) 1 (.inl (.sign r))) 0 := by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨by simp [Held.Holds]; exact @decide_eq_false _ (propDecidable _) id, fun _ => Law.calls_map.2 (by rw [Nat.zero_sub]; exact ih fun i => e i.succ)⟩
      exact this _ id
    · trivial
/-- The first batch and its phase leave no finding, and each party has sent the message of round 6, the one with no echo. -/
def Passes : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (r : Request (types G Unit)) (o : (z : Oracle G) → Oracle.Ans G z),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧ ∃ y ∈ (fixed o ((model D).play G.corrupt ((calm D a r).joined dec 2))).support,
    y.1.1.1 ∈ y.2.log.pub.1 ∧ Budget y.2.log ∧ (∃ S z, y.1.1.2.2.1 = [(S, z)] ∧ z.blamed = [] ∧ z.disputes = [] ∧ z.misfit = none ∧ z.silent ≠ []) ∧
    ∀ i, ∃ p ∈ (y.2.state i).2.procs 0, p.t = .batch univ y.1.1.1 4 ∧ ∃ b ∈ p.memory.phases 1, ∃ s ∈ b.log.head?, s.1.echo = ∅
end MoulinMajority.Sealed.Identify
