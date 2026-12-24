import Graupel.Moves.Proof.JoinFrame
/-! # Across resharing, the join: calls of oracles apart from the coin's, and values that are read or given -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {G : Scene E L} {m : Memory E L} {w : Left E L} {s : Store E L} {t : Low L} {l : List Bytes} {α β : Type}

theorem Inv.reads (z : G.Inv m w s t) {p p'} {a : α} (f : α → β) (h : G.U.run p a) (h' : (G.R t).run p' a) :
    G.J t ((fun y => (f y, m, w)) <$> p) ((fun y => (f y, { m with freed := l }, s)) <$> p') G.Post :=
  .both (G.U.map _ h) ((G.R t).map _ h') (z.still _)
theorem Inv.commit (z : G.Inv m w s t) (st o) : ∃ a, G.U.run (G.codeL.commit st o w) a ∧ (G.R t).run (G.codeR.commit st o s) a := by
  have a := G.U.via left_seal (noDraw_read w.seals st o); have b := (G.R t).via (right_seal t) (noDraw_read s.seals st o)
  rw [Commit.read_via] at a b
  exact ⟨_, a, (G.R t).same b (by rw [z.tied.seals])⟩
theorem goal_oracle (G : Scene E L) (q : Oracle) (n : ∀ tid v p, q ≠ .coin tid v p) : G.Goal (.ora q) := fun m w s t l z _ => by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _
  any_goals exact z.reads id (G.left_top _ trivial) (G.right_top ..)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.1)) h h'
  · exact absurd rfl (n _ _ _)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.2)) h h'
  · refine z.reads (a := eval (fun c => G.g (.gate c)) (w.gate.ask call d i κ a)) id (G.U.map Prod.fst (G.U.map (·, w.gate) ?_)) ?_
    · rw [gate_route fun z => table (.gate z), ← Gate.ask_route]
      exact G.U.via (e := fun c => G.g (.gate c)) (k := fun z => table (.gate z)) (fun _ => rfl) (noDraw_ask ..)
    · show (G.R t).run (s.gate.ask (fun z => cell (.gate z)) ..) _
      rw [gate_route fun z => cell (.gate z), ← Gate.ask_route, z.tied.gate]; exact (G.R t).via (fun _ => G.right_cell ..) (noDraw_ask ..)
theorem goal_read (G : Scene E L) (r x) : G.Goal (.read r x) := fun m w s t l z _ => by
  rcases x with ⟨i, j, d, x⟩ | ⟨i, j, d, x⟩ | ⟨i, string, u, x⟩
  · refine .both (G.U.map _ (G.U.map _ (left_edge ..))) ((G.R t).map _ ((G.R t).map _ (right_pad ..)))
      (.inr ⟨by rw [z.tied.edge], ⟨l, rfl⟩, ?_⟩)
    exact z.calm (.edge ..) (.of (.flag ..) rfl rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl,
      z.tied.edge, rfl, by rw [z.tied.book]; rfl, rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl
  · simp only [Code.serve, Code.shown, codeL, codeR, waiting, imitating, Gate.lateHost, z.tied.gate, Functor.map_map]
    refine (J.sample _).map ?_
    rintro a _ _ ⟨rfl, rfl⟩
    exact .inr ⟨rfl, ⟨l, rfl⟩, z.calm .same (.of (.refl _) rfl rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body, rfl, rfl, rfl, rfl, rfl, rfl,
      z.tied.edge, rfl, z.tied.book, rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl⟩
  simp only [Code.serve, Code.shown, freed_owner]
  by_cases e : m.falling = none ∧ i ∈ (m.book r).marked
  swap
  · exact .lost (leaves_map (P := fun y => y.2.1.bad) _ fun _ => by simp [e]) fun _ q _ _ => .inl (.inl q)
  have look := z.flags.look (z := ⟨r, i, string, u, x⟩) e.2
  have b : (m.bad || decide ¬ (m.falling = none ∧ i ∈ (m.book r).marked)) = m.bad := by simp [e]
  rw [b]
  cases u
  case coinOpener | wOpener =>
    dsimp only
    cases m.owner G.P _
    exacts [z.reads id (G.left_read _) look, z.no _]
  all_goals exact z.reads id (G.left_read _) look
theorem goal_give (G : Scene E L) (r x v) : G.Goal (.give r x v) := fun m w s t l z _ => by
  rcases x with ⟨i, j, d, x⟩ | ⟨i, j, d, x⟩ | ⟨i, string, u, x⟩
  · simp only [Code.serve, Code.given, codeL, codeR, waiting, imitating, padding_give, map_pure]
    refine .ret (.inr ⟨rfl, ⟨l, rfl⟩, ?_⟩)
    exact z.calm (.give ..) (.of (.flag ..) rfl rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl,
      by rw [z.tied.edge], rfl, by rw [z.tied.book]; rfl, rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl
  · exact .ret (.inr ⟨rfl, ⟨l, rfl⟩, z.calm .same (.of (.refl _) rfl rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body,
      congrArg (entered · _ v) z.tied.gate, rfl, rfl, rfl, rfl, rfl, z.tied.edge, rfl, z.tied.book, rfl, rfl⟩ rfl rfl
      (fun _ _ _ _ => id) rfl rfl rfl⟩)
  · exact z.no _
end Graupel.Reshare.Moves.Wide.Scene
