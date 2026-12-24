import Graupel.Adaptive.Whole.Proof.JoinPlainBase
/-! # The join: calls of oracles, apart from the coin's -/
noncomputable section
namespace Graupel.Falls.Wide.Scene
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
variable {E : Evaluator} {G : Scene E} {m : Memory E} {w : Left E} {s : Store E} {t : Low} {l : List Bytes} {α β : Type}

theorem Inv.reads (z : G.Inv m w s t) {p p'} {a : α} (f : α → β) (h : G.L.run p a) (h' : (G.R t).run p' a) :
    G.J t ((fun y => (f y, m, w)) <$> p) ((fun y => (f y, { m with freed := l }, s)) <$> p') G.Post :=
  .both (G.L.map _ h) ((G.R t).map _ h') (z.still _)
theorem Inv.commit (z : G.Inv m w s t) (st o) : ∃ a, G.L.run (G.codeL.commit st o w) a ∧ (G.R t).run (G.codeR.commit st o s) a := by
  have a := G.L.via left_own (noDraw_read w.seals st o); have b := (G.R t).via right_own (noDraw_read s.seals st o)
  rw [Commit.read_via] at a b
  exact ⟨_, a, (G.R t).same b (by rw [z.tied.seals])⟩
theorem noDraw_ask (u : Gate.State) (d i κ a) : NoDraw (u.ask (V := fun _ => Opener) call d i κ a) := by
  unfold Gate.State.ask; split_ifs; exacts [by cases (u.star d i).bind (·.2 a); exacts [fun _ => trivial, trivial], fun _ => trivial]
theorem gate_route {Z : Type} {V : Z → Type} (c : Gate.Cell → Prog Z V Opener) : c = fun z => (call (R := fun _ => Opener) z).via c :=
  funext fun z => (Common.via_call (R := fun _ => Opener) c z).symm
theorem Inv.look (z : G.Inv m w s t) {i k} (e : m.keys (i, i) = some k) (string u x) :
    (G.R t).run (looked ⟨i, string, u, x⟩) (G.coins ⟨i, string, u, x⟩) :=
  G.right_look (z.flags.fallen ▸ (z.good.seals.keys _ (Option.isSome_of_mem e)).elim (·.1) (·.1))
theorem goal_oracle (G : Scene E) (q : Query) (n : ∀ tid L p, q ≠ .inl (.coin tid L p)) : G.Goal (.ora q) := fun m w s t l z _ => by
  rcases q with (_ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨d, i, κ, a⟩ | _ | _) | ⟨k, x⟩
  any_goals exact z.reads id (G.left_top _ trivial) (G.right_top ..)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.1)) h h'
  · exact absurd rfl (n _ _ _)
  · obtain ⟨a, h, h'⟩ := z.commit _ _; exact z.reads (fun y : _ × _ × _ => (y.1, y.2.2)) h h'
  · refine z.reads (a := eval (fun c => G.g (.gate c)) (w.gate.ask call d i κ a)) id (G.L.map Prod.fst (G.L.map (·, w.gate) ?_)) ?_
    · rw [gate_route fun z => table (.gate z), ← Gate.ask_route]; exact G.L.via (e := fun c => G.g (.gate c)) (k := fun z => table (.gate z)) (fun _ => rfl) (noDraw_ask ..)
    · show (G.R t).run (s.gate.ask (fun z => cell (.gate z)) ..) _
      rw [gate_route fun z => cell (.gate z), ← Gate.ask_route, z.tied.gate]; exact (G.R t).via (fun _ => G.right_cell ..) (noDraw_ask ..)
  simp only [Code.serve, Code.oracle]
  split_ifs with e
  swap; · exact z.reads (a := G.g (.prf k x)) id rfl (G.right_cell ..)
  rcases x with ⟨i, j, d, x⟩ | ⟨i, j, d, x⟩ | ⟨i, string, u, x⟩
  · refine .both (G.L.map _ (G.L.map _ (left_edge ..))) ((G.R t).map _ ((G.R t).map _ (right_pad _))) (.inr ⟨by rw [z.tied.edge], ⟨l, rfl⟩, ?_⟩)
    exact z.calm (.edge ..) (.of ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body, z.tied.gate, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [← z.tied.book], rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl
  · simp only [Code.shown, codeL, codeR, waiting, imitating, Gate.lateHost, z.tied.gate, Functor.map_map]
    refine (J.sample _).map ?_
    rintro a _ _ ⟨rfl, rfl⟩
    exact .inr ⟨rfl, ⟨l, rfl⟩, z.calm .same (.of (.refl _) rfl rfl rfl rfl) ⟨z.tied.seals, z.tied.body, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      z.tied.book, rfl, rfl⟩ rfl rfl (fun _ _ _ _ => id) rfl rfl rfl⟩
  · have look := z.look e string u x
    cases u
    case coinOpener | wOpener =>
      simp only [Code.shown, freed_owner]
      cases m.owner G.P _
      exacts [z.reads id (G.left_read _) look, z.no _]
    all_goals exact z.reads id (G.left_read _) look
end Graupel.Falls.Wide.Scene
