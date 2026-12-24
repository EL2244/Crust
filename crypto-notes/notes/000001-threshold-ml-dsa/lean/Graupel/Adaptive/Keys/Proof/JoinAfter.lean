import Graupel.Adaptive.Keys.Proof.JoinLate
import Graupel.Adaptive.Whole.Proof.JoinAll
/-! # After influenced keys: the join from the change on -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Proof.Up (beside)
open scoped ENNReal
variable {E : Evaluator} (G : Scene E) (rel : Bool)

theorem goal_all : ∀ x, G.Goal x
  | .ora q => by
    by_cases c : ∃ tid L p, q = .inl (.coin tid L p)
    · obtain ⟨_, _, _, rfl⟩ := c; exact Scene.goal_coinOracle _ _ _
    · exact G.goal_oracle q fun tid L p e => c ⟨tid, L, p, e⟩
  | .coin .. => G.goal_coin _ _ _ | .reveal .. => G.goal_reveal _ _ _ | .toss .. => Scene.goal_toss _ _ _ | .bind .. => G.goal_bind _ _
  | .fix .. => G.goal_fix _ _ _ | .ask .. => G.goal_ask _ _ _ _ _ | .settle .. => Scene.goal_settle _ _ | .bare .. => G.goal_bare _ _
  | .unseal .. => G.goal_unseal _ _ _ | .emit .. => G.goal_emit _ _ | .steer .. => Scene.goal_steer _ _ _ _
  | .tell .. => Scene.goal_tell _ _ _ | .close .. => Scene.goal_close _ _ _ _ | .mark _ => G.goal_mark _
  | .sync .. => Scene.goal_sync _ _ _ _ | .finish => G.goal_finish
/-- The verdicts of the two games. -/
def endLeft (o : Wide.Output) (s : Memory E × Scene.Left E) : ℝ≥0∞ :=
  indB (forgesV G.top G.κ.1.table o (if rel then s.1.freed else s.1.mus) &&
    decide (¬ s.1.bad ∧ ¬ s.1.book.bad ∧ ¬ s.2.seals.clash ∧ ¬ s.2.pads.1.bad ∧ ¬ s.2.coins.bad))
def endRight (o : Wide.Output) (t : Scene.Low) : ℝ≥0∞ := indB (forgesV G.top G.κ.1.table o (if rel then t.2 else t.1.mus))
/-- The base simulation, from any states that meet its invariant. -/
theorem scene_le (p) {m w s t} (z : G.Inv m w s t) :
    val (fun x s => fixed G.left (G.codeL.serve G.P x s)) (endLeft G rel) p (m, w) ≤
      rest G.right (endRight G rel) (G.codeR.serve G.P) (fun o _ => pure o) p (m, s) t := by
  have := worth_le (I := Unit) ⟨_, .pure ((), (m, w)), fun x s => fixed G.left (G.codeL.serve G.P x s), endLeft G rel⟩
    ⟨(Memory E × Store E) × Scene.Low, .pure ((), (m, s), t),
      fun x s => (lawWith G.right (G.codeR.serve G.P x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun a s => val G.right (endRight G rel) (pure a) s.2⟩
    (fun a b => ∃ l, b.1.1 = { a.1 with freed := l } ∧ G.Inv a.1 a.2 b.1.2 b.2) (fun a => Scene.Dead a.1 a.2)
    (fun x _ d => G.dead_stays x d) ?_ (.pure (.inr ⟨rfl, m.freed, rfl, z⟩)) ?_ ?_ fun _ => p
  · simpa only [Up.Fix.worth, avg_pure, rest] using this
  · intro o ⟨m, w⟩ d
    have : ¬ (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ w.seals.clash ∧ ¬ w.pads.1.bad ∧ ¬ w.coins.bad) := fun c =>
      d.elim c.1 fun d => d.elim c.2.1 fun d => d.elim c.2.2.1 c.2.2.2.2
    simp only [endLeft, decide_eq_false this, Bool.and_false]; rfl
  · rintro x ⟨m, w⟩ ⟨⟨_, s⟩, t⟩ ⟨l, rfl, z⟩ d
    refine Sim.congr (Sim.map (f := id) (Sim.mono (goal_all G x m w s t l z d) ?_)) (PMF.map_id _).symm rfl
    rintro a ⟨⟨r, m', s'⟩, t'⟩ (h | ⟨h, ⟨f, e⟩, z⟩)
    exacts [.inl h, .inr ⟨h, f, e, z⟩]
  · rintro o ⟨m, w⟩ ⟨⟨_, s⟩, t⟩ ⟨l, rfl, z⟩ -
    refine le_of_le_of_eq (b := endRight G rel o t) (indB_le fun c => ?_) (Eq.symm (val_ret ..))
    exact forgesV_mono (by cases rel; exacts [z.flags.mus, z.flags.freed]) (Bool.and_eq_true_iff.1 c).1
variable (g : (z : Table') → z.Ans) (K : Picked)
/-- The table with the pads of picked pairs. -/
abbrev covered : (z : Table') → z.Ans := cover (written (padsOf g K)) g
theorem law_route {τ α : Type} (L : (x : Sums.Call) → τ → PMF (x.Reply × τ)) (p : Wide.Below α) (t) :
    lawWith (beside (ownT g) L) (p.via (route K)) t = lawWith (beside (ownT (covered g K)) L) p t := by
  rw [lawWith_via]
  congr 1; funext y t
  rcases y with x | (_ | _ | ⟨⟨k, x⟩, i, j⟩ | _ | _)
  case inr.pad =>
    simp only [route, Up.beside, ownT, covered, cover, written, padsOf]
    cases K (i, j)
    exacts [lawWith_call .., (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
  all_goals exact lawWith_call ..
/-- Values that are entered at the change, against values that are loaded late. -/
theorem late_le {τ : Type} (L : (x : Sums.Call) → τ → PMF (x.Reply × τ)) (fin : Wide.Output → τ → ℝ≥0∞) (P : Setting E) (p)
    (m : Memory E) (s : Store E) (t) (e : s.gate = .start) :
    rest (beside (ownT (covered g K)) L) fin ((imitating P).serve P) (fun o _ => pure o) p
        (m, { s with gate := { s.gate with value := valuesOf g K } }) t ≤
      rest (beside (ownT g) L) fin (fun x s => ((picking K P).serve P x s).via (route K)) (fun o _ => pure o) p (m, s) t := by
  unfold rest
  simp only [law_route]
  refine val_le_rel (fun (a b : (Memory E × Store E) × τ) => a.1.1 = b.1.1 ∧ Late (valuesOf g K) a.1.2 b.1.2 (a.2, b.2)) ?_ ?_ p _ _
    ⟨rfl, by rw [e]; rfl, by rw [e]; nofun, rfl⟩
  · rintro o ⟨_, t⟩ ⟨_, _⟩ ⟨-, -, -, ⟨⟩⟩
    exact ((val_ret ..).trans (val_ret ..).symm).le
  · rintro x ⟨⟨m, s⟩, t⟩ ⟨⟨_, s'⟩, t'⟩ F F' ⟨⟨⟩, r⟩ l
    rw [avg_map, avg_map]
    refine (late_follows g K (own := ownT (covered g K)) (fun _ _ => rfl) L P).serve (P := P) x m 0 s s' (t, t') r _ _ ?_
    rintro ⟨⟨a, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, u⟩
    exact l _ _ _ u
end Graupel.Adaptive.After
