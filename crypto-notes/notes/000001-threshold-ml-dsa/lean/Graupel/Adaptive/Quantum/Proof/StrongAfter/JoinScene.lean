import Graupel.Adaptive.Quantum.Proof.Strong.Join
import Graupel.Adaptive.Quantum.Proof.StrongAfter.Plan
/-! # The strong form after influenced keys: the join with notes, from any related states -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed.Later
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene
open Graupel.Adaptive.After (rest)
open Graupel.Adaptive.Strong (Note Taken noting openly against)
open Graupel.Falls.Wide.Steady (eagerExtra Cache)
open Graupel.Falls.Wide.Steady.Join (Bare noted code extra Dead)
open Graupel.Release.Marks (Points steerAt pointOf)
open scoped ENNReal
variable {E : Evaluator} (G : Scene E)

/-- The oracles of the game on sums, beside nothing. -/
def side : (y : Empty ⊕ Sums.Cell) → Two Nothing Sums.Cell.Ans y | .inl e => e.elim | .inr z => G.low z
theorem raised {α : Type} (p : Prog (Empty ⊕ Sums.Cell) (Two Nothing Sums.Cell.Ans) α) : fixed G.low (raise p) = fixed (side G) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask y k ih => rcases y with e | z; exacts [e.elim, ih _]
theorem ups (z) (_ : Plain z) : (onTable (side G)).run (call (Sum.inr (Sum.inl z))) (G.top z) := rfl
/-- The game on sums with its record, at fixed tables. -/
theorem sums_star (x t p) : fixed G.low (raise ((Strong.sums E G.n).host x ((G.κ, t), p))) =
    (star G x (t, p)).map fun r => (r.1, (G.κ, r.2.1), r.2.2) := by
  have a : fixed (side G) ((Sums.sums E G.n true).host x (G.κ, t)) = (G.sums x t).map fun r => (r.1, G.κ, r.2) := by
    refine (raised G _).symm.trans ?_
    rw [Scene.sums, ← fixed_map]; exact congrArg (fixed _) (raise_lower _)
  refine (raised G _).trans ((fixed_bind ..).trans ((congrArg (PMF.bind · _) a).trans ((PMF.bind_map ..).trans
    (Eq.trans (congrArg _ (funext fun ⟨y, t'⟩ => ?_)) (PMF.map_comp ..).symm))))
  refine (onTable (side G)).map (a := next G t t' p x y) _ ?_
  rcases x with _ | _ | x | _ | _ | _ | _ | _
  case moment =>
    cases y; · exact (onTable (side G)).ret _
    exact (onTable (side G)).seq (run_digest (ups G) ..) ((onTable (side G)).map _ (run_steerAt G (ups G) ..))
  all_goals exact (onTable (side G)).ret _
/-- The left game, and the two verdicts. -/
def left (x : Wide.Call E) (s : Memory E × Bare E × Cache) := fixed G.left (Steady.serve G.P (code G) (extra G) x s)
def endLeft (o : Output × List (Note E)) (s : Memory E × Bare E × Cache) : ℝ≥0∞ :=
  indB (againstV G.top G.κ.1.table.pk (fun z => ∃ k B a u, (k, B, a, u, z) ∈ o.2 ∧ Strong.Freed G.P G.κ s.1 B a u ∧
    IsLeast {j | j ∈ B.t.signers ∧ j ∉ s.1.book.marked} k) o.1 &&
    decide (¬ s.1.bad ∧ ¬ s.1.book.bad ∧ ¬ s.2.1.seals.clash ∧ ¬ s.2.1.pads.1.bad))
def endRight (o : Output) (w : Low × Points) : ℝ≥0∞ := indB (againstV G.top G.κ.1.table.pk w.2.Spent o)
/-- What the layer noting has seen of the memory. -/
abbrev seenOf (m : Memory E) : Taken E := fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ)
set_option maxRecDepth 4000 in
theorem scene_le (p) {m w s t u c} (v : Cache) (z : G.Inv m (noted w) s t) (h : Ghost G (fun _ _ _ _ => False) m s u c) :
    rest (σ := Table × Taken E × List (Note E)) (Up.beside (V := Nothing) (·.elim) (left G)) (endLeft G) (noting G.F G.n G.N).host
      (fun o s => pure (o, s.2.2)) p (G.P.T, seenOf m, c) (m, w, v) ≤
    rest (under G) (endRight G) (Steady.serve G.P G.codeR (eagerExtra G.P)) (fun o _ => pure o) p (m, s, v) (t, u) := by
  let H := Up.beside (V := Nothing) (·.elim) (left G)
  have asked (x s) : lawWith H (Falls.wide x) s = left G x s := lawWith_call ..
  have point (m w v B a o x μ) : lawWith H (openly G.F (pointOf G.P.T.A μ B.t.signers (B.rid G.P) x o a)) (m, w, v) =
      .pure (noteV G w.seals B a o x μ, m, w, v) := by
    refine run_point G (r := onHost H (m, w, v)) w.seals B a o x μ (fun y => ?_) fun k u => ?_
    · exact (asked ..).trans (G.L.map _ (G.left_top (.inl (.inl (.inl (.h y)))) trivial))
    refine (asked ..).trans (G.L.map _ (G.L.map (a := readV G w.seals (.w (B.rid G.P) a k) u) _ ?_))
    show G.L.run (w.seals.read _ _ _) _
    unfold readV Commit.State.read
    cases w.seals.place _ u; exacts [G.L.ret _, rfl]
  have := worth_le (I := Unit) ⟨(Table × Taken E × List (Note E)) × Memory E × Bare E × Cache, .pure ((), (G.P.T, seenOf m, c), m, w, v),
      fun x s => (lawWith H ((noting G.F G.n G.N).host x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun a s => val H (endLeft G) (pure (a, s.1.2.2)) s.2⟩
    ⟨(Memory E × Store E × Cache) × Low × Points, .pure ((), (m, s, v), t, u),
      fun x s => (lawWith (under G) (Steady.serve G.P G.codeR (eagerExtra G.P) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2),
      fun a s => val (under G) (endRight G) (pure a) s.2⟩
    (fun a b => ∃ l, b.1.1 = { a.2.1 with freed := l } ∧ a.2.2.2 = b.1.2.2 ∧ a.1.1 = G.P.T ∧ a.1.2.1 = seenOf a.2.1 ∧
      G.Inv a.2.1 (noted a.2.2.1) b.1.2.1 b.2.1 ∧ Ghost G (fun _ _ _ _ => False) a.2.1 b.1.2.1 b.2.2 a.1.2.2)
    (fun a => Dead a.2.1 a.2.2.1) ?_ ?_ (.pure (.inr ⟨rfl, m.freed, rfl, rfl, rfl, rfl, z, h⟩)) ?_ ?_ fun _ => p
  · simp only [Up.Fix.worth, avg_pure] at this
    exact this
  · intro x ⟨ns, s⟩ d r u
    obtain ⟨r₀, u₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    refine ((free_all _).holds (H := H) (T := fun s : Memory E × Bare E × Cache => Dead s.1 s.2.1) ?_ s d r₀ u₀).2
    rintro (x | e) - ⟨m, w, v⟩ d r u
    exacts [Steady.Join.dead_stays (G := G) x d v r u, e.elim]
  · intro o ⟨ns, m, w, v⟩ d
    have : ¬ (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ w.seals.clash ∧ ¬ w.pads.1.bad) := fun c => d.elim c.1 fun d => d.elim c.2.1 c.2.2.1
    refine (val_ret ..).trans ?_
    simp only [endLeft, decide_eq_false this, Bool.and_false]; rfl
  · rintro x ⟨⟨_, _, c⟩, m, w, v⟩ ⟨⟨_, s, _⟩, t, p⟩ ⟨l, e₀, e, e₁, e₂, z, h⟩ d
    dsimp only at e₀ e e₁ e₂ z h d
    subst e₀ e e₁ e₂
    let ns : Table × Taken E × List (Note E) := (G.P.T, seenOf m, c)
    have law : lawWith H ((noting G.F G.n G.N).host x ns) (m, w, v) = (left G x (m, w, v)).map
        fun r => ((r.1, notes G r.2.2.1.seals ns x r.1), r.2) := by
      cases x
      case steer j B a o =>
        refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) (asked ..)).trans (congrArg _ (funext fun ⟨y, m', w', v'⟩ => ?_)))
        simp only [comp_def, notes]
        generalize ns.2.1 j B a = q
        rcases y with _ | _ | y <;> cases q <;> first | rfl | skip
        exact (lawWith_map ..).trans ((congrArg (PMF.map _) (point m' w' v' B a o _ _)).trans (PMF.pure_map ..))
      all_goals exact (lawWith_map ..).trans (congrArg (PMF.map _) (asked ..))
    refine Sim.congr (Sim.map (f := fun r => (r.1, notes G r.2.2.1.seals ns x r.1, r.2)) (f' := fun r => (r.1.1, r.1.2, r.2))
      (Sim.mono (step (l := l) x z d h v) ?_)) ((congrArg (PMF.map _) law).trans (PMF.map_comp ..)) rfl
    rintro ⟨y, m', w', v'⟩ ⟨⟨r, _, s', _⟩, t', p'⟩ (h | ⟨rfl, ⟨f, rfl⟩, rfl, z, h, k⟩)
    · exact .inl h
    obtain ⟨a, b, c⟩ := notes_step h k G.P.T
    rw [show s'.seals = w'.seals from z.tied.seals] at a b c
    exact .inr ⟨rfl, f, rfl, rfl, a, b, z, c⟩
  · rintro o ⟨ns, m, w, v⟩ ⟨⟨_, s, _⟩, t, p⟩ ⟨l, -, -, -, -, z, h⟩ -
    refine (val_ret ..).trans_le (le_of_le_of_eq (b := endRight G o (t, p)) (indB_le fun c => ?_) (Eq.symm (val_ret ..)))
    cases o with
    | none => exact (Bool.and_eq_true_iff.1 c).1
    | some f =>
      obtain ⟨e, a, c⟩ := @of_decide_eq_true _ (_) (Bool.and_eq_true_iff.1 c).1
      exact @decide_eq_true _ (_) ⟨e, a, fun q => c (h.spent z.good q)⟩
end Graupel.Falls.Wide.Pointed.Later
