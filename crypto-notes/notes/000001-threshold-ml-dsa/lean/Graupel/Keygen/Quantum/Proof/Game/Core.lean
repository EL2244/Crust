import Graupel.Keygen.Quantum.Proof.Game.Net
/-! # The game of Own is the game with G as an oracle, with G answered by private tables -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Function Common Common.Threshold Whole Links MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Crs draws)
open Program (rules)

/-- The host h on the first family of calls. Calls of the second family pass. -/
def onLeft {O O' Y τ : Type} {RO : O → Type} {RO' : O' → Type} {RY : Y → Type} (h : (z : O) → τ → Prog O' RO' (RO z × τ)) :
    (y : O ⊕ Y) → τ → Prog (O' ⊕ Y) (Two RO' RY) (Two RO RY y × τ)
  | .inl z, t => (h z t).via fun y => .ask (.inl y) .ret
  | .inr y, t => .ask (.inr y) fun r => .ret (r, t)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}
def stateAt (u : Own.State J loads F Q) (t : Both J.engine) : Own.State J loads F Q := (wholeAt (Own.Later J loads F Q) u.1 t, u.2)
theorem mapM_still {Z Z' ι β τ : Type} {V : Z → Type} {V' : Z' → Type} {k : (y : Z) → τ → Prog Z' V' (V y × τ)} {t : τ}
    {f : ι → Prog Z V β} {f' : ι → Prog Z' V' β} (e : ∀ i, (f i).serve k t = (·, t) <$> f' i) (l : List ι) :
    (l.mapM f).serve k t = (·, t) <$> l.mapM f' := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, serve_seq, e, ih, bind_map_left, _root_.map_bind, serve_pure, map_pure]
theorem pass_eq (s c v tags) (u : Own.State J loads F Q) (t : Both J.engine) :
    (fun r => (r.1.1, stateAt r.1.2 r.2)) <$> (Own.host (RX := Two RX (Hashing.Ans J.engine)) J loads F Q L n s
      (.inl (.inl (.pass c v tags))) u).serve shut t = Own.host (RX := RX) J loads F Q L n s (.inl (.inl (.pass c v tags))) (stateAt u t) := by
  obtain ⟨⟨w, k⟩, p⟩ := u
  unfold stateAt wholeAt heldAt
  rw [Own.host, Own.host]
  dsimp only
  split
  swap; · rfl
  split
  swap; · rfl
  split
  swap; · rfl
  rw [serve_seq, mapM_still (f' := fun j => (· = tags j) <$> Own.expected (RX := RX) J loads F Q w.2.2.2.1.1 _ j _) fun j => by
    rw [serve_map, Own.expected, Own.expected]; split <;> rfl, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun l => ?_)
  split <;> rfl
attribute [local irreducible] net Named.host in
theorem sim_host (s : Crs (Program.setup T N C R)) : Sim (host (RX := RX) J loads F Q L n s) (Own.host J loads F Q L n s) shut stateAt := by
  have net (x u p t) : ((fun r => (r.1.1, stateAt r.1.2 r.2)) <$> ((fun r => (r.1, r.2, p)) <$>
      net (RX := RX) J.wider (rules T N C R n) L s (Own.Later J loads F Q) x u).serve shut t).Same
      ((fun r => (r.1, r.2, p)) <$> Named.host J.wider (rules T N C R n) L s (Own.Later J loads F Q) x (wholeAt _ u t)) := by
    refine .trans (.of_eq ?_) ((sim_net _ _ L s _ x u t).map fun r => (r.1, r.2, p))
    rw [serve_map, Functor.map_map, Functor.map_map]; rfl
  rintro x ⟨u, p⟩ t
  rcases x with (((((_ | _ | ⟨name, _ | _ | _ | ⟨i, _ | _⟩⟩) | _) | _ | _ | _ | _ | _ | _)) | _) | _
  case inl.inl.pass c v tags => rw [host]; exact .of_eq (pass_eq (RX := RX) L n s c v tags (u, p) t :)
  case inl.inl.base.inl.name => exact .refl _
  case inl.inl.base.inl.within.inr.inr.inr.begin =>
    rw [host, stateAt, Own.host]
    dsimp only
    generalize p (name, i) = o
    rcases o with _ | l
    exacts [.refl _, net _ u p t]
  all_goals exact net _ u p t
theorem constants_via {G : Moulin.Engine.Setup} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (y : Z) → Prog Z' V' (V y)) :
    (constants (G := G) : Prog Z V _).via g = constants := by
  have (p : Moulin.Engine.M (Crs G)) : (draws p : Prog Z V _).via g = draws p := by
    induction p with
    | ret a => rfl
    | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
    | ask x k ih => cases x; exacts [ih _, congrArg (Prog.draw _) (funext ih), congrArg (Prog.draw _) (funext ih)]
  rw [constants, constants, via_bind, this]; rfl
attribute [local irreducible] constants in
theorem reading_same (A : Player J loads F Q RX) : (Own.reading L n A).Same
    (Prod.fst <$> (reading L n A).serve (onLeft (onLeft (onLeft (keeps Raw.law)))) fun _ => none) := by
  let p : Named.Open (Own.Later J loads F Q) J.engine (Two RX (Hashing.Ans J.engine)) Prop := do
    let s ← constants
    let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)
    (· = true) <$> ((Own.Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret
  have a := tabled_raw (p.via moved)
  rw [serve_via] at a
  refine .trans (Prog.Same.via (.trans (Prog.Same.symm ?_) a) _) (.of_eq ?_)
  · rw [← serve_via, via_bind, constants_via, serve_seq, ← constants_via (fun y => .ask (.inl y) .ret), tabled_left, bind_map_left,
      _root_.map_bind]
    refine .right _ fun s => ?_
    rw [serve_via, serve_seq, _root_.map_bind]
    refine .trans (.of_eq ?_) (((sim_host L n s).serve (A ((), s))
      ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none) (fun _ => none, fun _ _ => none)).left _)
    rw [bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    show _ <$> Prog.serve shut (_ <$> _) r.2 = _
    rw [serve_map, shut_left, Functor.map_map, Functor.map_map]; rfl
  · rw [aside, via_map, via_serve, via_via, serve_via, reading, serve_via]
    refine congrArg (fun h => Prod.fst <$> p.serve h fun _ => none) (funext fun x => funext fun t => ?_)
    rcases x with (_ | _ | _) | (_ | h | ⟨h | h, _⟩) | _ <;> try rfl
    all_goals
      simp only [moved, strings, Early.part, Prog.via, Prog.serve, onLeft, keeps, Prog.bind, Law.map_eq]
      split <;> rfl
end Graupel.Keygen.Quantum.Game
