import Graupel.Keygen.Quantum.Joins.Statement.Game
import Graupel.Keygen.Quantum.Proof.Game.Core
/-! # The game of Links.Joins.Own is the game with G as an oracle, with G answered by private tables -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Joins.Middle
open Classical Function Common Whole Links MoulinUnaided MoulinUnaided.EngineWire _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs)
open Program (rules)
open Links.Cut (session)
open Links.Joins (face ordered Player)
open Game (Hashing net Both Sim shut wholeAt heldAt onLeft mapM_still sim_net tabled_left shut_left constants_via)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {α : Type}
  (F : After J.late.Hist α) (Q : ℕ) (L : Limits) (n : ℕ) {X : Type} {RX : X → Type}

/-- The answers of Links.Joins.Own.host, on the network with G open. -/
def host (s : Crs (Program.setup T N C R)) : (x : (Move (face J loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → Links.Joins.Own.State J loads F Q →
    Named.Open (Links.Joins.Own.Later J loads F Q) J.engine (Two RX (Hashing.Ans J.engine))
      (Two (Asking (face J loads F Q) J.engine) RX x × Links.Joins.Own.State J loads F Q)
  | .inl (.inl (.pass c v tags)), u => Links.Joins.Own.host J loads F Q L n s (.inl (.inl (.pass c v tags))) u
  | .inl (.inl (.base (.inl (.name _)))), u => pure (some (), u)
  | .inl (.inl (.base (.inl (.within name (.inr (.inr (.inr (i, .begin ..)))))))), (u, p) => match p (name, i) with
    | some l => (fun r => (r.1, r.2, p)) <$> net J.wider (rules T N C R n) L s (Links.Joins.Own.Later J loads F Q)
        (.inl (.inl (ordered J loads F Q name i (.begin name (closingReply :: l) (fun _ => some i) fun j =>
          if h : i.val < N ∧ j.val < N then u.1.2.2.2.1.1 (keyOf name ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)))) u
    | none => pure (some none, u, p)
  | x, (u, p) => (fun r => (r.1, r.2, p)) <$> net J.wider (rules T N C R n) L s (Links.Joins.Own.Later J loads F Q) x u
variable {J loads F Q}
def opened (A : Player J loads F Q RX) : Named.Open (Links.Joins.Own.Later J loads F Q) J.engine (Two RX (Hashing.Ans J.engine)) Prop := do
  let s ← constants
  let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, ((J.late.neN.default, none, F.init), []), []), fun _ => none)
  (· = true) <$> ((Links.Joins.Own.Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret
def outward : (y : (Links.Joins.Own.Later J loads F Q).Z ⊕ (X ⊕ Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R)) →
    Prog ((Game.Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two (Game.Outer.Ans J) RX) fun _ => Broad)
      (Two (Links.Joins.Own.Later J loads F Q).V (Two (Two RX (Hashing.Ans J.engine)) fun _ => Wide.Ans J.engine) y)
  | .inl (.inl z) => .ask (.inl (.inl (.inl (.inl z)))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl (.inl z)) => .ask (.inl (.inr z)) .ret
  | .inr (.inl (.inr (.inl y))) => .ask (.inl (.inl (.inl (.inr y)))) fun v => .ret (Game.Raw.value y v)
  | .inr (.inl (.inr (.inr y))) => Early.part (fun x => .ask (.inl (.inl (.inl (.inr x)))) fun v => .ret (Game.Raw.value x v)) y
  | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
def reading (A : Player J loads F Q RX) := (opened L n A).via outward
def stateAt (u : Links.Joins.Own.State J loads F Q) (t : Both J.engine) : Links.Joins.Own.State J loads F Q :=
  (wholeAt (Links.Joins.Own.Later J loads F Q) u.1 t, u.2)
theorem pass_eq (s c v tags) (u : Links.Joins.Own.State J loads F Q) (t : Both J.engine) :
    (fun r => (r.1.1, stateAt r.1.2 r.2)) <$> (Links.Joins.Own.host (RX := Two RX (Hashing.Ans J.engine)) J loads F Q L n s
      (.inl (.inl (.pass c v tags))) u).serve shut t =
      Links.Joins.Own.host (RX := RX) J loads F Q L n s (.inl (.inl (.pass c v tags))) (stateAt u t) := by
  obtain ⟨⟨w, k⟩, p⟩ := u
  unfold stateAt wholeAt heldAt
  rw [Links.Joins.Own.host, Links.Joins.Own.host]
  dsimp only
  split
  swap; · rfl
  split
  swap; · rfl
  split
  swap; · rfl
  rw [serve_seq, mapM_still (f' := fun j => (· = tags j) <$> Links.Joins.Own.expected (RX := RX) J loads F Q w.2.2.2.1.1 _ j _) fun j => by
    rw [serve_map, Links.Joins.Own.expected, Links.Joins.Own.expected]; split <;> rfl, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun l => ?_)
  split <;> rfl
attribute [local irreducible] Game.net Named.host in
theorem sim_host (s : Crs (Program.setup T N C R)) :
    Sim (host (RX := RX) J loads F Q L n s) (Links.Joins.Own.host J loads F Q L n s) shut stateAt := by
  have net (x u p t) : ((fun r => (r.1.1, stateAt r.1.2 r.2)) <$> ((fun r => (r.1, r.2, p)) <$>
      net (RX := RX) J.wider (rules T N C R n) L s (Links.Joins.Own.Later J loads F Q) x u).serve shut t).Same
      ((fun r => (r.1, r.2, p)) <$> Named.host J.wider (rules T N C R n) L s (Links.Joins.Own.Later J loads F Q) x (wholeAt _ u t)) := by
    refine .trans (.of_eq ?_) ((sim_net _ _ L s _ x u t).map fun r => (r.1, r.2, p))
    rw [serve_map, Functor.map_map, Functor.map_map]; rfl
  rintro x ⟨u, p⟩ t
  rcases x with (((((_ | _ | ⟨name, _ | _ | _ | ⟨i, _ | _⟩⟩ | _) | _) | _ | _ | _ | _ | _ | _)) | _) | _
  case inl.inl.pass c v tags => rw [host]; exact .of_eq (pass_eq (RX := RX) L n s c v tags (u, p) t :)
  case inl.inl.base.inl.name => exact .refl _
  case inl.inl.base.inl.within.inr.inr.inr.begin =>
    rw [host, stateAt, Links.Joins.Own.host]
    dsimp only
    generalize p (name, i) = o
    rcases o with _ | l
    exacts [.refl _, net _ u p t]
  all_goals exact net _ u p t
attribute [local irreducible] constants in
theorem reading_same (A : Player J loads F Q RX) : (Links.Joins.Own.reading L n A).Same
    (Prod.fst <$> (reading L n A).serve (onLeft (onLeft (onLeft (keeps Game.Raw.law)))) fun _ => none) := by
  have a := Game.tabled_raw ((opened L n A).via Game.moved)
  rw [serve_via] at a
  refine .trans (Prog.Same.via (.trans (Prog.Same.symm ?_) a) _) (.of_eq ?_)
  · rw [← serve_via, opened, via_bind, constants_via, serve_seq, ← constants_via (fun y => .ask (.inl y) .ret), tabled_left, bind_map_left,
      _root_.map_bind]
    refine .right _ fun s => ?_
    rw [serve_via, serve_seq, _root_.map_bind]
    refine .trans (.of_eq ?_) (((sim_host L n s).serve (A ((), s))
      ((Program.Fixed.start L s, ((J.late.neN.default, none, F.init), []), []), fun _ => none) (fun _ => none, fun _ _ => none)).left _)
    rw [bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    show _ <$> Prog.serve shut (_ <$> _) r.2 = _
    rw [serve_map, shut_left, Functor.map_map, Functor.map_map]; rfl
  · rw [aside, via_map, via_serve, via_via, serve_via, reading, serve_via]
    refine congrArg (fun h => Prod.fst <$> (opened L n A).serve h fun _ => none) (funext fun x => funext fun t => ?_)
    rcases x with (_ | _ | _) | (_ | h | ⟨h | h, _⟩) | _ <;> try rfl
    all_goals
      simp only [Game.moved, Game.strings, outward, Early.part, Prog.via, Prog.serve, onLeft, keeps, Prog.bind, Law.map_eq]
      split <;> rfl
end Graupel.Keygen.Quantum.Joins.Middle
