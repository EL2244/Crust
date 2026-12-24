import Common.Hops.Proof.Eval
import Graupel.Adaptive.Whole.Proof.Plan
import Graupel.Proof.Top.Plan
/-! # Graupel under adaptive corruption: the real game with its checks, and both sides of the simulation at fixed tables -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Proof
open Common (Game Nothing)
open Common.Hop (eval val Keyed.Call)
open Graupel.Falls.Wide (Setting Memory Dealt Ground Stem Top Toss)
open Graupel.Release (Entry)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool) {Q α σ : Type} {R : Q → Type}

/-! ## The real game, with lists that no step reads -/
/-- The state of the real game, the hashed inputs, the record of releases and the strings of all batches. -/
structure Real where (g : Config (Adaptive.scheme F T N)) (hashed : List (HashInput E)) (entries : List Entry) (strings : List Seed)
/-- The string that a move drew. -/
def drawn (g g' : Config (Adaptive.scheme F T N)) : Move (Adaptive.scheme F T N) → List Seed
  | .step i run _ => match (g.state i).1.run run, (g'.state i).1.run run with
    | .idle, .coinCommitted _ string .. => [string]
    | _, _ => []
  | _ => []
def host (x : Move (Adaptive.scheme F T N)) (s : Real F T N) : Prog Query Query.Ans (x.Reply × Real F T N) :=
  (fun r => (r.1, ⟨r.2.1, r.2.2, Adaptive.entries F T N s.g x r.1 ++ s.entries, drawn F T N s.g r.2.1 x ++ s.strings⟩)) <$>
    Falls.hosting F T N x (s.g, s.hashed)
/-- The message does not count as signed. -/
def New (s : Real F T N) (f : Forgery types) : Prop :=
  if rel then ∀ y z, (Adaptive.model F T N).New s.g.log (Adaptive.Released F T N s.entries s.g.log y z) true 4 f
  else Adaptive.Unsigned F T N .opened s.g.log f
/-- The other messages on which a party ran W1. -/
def others (w : Log (Adaptive.scheme F T N)) (msg : Bytes) : List Bytes := w.events.filterMap fun
  | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = msg then none else some r.msg | _ => none
/-- The verdict, lost at a collision of the hash, at a repeated string, and if another message has the same μ. -/
def last (f : Forgery types) (s : Real F T N) : Prog Query Query.Ans Bool := do
  let ok ← (Adaptive.model F T N).valid s.g.log 4 f
  let μ (m : Bytes) := digest (fun x => call (R := Query.Ans) (.inl (Oracle.H x))) s.g.log.pub.pk m
  let own ← μ f.msg; let os ← (others F T N s.g.log f.msg).mapM μ
  pure (decide ((ok ∧ New F T N rel s f) ∧ Apart F s.hashed ∧ s.strings.Nodup ∧ own ∉ os))
def checked : Game (Given E) (Moves F T N) (Forgery types) :=
  .on Query.law ((fun d => ((d.1, fun _ => none), (⟨⟨⟨d.1, []⟩, d.2.1, ()⟩, [], [], []⟩ : Real F T N))) <$> (Adaptive.scheme F T N).setup)
    (host F T N) (last F T N rel)
/-- The three rare events. -/
def Outer : Prop := Falls.Always fun _ F T N A q M => ∀ rel, let k : ℝ := q + 2 ^ 15 * (M + 2)
  forging F T N rel A ≤ Adaptive.advCollision F T N A + 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 + (checked F T N rel).chance A

/-! ## Fixed tables -/
/-- The values of all oracles, and the keys of all pairs. -/
structure Data where
  (ground : (z : Ground) → z.Ans) (prf : Key → (x : PrfInput) → x.Ans) (K : Party × Party → Key)
variable (D : Data)
/-- The table that the real game reads. -/
def Data.query : (z : Query) → z.Ans
  | .inl (.H x) => D.ground (.top (.inl (.inl (.inl (.h x)))))
  | .inl (.expandA ρ) => D.ground (.top (.inr (.a ρ)))
  | .inl (.halvesSk seed) => D.ground (.top (.inr (.main seed)))
  | .inl (.halvesOk seed) => D.ground (.top (.inr (.sub seed)))
  | .inl (.coinCommit tid i o) => let y := D.ground (.seal (.coin tid i, o)); (y.1, y.2.1)
  | .inl (.coin tid L pieces) => D.ground (.coin (tid, L, pieces))
  | .inl (.blockId coin b) => D.ground (.top (.inl (.inr (.name coin b))))
  | .inl (.streams id) => D.ground (.top (.inl (.inr (.gen id))))
  | .inl (.wCommit rid a i o) => let y := D.ground (.seal (.w rid a i, o)); (y.1, y.2.2)
  | .inl (.gate view i κ a) => D.ground (.mask (view, i, κ, a))
  | .inl (.lockMatrix rid a ct tag) => D.ground (.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩))))
  | .inl (.zMask rid a i uk) => D.ground (.top (.inl (.inl (.inl (.hide (rid, a) i uk)))))
  | .inr (k, x) => D.prf k x
/-- The calls of the layer keyed, and their values in the game with early keys. -/
abbrev Low := Two (Keyed.Call.Reply (N := Key) PrfInput.Ans Wide.names) Ground.Ans
def Data.low : (z : Keyed.Call Key Wide.names ⊕ Ground) → Low z
  | .inl (.ask k x) => D.prf k x
  | .inl (.eval h x _) => D.prf (D.K h) x
  | .inl (.show h) => D.K h
  | .inr z => D.ground z
/-- The result and the last state of a program with no draw under a host with no draw. -/
def go (h : (x : Q) → σ → R x × σ) : Prog Q R α → σ → α × σ
  | .ret a, s => (a, s)
  | .draw p k, s => go h (k p.support_nonempty.some) s
  | .ask x k, s => go h (k (h x s).1) (h x s).2
/-- The state below the layer front. -/
abbrev Floor (E : Evaluator) := Memory E × Gate.Record
variable (κ : Dealt)
/-- The answer below to one request. -/
def reply : (x : Wide.Call E ⊕ Empty) → Floor E → Two Wide.Call.Reply Nothing x × Floor E
  | .inl x, s => let r := eval D.low ((Wide.keyed F T N rel).host x (κ, s)); (r.1, r.2.2)
  | .inr e, _ => e.elim
/-- The table, and the first states of both sides. -/
abbrev table : Table := Table.above κ.1.table
def secrets (i : Party) : Secrets := ⟨i, T, N, table κ, F.hash (.sharing (table κ).toPublished T N), κ.2 i, fun j => D.K (min i j, max i j)⟩
def realStart : Real F T N := ⟨⟨⟨table κ, []⟩, fun i => (⟨secrets F T N D κ i, fun _ => .idle, fun _ => none⟩, []), ()⟩, [], [], []⟩
def thinStart : Holding F T N := ⟨⟨table κ, []⟩, fun i => ⟨{ secrets F T N D κ i with share := 0, keys := 0 }, fun _ => .idle, fun _ => none⟩,
  ⟨fun _ _ => none, fun _ => [], [], []⟩⟩
/-- The layer front over these answers. -/
def right (x : Move (Adaptive.scheme F T N)) (s : Holding F T N × Floor E) : PMF (x.Reply × Holding F T N × Floor E) :=
  (lawWith (fun y t => .pure (reply F T N rel D κ y t)) (fronting F T N x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def rightEnd (f : Forgery types) (s : Holding F T N × Floor E) : ℝ≥0∞ :=
  fixed D.low ((Wide.keyed F T N rel).last (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) (κ, s.2)) true
/-- The simulation at fixed tables, for shares of the opening key. -/
def Simulated : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) rel (D : Data) (k : Up.Keys engine) (a : Fin (T - 1) → RQ)
  (p : Prog (Move (Adaptive.scheme F T N)) (Moves F T N) (Forgery types)), 1 ≤ T → T ≤ N → N ≤ 128 →
  let κ : Dealt := (k, shares T (ringElement k.x') a)
  val (fun x s => fixed D.query (host F T N x s)) (fun f s => fixed D.query (last F T N rel f s) true) p (realStart F T N D κ) ≤
    val (right F T N rel D κ) (rightEnd F T N rel D κ) p (thinStart F T N D κ, .start, .start)
/-- From fixed tables to the games. It also shows that the answers below draw nothing. -/
def Lifted : Prop := Simulated → ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) rel (A : Adaptive.Adversary F T N), 1 ≤ T → T ≤ N → N ≤ 128 →
  (checked F T N rel).chance A ≤ (Wide.early F T N rel).chance ((front F T N).run A)
theorem mirrors_of (o : Outer) (s : Simulated) (l : Lifted) : Mirrors := fun E F T N A q M a b c d rel => by
  have h := o E F T N A q M a b c d rel
  have h' := l s E F T N rel A a b c
  dsimp only at h ⊢
  linarith
end Graupel.Falls.Mirror
