import MoulinMajority.Strong.Proof.Reads
import Common.Tools.Law
/-! # A caller that checks the strong win itself, and then hands in a key -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Function Shared.Games MoulinMajority.Reduction
open Moulin.Proof.Box (Ora Caps KeyState Attempts Attempt Output Finds Stage verdict)
open Moulin.Proof.Chain (Cover one)
open Moulin.Proof.Chain.Dither (rd pickOf pickAt)
open Shared.Gauss (Key)
open Shared.Gauss.Core (muOf highOf)
open Common.Hop (val val_ask val_draw val_ret val_le_rel avg_le_avg chance_on comp_on fixed_bind fixed_map fixed_pure)
open scoped ENNReal
open IdealSigner (Call)
variable (C : Caps)

/-- The parameter set, the coins of the seed and the key, as the caller has seen them. -/
structure Held where (cls : Option Moulin.Proof.Class) (ω : Option Omega) (key : Option (PK × Vec 6 Fq))
abbrev Notes := Held × Book
abbrev Boxed := Prog Call Call.Reply
def ask (y : Bytes) : Boxed Out := call (Call.ora (.h y))
def expand (rho : Key) : Boxed Mat := call (Call.ora (.a rho))
def keyFrom (rho : Key) (y : (Bool × Bool) × Vec 6 Moulin.Fp) (A : Mat) : Option (PK × Vec 6 Fq) :=
  if Lives y.1 y.2 then some (⟨rho, A, high (reduced y.2)⟩, reduced y.2) else none
def learn (w : Held) : (x : Call) → x.Reply → Prog Key (fun _ => Mat) Held
  | .key cls, some _ => pure { w with cls := some cls }
  | .under _ (.seed j), some ω => pure (if j = 0 then { w with ω := some ω } else w)
  | .under _ .publish, some y => (fun A => { w with key := keyFrom (rhoOf (w.ω.getD 0)) y A }) <$> call (rhoOf (w.ω.getD 0))
  | _, _ => pure w
def before (w : Held) : Call → P Bytes
  | .under _ (.use (.commit _ _ m _)) => w.key.elim (pure []) fun k => digest call k.1 m
  | _ => pure []
def Book.put (B : Book) (a : ℕ × Fin 4) (x : Option Bytes) : Book := { B with opened := update B.opened a x }
def Book.show (B : Book) (a : ℕ × Fin 4) : Book := { B with released := (B.opened a).toList ++ B.released }
def after (w : Held) (mu : Bytes) (B : Book) : (x : Call) → x.Reply → P Book
  | .under _ (.use (.commit no i _ W)), some v => w.key.elim (pure B) fun k =>
      (fun p => B.put (no, i) (p.map fun p => point k.1.A mu (enc' 14 (v + W)) p.k)) <$>
        pickOffset (w.cls.getD .c32).row call k.1.A mu (enc' 14 (v + W))
  | .under _ (.use (.release no i)), some (some _) => pure (B.show (no, i))
  | _, _ => pure B
def wrapHost (x : Call) (w : Notes) : Boxed (x.Reply × Notes) := do
  let mu ← (before w.1 x).via ask; let r ← call x; let k ← (learn w.1 x r).via expand; let B ← (after w.1 mu w.2 x r).via ask
  pure (r, k, B)
def guess (w : Held) (b : Bool) : Box.Output :=
  ⟨none, if b then (w.key.map fun k => (0, Classical.epsilon (Finds k.1.A k.2))).toList else []⟩
variable (E : Book → List (Sig × Bytes) → Prop)
def test (o : ℕ × Many) (w : Notes) : P Bool :=
  if o.1 = 0 then w.1.key.elim (pure false) fun k => check C (fun _ => none) (E w.2) k.1 o.2 else pure false
def wrapLast (o : ℕ × Many) (w : Notes) : Boxed Box.Output := guess w.1 <$> (test C E o w).via ask
def start : Notes := (⟨none, none, none⟩, .empty)
def wrap (B : Caller) : IdealSigner.Caller := fun _ => (B ()).serve wrapHost start >>= fun r => wrapLast C E r.1 r.2

/-! ## The wrapper over any host whose oracles are fixed -/
def learnAt (X : Key → Mat) (w : Held) (x : Call) (r : x.Reply) : Held := Hop.eval X (learn w x r)
def noteAt (H H' : Bytes → Out) (w : Notes) : (x : Call) → x.Reply → Book
  | .under _ (.use (.commit no i m W)), some v => w.1.key.elim w.2 fun k => w.2.put (no, i)
      ((pickOf H' (w.1.cls.getD .c32).row k.1.A (fun _ => none) (muOf H k.1 m) (enc' 14 (v + W))).map
        fun p => point k.1.A (muOf H k.1 m) (enc' 14 (v + W)) p.k)
  | .under _ (.use (.release no i)), some (some _) => w.2.show (no, i)
  | _, _ => w.2
def Tests (H : Bytes → Out) (o : ℕ × Many) (w : Notes) : Prop := o.1 = 0 ∧ ∃ k ∈ w.1.key, Checks C H (E w.2) k.1 o.2
theorem fixed_test (H o w) : fixed H (test C E o w) = .pure (decide (Tests C E H o w)) := by
  unfold test Tests
  split_ifs with h
  · rcases w.1.key with _ | k
    · simp
    · simp only [Option.elim, fixed_check, h, true_and, Option.mem_def, Option.some.injEq, exists_eq_left']; rfl
  · simp [h]
theorem noDraw_learn (w x r) : NoDraw (learn w x r) := by
  rcases x with _ | _ | ⟨_, _ | _ | _ | _ | _⟩ <;> (try trivial) <;> cases r <;> first | trivial | exact fun _ => trivial
theorem fixed_after (H H' : Bytes → Out) (w : Notes) (x r) :
    (fixed H (before w.1 x)).bind (fun mu => fixed H' (after w.1 mu w.2 x r)) = .pure (noteAt H H' w x r) := by
  rcases x with _ | _ | ⟨_, _ | _ | _ | _ | (_ | ⟨no, i, m, W⟩ | _ | _)⟩
  case under.use.commit =>
    simp only [before]
    rcases r with _ | v
    · exact PMF.bind_const ..
    simp only [after, noteAt]
    rcases w.1.key with _ | k
    · exact PMF.pure_bind ..
    · simp only [Option.elim, fixed_mu (g := H) (hash := call) (H := H) fun _ => rfl, PMF.pure_bind, fixed_map]
      rw [show fixed H' (pickOffset _ call _ _ _) = _ from Chain.Dither.fixed_steer H' _ _ (fun _ => none) _ _, PMF.pure_map]
  case under.use.release => rcases r with _ | _ | _ <;> exact PMF.pure_bind ..
  all_goals exact PMF.pure_bind ..
variable {τ β : Type} (h : (x : Call) → τ → PMF (x.Reply × τ)) (H : τ → Bytes → Out) (X : τ → Key → Mat)
structure Fits : Prop where
  hash : ∀ y t, h (.ora (.h y)) t = .pure (H t y, t)
  expand : ∀ r t, h (.ora (.a r)) t = .pure (X t r, t)
theorem law_via {Z : Type} {V : Z → Type} {r : (z : Z) → Boxed (V z)} {G : (z : Z) → V z} {t : τ}
    (e : ∀ z, lawWith h (r z) t = .pure (G z, t)) (p : Prog Z V β) : lawWith h (p.via r) t = (fixed G p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact (lawWith_seq ..).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem law_call (x : Call) (t : τ) : lawWith h (call x) t = h x t := PMF.bind_pure _
/-- The host with the wrapper's notes. -/
def noted (x : Call) (s : Notes × τ) : PMF (x.Reply × Notes × τ) :=
  (h x s.2).map fun r => (r.1, (learnAt (X r.2) s.1.1 x r.1, noteAt (H s.2) (H r.2) s.1 x r.1), r.2)
variable {h H X} (F : Fits h H X)
include F
theorem law_host (x : Call) (w : Notes) (t : τ) :
    (lawWith h (wrapHost x w) t).map (fun r => (r.1.1, r.1.2, r.2)) = noted h H X x (w, t) := by
  have a (t) (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call ..).trans (F.hash ..)
  have b (t) (z) : lawWith h (expand z) t = .pure (X t z, t) := (law_call ..).trans (F.expand ..)
  simp only [wrapHost, lawWith_seq, law_via h (a _), law_via h (b _), Hop.fixed_eval _ (noDraw_learn ..), PMF.pure_map, PMF.pure_bind,
    law_call, PMF.bind_map, PMF.map_bind, comp_def]
  rw [PMF.bind_comm, noted, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  rw [← PMF.bind_bind, fixed_after, PMF.pure_bind]
  exact PMF.pure_map ..
theorem val_wrap (fin : Box.Output → τ → ℝ≥0∞) (B : Caller) (t : τ) : val h fin (wrap C E B ()) t =
    val (noted h H X) (fun o s => fin (guess s.1.1 (decide (Tests C E (H s.2) o s.1))) s.2) (B ()) (start, t) := by
  rw [wrap]
  generalize B () = p; generalize start = w
  induction p generalizing w t with
  | ret o =>
    have a (z) : lawWith h (ask z) t = .pure (H t z, t) := (law_call ..).trans (F.hash ..)
    rw [val_ret]
    show avg (lawWith h (wrapLast C E o w) t) _ = _
    rw [wrapLast, map_eq_pure_bind, lawWith_seq, law_via h a, fixed_test, PMF.pure_map, PMF.pure_bind]
    exact avg_pure ..
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b t w)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask, ← law_host F, Shared.Gauss.Core.avg_map]
    refine (congrArg (val h fin · t) (Law.bind_assoc (wrapHost x w) _ _)).trans ?_
    refine (congrArg (avg · _) (lawWith_seq ..)).trans ((Shared.Gauss.Core.avg_bind' ..).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.2 r.1.2)
end MoulinMajority.Strong
