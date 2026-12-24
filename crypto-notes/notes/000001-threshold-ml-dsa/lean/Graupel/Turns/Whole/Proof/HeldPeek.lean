import Graupel.Proof.TwoUpHeldPeek
import Graupel.Turns.Whole.Proof.HeldRelay
/-! A layer that copies the records of the game on stored shares, for sums with tokens. -/
open Graupel.Proof.Sign
namespace Graupel.Proof.Two.Up.Tokens.Held
export Graupel.Proof.Two.Up.Held (Asks step ans fixed_answer Knows ans_quiet ans_write ans_list)
end Graupel.Proof.Two.Up.Tokens.Held
noncomputable section
namespace Graupel.Proof.Two.Up.Tokens.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Common (Game Layer Nothing)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Offsets (Rid Cell)
open scoped ENNReal
variable {α β σ δ : Type} {E : Sign.Engine} {S : Setup E} (R : Rosters S) (C : Caps) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (κ : Keys E)

structure Copy (S : Setup E) where
  (s : State S (Vec 5 Fq)) (seen : Rid 128 → Bool) (who : ℕ → ℕ × Party) (mine : ℕ → ℕ → Party → Option S.Share)
def Copy.disks (c : Copy S) : Disks S := ⟨0, fun _ => .gone, c.mine, fun _ => none⟩
def Copy.wrote (c : Copy S) (p name : ℕ) (v : Option S.Share) : Copy S :=
  { c with mine := fun r a k => if r = (c.who p).1 ∧ a = name ∧ k = (c.who p).2 then v else c.mine r a k }
def Copy.listed (c : Copy S) (p : ℕ) : Option (Rid 128 × Party × Values) → Copy S
  | none => c
  | some y => { c with
      s := { c.s with fixed := c.s.fixed || !c.seen y.1, lists := c.s.lists + (!c.seen y.1).toNat }
      seen := update c.seen y.1 true, who := update c.who p (y.1.task.target, y.2.1) }
def after : (q : Step S) → q.Reply → Copy S → Asks S (Copy S)
  | .write p name, b, c => bif b then c.wrote p name <$> step (.peek (c.who p).1 name (c.who p).2) else pure c
  | _, _, c => pure c
def copying : (x : Ask S) → Copy S → Asks S (x.Reply × Copy S)
  | .add e, c => pure ((c.s.add R e).1, { c with s := (c.s.add R e).2 })
  | .sum x r name, c => guarded R c.disks r name c x ((fun y => (y.1, { c with s := y.2 })) <$>
      (c.s.sum R C (added κ.table c.s.e) (direct R (modq κ.k.s.1) (added κ.table c.s.e)) x r (stored c.disks r name)).via fun z => pure (g z))
  | .hand q, c => if q.shows then pure (none, c) else step q >>= fun y => (some y, ·) <$> after q y c
  | .list p ρ, c => if Ranged ρ then (fun y => (y, c.listed p y)) <$> step (.list p (R.weights (added κ.table c.s.e) ρ))
      else pure (none, c)
  | .token .., c => (·, c) <$> sample (unif _)
def verdict (look : Look S α β) (v : Ends E β) (a : α) (s : State S (Vec 5 Fq)) (d : ℕ → ℕ → Party → Option S.Share) :
    Prog Sign.Top (Top.Ans E) Bool := (· && decide (R.Short κ (added κ.table s.e) ∧ s.lists ≤ H)) <$>
  v (look a (fun r name i => (d r name i).map (· - R.targets.ell r i • S.whole κ)) (added κ.table s.e)) κ.table.pk s.t.mus
def copied (look : Look S α β) (v : Ends E β) : Layer (Given S) (Ask.Reply (S := S)) α (Party → S.Share)
    (Offsets.Call.Reply (K := ZQ) (M := S.Share) (N := Values) (n := 128)) Bool where
  σ := Copy S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun d => ((κ.table.toPublic, i), ⟨.start, fun _ => false, 0, fun r a k => if r = 0 ∧ a = 0 then d k else none⟩)) <$>
    each 128 fun k => step (.peek 0 0 k)
  host := copying R C g κ
  last a c := (verdict R H κ look v a c.s c.mine).via fun z => pure (g z)

variable {R}
theorem guarded_cases {Q τ : Type} {V : Q → Type} (d : Disks S) (r name) (x : Up.Tokens.Sums.Call) :
    (∃ y, x = .moment y ∧ ¬ ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome) ∨
    (∀ y, x = .moment y → ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome) ∧
      ∀ (s : τ) (p : Prog Q V (x.Reply E × τ)), guarded R d r name s x p = p := by
  rcases x with _ | _ | y | _ | _ | _ | _
  case moment =>
    by_cases u : ∀ j ∈ y.set \ R.bad r, (d.disk r (name j) j).isSome
    exacts [.inr ⟨fun _ e => (by cases e; exact u), fun _ _ => if_pos u⟩, .inl ⟨y, rfl, u⟩]
  all_goals exact .inr ⟨fun _ e => (by cases e), fun _ _ => rfl⟩
end Graupel.Proof.Two.Up.Tokens.Held
