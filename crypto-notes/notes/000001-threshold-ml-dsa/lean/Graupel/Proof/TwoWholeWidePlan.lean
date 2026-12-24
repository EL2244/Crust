import Common.Hops.Proof.On
import Common.Hops.Proof.TableName
import Graupel.Proof.TwoSignPlan
import Graupel.Proof.UpSpec
import Graupel.Proof.WholeWidePlan
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Imitate
open Common.Hop Graupel.Proof.Commit Graupel.Proof.Sign Graupel.Proof.Up Graupel.Reductions
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Draws Keys Pads Table below ea handle own seals tests xa)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide
export Graupel.Proof.Whole.Wide (Brief Lowers Spot)
end Graupel.Proof.Two.Whole.Wide
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Two.Up
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Sign (Top Caps Positive)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Commit (Parts)
open Graupel.Proof.Up.Held (added Ends)
open Graupel.Proof.Two.Up.Held (Rosters Values Look handing handedWith)
variable {α β : Type} {E : Sign.Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S) {C : Caps}

abbrev pads : Up.Pad.Setup :=
  { X := Input S, M := Spot, V := Pads, name := Input.spot N, hon := Input.hon R, clash := Clash N }
abbrev Cells (C : Caps) (E : Sign.Engine) := Draws ⊕ (Sign.Top ⊕ Offsets.Cell 128) ⊕ Commit.Own (seals C E)
abbrev Cells.Ans (S : Up.Setup E) : Cells C E → Type := Two Up.Draws.Ans (Two (Held.Both S) (Own.Ans _))
def Cells.law (S : Up.Setup E) : (z : Cells C E) → PMF (z.Ans S) :=
  laws Draws.dist (laws (laws (Top.dist E) fun _ => unif _) (Own.dist _))
abbrev Middle (C : Caps) (S : Up.Setup E) := Prog ((Input S × Graupel.Party) ⊕ Cells C E) (Two (fun _ => Pads) (Cells.Ans S))
def Middle.up (z : Sign.Top) : Middle C S (z.Ans E) := call (Sum.inr (Sum.inr (Sum.inl (Sum.inl z))))
def Middle.read (c : Offsets.Cell 128) : Middle C S (S.Share × Values) := call (Sum.inr (Sum.inr (Sum.inl (Sum.inr c))))
def Middle.draw (c : Draws) : Middle C S c.Ans := call (Sum.inr (Sum.inl c))
def Middle.pad (x : Input S) (j : Graupel.Party) : Middle C S Pads := call (Sum.inl (x, j))
def Middle.cell (c : Cell (seals C E)) : Middle C S (Value (seals C E)) :=
  (factored _ c).via fun z => call (Sum.inr (Sum.inr (Sum.inr z)))
abbrev Waiting (C : Caps) (S : Up.Setup E) :=
  State (seals C E) × (Handle (seals C E) → Option (At S × Fixed S × (Dig × Rounded)))
def waiting (T₀ : Table E) (x : Op C S) (t : Store S × Waiting C S) : Middle C S (x.Reply × Store S × Waiting C S) :=
  let d := t.1; let s := t.2; let T := added T₀ d.1.e; let sh := d.share
  match x with
  | .ora (.inl z) => (·, t) <$> Middle.up z
  | .ora (.inr c) => (·, t) <$> s.1.read Middle.cell c.1 c.2
  | .pass x => (fun y => (y.1, y.2, s)) <$> handing R C T₀ Middle.up Middle.read Middle.draw x.ask d
  | .coin r j U => ((handle none r).filter fun _ => (d.2.disk U.target U.name j).isSome).elim (pure (none, t)) fun h =>
      (fun y => (y.1.map (·.1), d, y.2, s.2)) <$> s.1.lot (unif Dig) h (.coin (N.hash (.task U)) j) false
  | .reveal r .. => (handle none r).elim (pure (none, t)) fun h => sample (unif _) >>= fun x =>
      (fun y => (y.1, d, y.2, s.2)) <$> s.1.opens h x
  | .test st c seed => (fun y => (y.1, d, y.2, s.2)) <$> s.1.test Middle.cell true st c seed
  | .fix a B => a.handle.elim (pure (none, t)) fun h =>
      (fun y => (y.1.map fun y => (y.1, (y.2.getD 0).2), d, y.2, y.1.elim s.2 fun y => update s.2 h (some (a, B, y.2.getD 0)))) <$>
        s.1.lot (unif Dig) h (.w (B.rid N) a.i a.party) true
  | .opens a .. => a.handle.elim (pure (none, t)) fun h => (s.2 h).elim (pure (none, t)) fun k =>
      k.1.digits N T sh Middle.draw Middle.pad k.2.1 >>= fun v => (fun y => (y.1, d, y.2, s.2)) <$> s.1.opens h (k.2.2 - v)
  | .tell a W r o => (·, t) <$> a.told N T sh Middle.draw Middle.pad W r o
  | .close a W r o ls l' => (·, t) <$> a.closed N T sh Middle.up Middle.draw Middle.pad W r o ls l'
variable (C) (H : ℕ) (look : Look S α β) (v : Ends E β)
def middle : Layer (Table E × (Graupel.Party → S.Share)) (Op.Reply (C := C) (S := S)) (α × List (Graupel.Party × Content S))
    Unit (fun _ : Input S × Graupel.Party => Pads) Bool where
  σ := Up.Keys E × Store S × Waiting C S
  Z := Cells C E
  V := Cells.Ans S
  ν := Cells.law S
  first _ := do
    let κ ← (start E).via Middle.up; let y := R.targets.shared (S.whole κ) (← sample (unif _))
    pure ((κ.table, y.1), κ, (.start, y.2), .start _, fun _ => none)
  host x s := (fun r => (r.1, s.1, r.2)) <$> waiting R N s.1.table x s.2
  last o s := (· && !s.2.2.1.clash) <$> ending R N C H look v Middle.up s.1 s.2.1 o
def holders : Layer (Up.Given S) (Held.Ask.Reply (S := S)) α Unit Up.Draws.Ans Bool :=
  let up (z : Sign.Top) : Prog (Draws ⊕ Sign.Top ⊕ Offsets.Cell 128) (Two Up.Draws.Ans (Held.Both S)) (z.Ans E) := call (Sum.inr (Sum.inl z))
  { σ := Up.Keys E × Store S, Z := Sign.Top ⊕ Offsets.Cell 128, V := Held.Both S, ν := laws (Top.dist E) fun _ => unif _
    first _ := do
      let κ ← (start E).via up; let y := R.targets.shared (S.whole κ) (← sample (unif _))
      pure ((κ.table.toPublic, y.1), κ, .start, y.2)
    host x s := (fun r => (r.1, s.1, r.2)) <$>
      handing R C s.1.table up (fun c => call (Sum.inr (Sum.inr c))) (fun c => call (Sum.inl c)) x s.2
    last a s := (· && decide (R.Short s.1 (added s.1.table s.2.1.e) ∧ s.2.1.lists ≤ H)) <$>
      (v (look a (fun r name i => (s.2.2.disk r name i).map (· - R.targets.ell r i • S.whole s.1)) (added s.1.table s.2.1.e))
        s.1.table.pk s.2.1.t.mus).via up }
abbrev Caller (C : Caps) (S : Up.Setup E) (α : Type) := Up.Given S → Prog (Call C S) Call.Reply α
structure Limits (A : Caller C S α) (u : Gains) (x e : ℕ → ℕ → ℝ) (M : ℕ) : Prop where
  (gains : u.Bounds Call.isOra A) (parts : Commit.Parts Call.isOra A x e) (sends : Sends Call.isOra A M) (pos : Positive u)
  (signs : ∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n)

def Always (p : ∀ (C : Caps) (_ : ℕ) (E : Sign.Engine) (S : Up.Setup E) (_ : Rosters S) (_ : Links S) (α β : Type),
    Look S α β → Ends E β → Caller C S α → Prop) : Prop :=
  ∀ C H (E : Sign.Engine) S R N α β look v A, R.Fits → Lowers v → Brief v → p C H E S R N α β look v A
def Upward : Prop := Parted → Always fun C H _ _ R N α _ look v A => ∀ u x e M, Limits C A u x e M →
  let B := (shares R N C H look v).run ((Reductions.control R N C α).run A); let n := Up.own M - 32 * (M + 2)
  Law.Calls Call.tests (B ()) (tests M) ∧ ((u.under id (32 * (M + 2))).under id n).Bounds Commit.Call.isOra B ∧
  Commit.Parts Commit.Call.isOra B (fun k m => x k (m + k * n + k * (32 * (M + 2)))) fun k m => e k (m + k * n + k * (32 * (M + 2)))
def Waits : Prop := Always fun C H E _ R N α _ look v A =>
  (last (seals C E)).chance ((shares R N C H look v).run ((Reductions.control R N C α).run A)) ≤
    (Up.Pad.real (pads R N)).chance ((middle R N C H look v).run ((Reductions.control R N C α).run A))
def Names : Prop := ∀ (E : Sign.Engine) (S : Up.Setup E) (N : Links S) (x y : Input S), x.name N = y.name N → x = y ∨ Clash N x y
def Agrees : Prop := Names → Always fun C H _ _ R N α _ look v A =>
  (Up.Pad.ideal (pads R N)).chance ((middle R N C H look v).run ((Reductions.control R N C α).run A)) ≤
    (once Draws.dist false).chance ((holders R C H look v).run ((toHanded R N C α).run ((Reductions.control R N C α).run A)))
def Fresh : Prop := ∀ C H (E : Sign.Engine) (S : Up.Setup E) (R : Rosters S) (α β : Type) (look : Look S α β) v B,
  (once Draws.dist true).chance ((holders R C H look v).run B) ≤ (handedWith R C H look v).chance B
def Through : Prop := ∀ C (E : Sign.Engine) (S : Up.Setup E) (R : Rosters S) (N : Links S) (α : Type) (A : Caller C S α) (u : Gains) M,
  u.Bounds Call.isOra A → Sends Call.isOra A M → let B := (toHanded R N C α).run ((Reductions.control R N C α).run A)
  ((u.under id (32 * (M + 2))).under (max · 2) (3 * tests M)).Bounds Held.Ask.isOra B ∧ Sends Held.Ask.isOra B (tests M)
def Simulated : Prop := Always fun C H E _ R N α _ look v A => ∀ u x e M, Limits C A u x e M → ∀ b,
  (handedWith R C H look v).chance ((toHanded R N C α).run ((Reductions.control R N C α).run A)) ≤ b →
  (game R N C H look v).chance A ≤ (√(b + ea C E u e M) + xa C E u x M) ^ 2

theorem chain (sb : Bound) (sp : Parted) (u : Upward) (w : Waits) (n : Names) (p : Up.Pad.Uniform) (a : Agrees)
    (f : Fresh) : Simulated := fun C H E S R N α β look v A fits low brief g x e M l b hb => by
  obtain ⟨u1, u2, u3⟩ := u sp C H E S R N α β look v A fits low brief g x e M l
  have k : tests M + 1 * (Up.own M - 32 * (M + 2)) + 1 * (32 * (M + 2)) = tests M + Up.own M := by unfold Up.own; omega
  have μ : 0 ≤ Commit.eSeed (seals C E) := by unfold Commit.eSeed; positivity
  have near := sb (seals C E) _ _ _ _ _ u1 u2 u3 (l.pos _ _ 0 _ μ).2.2.2 (l.signs ..).1 (l.signs ..).2
  simp only [Gains.under, id, k] at near
  have below : (last (seals C E)).chance ((shares R N C H look v).run ((Reductions.control R N C α).run A)) ≤ b :=
    (w C H E S R N α β look v A fits low brief).trans <| (p (pads R N) (fun x y e => n E S N x y (congrArg Prod.snd e)) _).trans <|
      (a n C H E S R N α β look v A fits low brief).trans <|
      (Moment.renames.2 _ _ Draws.dist _).le.trans <| (f C H E S R α β look v _).trans hb
  rw [game, chance_comp, composes]
  exact chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left below _) le_rfl near)
end Graupel.Proof.Two.Whole.Wide
