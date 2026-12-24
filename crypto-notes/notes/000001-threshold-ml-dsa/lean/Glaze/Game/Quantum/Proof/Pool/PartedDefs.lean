import Glaze.Game.Quantum.Proof.Pool.Match
import Glaze.Game.Proof.Argument.Argues.Tools
/-! # Points under seeds: the desk over the box of hidden names -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

/-- What names a point beside its seed. -/
inductive Leg (Γ : Setting) | link | tossOut (i : Party Γ.ρ) (n : ℕ) | weights (n : ℕ) | view (seed : Dig) (links : List Four)
def Leg.point : Leg Γ → Dig → Ora₂ Γ
  | link, n => .link n | tossOut i k, n => .tossOut n i k | weights k, n => .weights n k | view s l, n => .view s n l
/-- The values that the oracle can give there. -/
abbrev Leg.Ans (x : Leg Γ) : Type := (x.point 0).law.support
instance (x : Leg Γ) : Countable x.Ans := (x.point 0).law.support_countable.to_subtype
def Leg.law (x : Leg Γ) : PMF x.Ans := Game.Argument.Host.onSupport _
def Leg.val : (x : Leg Γ) → (n : Dig) → x.Ans → (x.point n).Ans
  | link, _, y | tossOut .., _, y | weights _, _, y | view .., _, y => y.1
theorem Leg.law_val (x : Leg Γ) (n : Dig) : x.law.map (x.val n) = (x.point n).law := by
  cases x <;> exact (Game.Argument.Host.onSupport_bind _ PMF.pure).trans (PMF.bind_pure _)
theorem Leg.seed (x : Leg Γ) (n : Dig) : seedOf (x.point n) = some n := by cases x <;> rfl
theorem Leg.inj {x x' : Leg Γ} {n n' : Dig} (e : x.point n = x'.point n') : x = x' ∧ n = n' := by
  cases x <;> cases x' <;> simp_all [Leg.point]
theorem Leg.split (z : Ora₂ Γ) : seedOf z = none ∨ ∃ (x : Leg Γ) (n : Dig), z = x.point n := by
  cases z
  case link n => exact .inr ⟨.link, n, rfl⟩
  case tossOut n i k => exact .inr ⟨.tossOut i k, n, rfl⟩
  case weights n k => exact .inr ⟨.weights k, n, rfl⟩
  case view s n l => exact .inr ⟨.view s l, n, rfl⟩
  all_goals exact .inl rfl
/-- Each handle may read each point. -/
abbrev any (m : ℕ) : Fin m → Leg Γ → Prop := fun _ _ => True
abbrev Floor (Γ : Setting) (Z : Type) := (Bytes ⊕ Ora Γ) ⊕ Z ⊕ Mine₂ Γ
abbrev Named (Γ : Setting) (m : ℕ) := Keyed.Call Dig (any (Γ := Γ) m)
/-- The calls of the box, and the oracles below. -/
abbrev Both (V : Z → Type) (Γ : Setting) (m : ℕ) : Named Γ m ⊕ Floor Γ Z → Type := Two (Keyed.Call.Reply Leg.Ans (any m)) (Ground V)
abbrev Cells (Γ : Setting) (m : ℕ) : Keyed.Cell Dig (Fin m) (Leg Γ) → Type := Keyed.Cell.Ans Leg.Ans
abbrev cells (Γ : Setting) (m : ℕ) : (c : Keyed.Cell Dig (Fin m) (Leg Γ)) → PMF (Cells Γ m c) := Keyed.Cell.law Leg.law
/-- The two copies of an oracle of the pool. -/
abbrev one (z : Ora₂ Γ) : Floor Γ Z := .inr (.inr (.inl (.inr z)))
abbrev two (z : Ora₂ Γ) : Floor Γ Z := .inr (.inr (.inr z))
def asked (x : Leg Γ) (n : Dig) : Prog (Named Γ m ⊕ Floor Γ Z) (Both V Γ m) (x.point n).Ans := .ask (.inl (.ask n x)) fun y => .ret (x.val n y)
/-- Points under a seed are read from the box. -/
def below : (g : Floor Γ Z) → Prog (Named Γ m ⊕ Floor Γ Z) (Both V Γ m) (Ground V g)
  | .inr (.inr (.inl (.inr (.link n)))) => asked .link n
  | .inr (.inr (.inl (.inr (.tossOut n i k)))) => asked (.tossOut i k) n
  | .inr (.inr (.inl (.inr (.weights n k)))) => asked (.weights k) n
  | .inr (.inr (.inl (.inr (.view s n l)))) => asked (.view s l) n
  | g => .ask (.inr g) .ret
def route : (x : Call (Cell₂ Γ) (Label Γ × Dig) (Floor Γ Z)) → On Γ (Both V Γ m) (x.Reply Dig (Ground V))
  | .hash c => .ask (.hash c) .ret | .extract t => .ask (.extract t) .ret | .other g => Extract.lift (below g)
/-- The calls that pass the box. -/
def Past : Floor Γ Z → Prop | .inr (.inr (.inl (.inr z))) => seedOf z = none | _ => True
theorem below_point (x : Leg Γ) (n : Dig) : below (V := V) (m := m) (one (x.point n)) = asked x n := by cases x <;> rfl
theorem below_past {g : Floor Γ Z} (h : Past g) : below (V := V) (m := m) g = .ask (.inr g) .ret := by
  rcases g with g | z | (g | z) | z
  case inr.inr.inl.inr => cases z <;> first | rfl | cases h
  all_goals rfl
theorem past_or (g : Floor Γ Z) : Past g ∨ ∃ (x : Leg Γ) (n : Dig), g = one (x.point n) := by
  rcases g with g | z | (g | z) | z
  case inr.inr.inl.inr => exact (Leg.split z).imp id fun ⟨x, n, e⟩ => ⟨x, n, e ▸ rfl⟩
  all_goals exact .inl trivial
/-- The seed number k is the name of handle k. -/
def pick (k : ℕ) : On Γ (Both V Γ m) Dig := if h : k < m then .ask (.other (.inl (.show ⟨k, h⟩))) .ret else sample (Common.unif Dig)
def drawn (z : {z : Ora₂ Γ // z.Ans = Dig}) (s : Bureau Γ × ℕ) : On Γ (Both V Γ m) (Bureau Γ × ℕ) := if s.1.written z.1 = none then
  (fun n => ({ s.1 with toLists := s.1.write z.1 (cast z.2.symm n), bad := s.1.bad ∨ n ∈ s.1.seeds }, s.2 + 1)) <$> pick s.2 else pure s
def settled (k : Bool) (w : Scene Γ) (id : B32) (s : Bureau Γ × ℕ) : On Γ (Both V Γ m) (Bureau Γ × ℕ) :=
  (List.finRange Γ.ρ.N).foldlM (fun s i => (do let p ← w.sheet k id i; pure (p, ← s.1.secrets (kind k) id p.set (p.cms k))).elim (pure s)
    fun (p, x) => drawn (p.point k id x) s) s
/-- The bureau of level 5 over the box, with a count of the seeds that were drawn. -/
def named (C : Finset (Party Γ.ρ)) (m : ℕ) : Desk Γ V (Both V Γ m) where
  β := Bureau Γ × ℕ
  serve x s := (fun r => (r.1, r.2, s.2)) <$> (Bureau.serve C 5 x s.1).via route
  read s z := (lifted (s.1.read z)).via route
  hash y := (ground (.inl (.inl y))).via route
  session z := (Bureau.session z).via route
  own z := (ground (.inr (.inl z))).via route
  hold k id S cms s := (·, s.2) <$> (s.1.hold 5 k id S cms).via route
  opening k w id i s := do let r ← (s.1.show (V := V) 5 (kind k, id, i)).via route; (r.1, ·) <$> settled k w id (r.2, s.2)
/-- The hosts of the box. -/
def early : (x : Named Γ m) → Unit → Prog _ (Cells Γ m) (x.Reply Leg.Ans (any m) × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
def late {N H X : Type} {Y : X → Type} {may : H → X → Prop} [Fintype N] [Nonempty N] :
    (x : Keyed.Call N may) → List (H × N) → Prog _ (Keyed.Cell.Ans (N := N) (H := H) Y) (x.Reply Y may × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (Common.unif N) fun n => .ret (n, s ++ [(h, n)])
theorem early_eq : Hop.Keyed.early (any m) Leg.law = Hop.box (cells Γ m) () early fun _ => True := by
  unfold Hop.Keyed.early; congr 1; funext x s; cases x <;> rfl
theorem late_eq : Hop.Keyed.late (any m) Leg.law = Hop.box (cells Γ m) [] late fun _ => True := by
  unfold Hop.Keyed.late; congr 1
/-- The verdict of the desk. -/
def verdict (r : Prop) (s : Bureau Γ × ℕ) : Prop := clean r s.1

end Glaze.Game.Quantum.Pool.Seeds.Apart
