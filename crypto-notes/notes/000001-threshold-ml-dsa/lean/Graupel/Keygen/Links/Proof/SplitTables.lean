import Graupel.Keygen.Links.Proof.JoinPlan
import Graupel.Keygen.Links.Proof.SplitBase
/-! # One table by marker and input, beside the two tables of the engine and of the later rounds -/
noncomputable section
namespace Graupel.Keygen.Links.Split
open Classical Function Common Common.Channels
open MoulinUnaided MoulinUnaided.EngineWire
open Cut (session Session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R))

abbrev Z := Public ⊕ J.late.Secret J.late.Name J.late.Hist
abbrev Side := Crossed.Side J.plan
abbrev Asks (X : Type) := Z J ⊕ X ⊕ Read (Program.setup T N C R)
variable {J}
abbrev Z.Ans : Z J → Type := Two Public.Ans (Tools.Secret.Ans J.late)
def Z.dist : (z : Z J) → PMF z.Ans | .inl z => z.dist | .inr z => Tools.Secret.dist J.late z
abbrev Asks.Ans {X : Type} : Asks J X → Type := Two Z.Ans (Two (fun _ => Unit) fun _ => Wide.Ans J.engine)
variable (J) in
abbrev Left := Crossed.Sides J.plan × Tab (fun _ : Option Bool × J.Plain => Broad) × Tab (Outer.Ans (J := J))
variable (J) in
abbrev Right := Cut.Marks (Program.setup T N C R) × Tab (fun _ : Read (Program.setup T N C R) => Wide.Ans J.engine) × Tab (Z.Ans (J := J))

def route : (y : Asks J (Side J)) → Crossed.Cutter J.plan (Outer J) Outer.Ans Broad y.Ans
  | .inl (.inl z) => .ask (.inl (.inl z)) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (.inr (y.1.1 = some y.1.2.2, .inr y.2))) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inr y)) .ret
  | .inr (.inl s) => .ask (.inr (.inl s)) .ret
  | .inr (.inr y) => .ask (.inr (.inr (y.1 = some (session y.2).2.2, .inl y.2))) fun r => .ret r.1
/-- The side b reads at x. -/
def look (b : Bool) (x : J.Plain) (u : Left J) : PMF (Broad × Left J) :=
  (ro (fun _ => unif Broad) (if ∃ k ∈ J.plan.root x, u.1.cut (k.1, b) then some b else none, x) u.2.1).map fun r =>
    (r.1, { u.1 with read := fun t => u.1.read t ∨ ∃ k ∈ J.plan.root x, t = (k.1, b) }, r.2, u.2.2)
def left : (y : Asks J (Side J)) → Left J → PMF (y.Ans × Left J)
  | .inl (.inl z), u => (ro Outer.dist (.inl z) u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
  | .inl (.inr (.inl y)), u => (look (y.1.1 = some y.1.2.2) (.inr y.2) u).map fun r => (r.1.2, r.2)
  | .inl (.inr (.inr y)), u => (ro Outer.dist (.inr y) u.2.2).map fun r => (r.1, u.1, u.2.1, r.2)
  | .inr (.inl s), u => .pure ((), ⟨fun t => u.1.cut t ∨ t = s, u.1.read, u.1.late ∨ u.1.read s⟩, u.2)
  | .inr (.inr y), u => (look (y.1 = some (session y.2).2.2) (.inl y.2) u).map fun r => (r.1.1, r.2)
def right : (y : Asks J (Cut.Sides (Program.setup T N C R))) → Right J → PMF (y.Ans × Right J)
  | .inl z, v => (ro Z.dist z v.2.2).map fun r => (r.1, v.1, v.2.1, r.2)
  | .inr (.inl p), v => .pure ((), ⟨v.1.cut ⊔ p, v.1.read, v.1.late ∨ ∃ i h, p i h ∧ v.1.read i h⟩, v.2)
  | .inr (.inr (i, x)), v => (ro (fun _ => unif (Wide.Ans J.engine)) (i.filter (v.1.cut · (session x)), x) v.2.1).map fun r =>
      (r.1, { v.1 with read := fun j h => v.1.read j h ∨ i = some j ∧ h = session x }, r.2, v.2.2)
def Left.init : Left J := (⟨fun _ => False, fun _ => False, False⟩, fun _ => none, fun _ => none)
def Right.init : Right J := (⟨⊥, ⊥, False⟩, fun _ => none, fun _ => none)

theorem left_pr (D : Prog (Asks J (Side J)) Asks.Ans Prop) :
    (Env.random Outer.dist).Pr (aside (fun _ => unif Broad) (Crossed.apart (D.via route))) =
      (mean (lawWith left D .init) fun r => ind (r.1 ∧ ¬ r.2.1.late)).toReal := by
  have lk (b x) (u : Left J) : under (under (ro Outer.dist) (keeps fun _ => unif Broad)) (Crossed.marking (π := J.plan)) (.inr (.inr (b, x))) u =
      look b x u := (under_ask rfl _).trans ((congrArg _ (under_inr ..)).trans (PMF.map_comp ..))
  have ou (z) (u : Left J) : under (under (ro Outer.dist) (keeps fun _ => unif Broad)) (Crossed.marking (π := J.plan)) (.inl z) u =
      (ro Outer.dist z u.2.2).map fun r => (r.1, u.1, u.2.1, r.2) := (under_ask rfl _).trans ((congrArg _ (under_inl ..)).trans (PMF.map_comp ..))
  rw [Crossed.apart, pr_marked, lawWith_via]
  refine congrArg (fun h => (mean (lawWith h D _) _).toReal) (funext₂ ?_)
  rintro ((z | y | y) | s | y) u
  · exact (lawWith_call ..).trans (ou ..)
  · exact (lawWith_ask ..).trans (congrArg _ (lk ..))
  · exact (lawWith_call ..).trans (ou ..)
  · exact (lawWith_call ..).trans (PMF.pure_map ..)
  · exact (lawWith_ask ..).trans (congrArg _ (lk ..))
theorem right_pr (D : Prog (Asks J (Cut.Sides (Program.setup T N C R))) Asks.Ans Prop) :
    (Env.random Z.dist).Pr (aside (fun _ => unif _) ((fun r => r.1 ∧ ¬ r.2.late) <$> D.serve (Cut.marking (Γ := J.engine)) ⟨⊥, ⊥, False⟩)) =
      (mean (lawWith right D .init) fun r => ind (r.1 ∧ ¬ r.2.1.late)).toReal := by
  rw [pr_marked]
  refine congrArg (fun h => (mean (lawWith h D _) _).toReal) (funext₂ ?_)
  rintro (z | p | ⟨i, x⟩) u
  · exact (under_ask rfl _).trans ((congrArg _ (under_inl ..)).trans (PMF.map_comp ..))
  · exact PMF.pure_map ..
  · exact (under_ask rfl _).trans ((congrArg _ (under_inr ..)).trans (PMF.map_comp ..))
theorem left_grows (y) (u : Left J) : ∀ r ∈ (left y u).support, (u.1.late → r.2.1.late) ∧ ∀ s, u.1.read s → r.2.1.read s := by
  intro r hr
  rcases y with (z | y | y) | s | y <;> simp only [left, look, PMF.map_comp, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr
  case inr.inl => exact hr ▸ ⟨.inl, fun _ => id⟩
  all_goals obtain ⟨_, -, rfl⟩ := hr
  exacts [⟨id, fun _ => id⟩, ⟨id, fun _ => .inl⟩, ⟨id, fun _ => id⟩, ⟨id, fun _ => .inl⟩]
end Graupel.Keygen.Links.Split
