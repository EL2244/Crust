import MoulinHelped.Probed.Model.Game
import MoulinHelped.Proof.KeyOnly.Top
/-! # The steps of the proof for the game with tests of a verdict

A test changes no state, so each fact on one move of Model/Game holds for all other moves, and each step of the proof needs one more
case: related states answer a test alike. The box of lies gains a call that tests a verdict. -/
open Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Gains Sends)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-- The answer to a test at the table g. -/
def State.probed (g : Oracles) (s : State G) (c : ℕ) (r : Broadcast G) : Step := match s.runs[c]?, s.fast.waits.lookup c with
  | some a, some k => match (k r 0).head g with
    | .send f _ => if f.holds ((s.fast.marks.lookup (a.party, a.transcript)).getD 0) then f.step else .commit
    | _ => .other
  | _, _ => .other
/-- The steps after the commit point, where π answers tests. -/
def Above.probe (U : Above G) (π : U.σ → ℕ → Broadcast G → Step) : Above G :=
  { U with after := fun x s => match x with | .peek c r => pure (π s c r, s) | x => U.after x s }
variable {U : Above G}
def stepP (μ : Mode G (Laws U)) (π : U.σ → ℕ → Broadcast G → Step) : (x : Move G) → World G × U.σ → PMF (x.Reply × World G × U.σ)
  | .online (.peek c r), z => pure (π z.2 c r, z)
  | x, z => step Task.plan μ x z
def worthP (μ : Mode G (Laws U)) (π : U.σ → ℕ → Broadcast G → Step) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) : ℝ≥0∞ :=
  Hop.val (stepP μ π) (fun a z => pay a z.2) A (.empty, s)
theorem stepP_peek (μ : Mode G (Laws U)) (π c r z) : stepP μ π (.online (.peek c r)) z = pure (π z.2 c r, z) := rfl
theorem stepP_other (μ : Mode G (Laws U)) (π) {x : Move G} (h : ∀ c r, x ≠ .online (.peek c r)) (z) : stepP μ π x z = step Task.plan μ x z := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (h _ _)
/-- The worth under the layer with tests. -/
theorem worth_probe (π : U.σ → ℕ → Broadcast G → Step) (stop aim k) (pay : Pay U α) (A : Prog (Move G) Move.Reply α) (s : U.σ) :
    worth Task.plan (mode' Task.plan (U.probe π) stop aim k) pay A s = worthP (mode' Task.plan U stop aim k) π pay A s := by
  refine congrArg (fun h => Hop.val h (fun a (z : World G × U.σ) => pay a z.2) A (.empty, s)) (funext fun x => funext fun z => ?_)
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  all_goals first | rfl | skip
  show PMF.map _ (PMF.bind (PMF.pure _) _) = _
  exact (congrArg (PMF.map _) (PMF.pure_bind ..)).trans (PMF.pure_map ..)
variable (g : Oracles)
/-- Tests read the first part of the state. -/
abbrev tests {β : Type} (s : State G × β) : ℕ → Broadcast G → Step := s.1.probed g
def playP (η : Hooks G X) (aim : Aim G) (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) : ℝ≥0∞ :=
  worthP (modeOn g η aim) (tests g) pay A (GameState.init.2, false)
def upperP (last : α → State G → X Bool) (A : Adversary G α) : ℝ≥0∞ :=
  worthP (leftMode g) (tests g) (paid g last) (A ()) (GameState.init.2, false)
def afterP (A : Adversary G Unit) (E : State G → Prop) : ℝ≥0∞ :=
  worthP (leftMode g) (tests g) (payOn g E) (A ()) (GameState.init.2, false)

def EndsP : Prop := ∀ (G : Setup) (α : Type) g (last : α → State G → X Bool) (A : Adversary G α), G.Ok → Outer last →
  ((later G g).probe (tests g)).Ok (paid g last) ∧ fixed g ((gameProbed last).play A) true =
    worthP (mode' Task.plan (later G g) false World.ideal 0) (tests g) (paid g last) (A ()) (GameState.init.2, false)
def CutsP : Prop := ∀ (G : Setup) g (A : Adversary G Win), upperP g (adversaryWins true) A ≤
  afterP g (fun u => (fun _ => ()) <$> A u) State.Split + playP g leftHooks World.ideal (lined g) (A ())
def HandsSplitP : Prop := ∀ (G : Setup) g (A : Adversary G Unit), G.Ok → afterP g A State.Split ≤ G.maxRuns / 2 ^ 336
def BriefsP : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A (M : ℕ), G.Ok → Fair pay → Law.Calls Move.isPeek A M →
  playP g leftHooks World.ideal pay A ≤ playP g briefHooks (Aim.unguarded World.ideal) pay A + (G.maxRuns / 2 ^ 169 + M / 2 ^ 183)
def TagsP : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) A, G.Ok → Fair pay →
  playP g briefHooks (Aim.unguarded World.ideal) pay A ≤
    playP g (idealHooks fun _ => drawWideMask) (Aim.bare World.ideal) pay A + G.maxRuns / 2 ^ 337
def WidesP : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worthP (bareMode g) (tests g) pay A s ≤
    .ofReal (Real.exp (G.maxKeys * 2 ^ (-89.29 : ℝ))) * worthP (midOn g (Aim.bare World.ideal)) (tests g) pay A s
def SumsP : Prop := ∀ (G : Setup) (α : Type) g (pay : α → State G × Bool → ℝ≥0∞) (A : Prog (Move G) Move.Reply α) s, G.Ok →
  worthP (midOn g (Aim.bare World.ideal)) (tests g) pay A s ≤
    .ofReal (Real.exp (G.maxBatches * 2 ^ (-76.4 : ℝ))) * worthP (midMode g) (tests g) pay A s
def LinksP : Prop := ∀ (G : Setup) g (A : Prog (Move G) Move.Reply Win), G.Ok →
  worthP (midMode g) (tests g) (lined g) A (GameState.init.2, false) ≤ worthP (simMode g) (tests g) (simPay g) A (GameState.init.2, [])
def UnrollsP : Prop := ∀ (G : Setup) g (A : Adversary G Win), fixed g ((idealGame G.caps).play ((simulatorProbed G).run A)) true =
  worthP (simMode g) (tests g) (simPay g) (A ()) (GameState.init.2, [])
def ProfilesP : Prop := ∀ G : Setup, (∃ ans, (simulatorProbed G).Reads Move.isOra Call.isOra (fun _ => ()) ans id) ∧
  ∃ Inv, (simulatorProbed G).Steps Move.isOra (Sum.elim Call.isOra fun _ => true) Inv 1024 ∧
    (simulatorProbed G).Steps Move.isOra (onBelow (!Call.isOra ·)) Inv 32
def ClashesP : Prop := ∀ (G : Setup) (A : Adversary G Win) (v : Gains) (M : ℕ), v.Bounds Move.isOra A → Common.Sends Move.isOra A M →
  (gameProbed (adversaryWins false)).chance A ≤ (gameProbed (adversaryWins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)

/-! ## The box of lies, with tests -/
namespace Brief
/-- A call of the box, or a test of the call that would release. -/
abbrev CallerP (G : Setup) (α : Type) := Prog (Ask G ⊕ Call G) (fun _ => Option Vals) α
def probing (h : Host G) : (x : Ask G ⊕ Call G) → Box G → PMF (Option Vals × Box G)
  | .inl x, b => h x b
  | .inr c, b => pure (if c.holds (b.last c) then some 0 else none, b)
/-- A test meets the rule Ok of the call that it tests, and leaves no trail. -/
def RuledP (P : Trail G → Ask G → Prop) : CallerP G α → Trail G → Prop
  | .ret _, _ => True
  | .draw p k, l => ∀ y ∈ p.support, RuledP P (k y) l
  | .ask (.inl x) k, l => P l x ∧ ∀ r, Fits x r → RuledP P (k r) ((x, r.isSome) :: l)
  | .ask (.inr c) k, l => Ok l (.inr c) ∧ ∀ r, RuledP P (k r) l
def worthP (h : Host G) (pay : α → ℝ≥0∞) (A : CallerP G α) : ℝ≥0∞ := Hop.val (probing h) (fun a _ => pay a) A {}
def PadsP : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : CallerP G α), RuledP (fun l x => Ok l x ∧ Sums l x) A [] →
  worthP boxE pay A = worthP boxL pay A
def VeilsP : Prop := ∀ (G : Setup) (α : Type) (pay : α → ℝ≥0∞) (A : CallerP G α) (M : ℕ), (∀ a, pay a ≤ 1) → RuledP Ok A [] →
  Law.Calls Sum.isRight A M → worthP boxR pay A ≤ worthP boxI pay A + (G.maxRuns / 2 ^ 169 + M / 2 ^ 183)
end Brief
end MoulinHelped
