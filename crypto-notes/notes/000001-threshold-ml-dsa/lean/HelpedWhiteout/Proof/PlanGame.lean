import HelpedWhiteout.Statement.Rows
import HelpedWhiteout.Statement.Sums
import HelpedWhiteout.Proof.Boxes
/-! # The plan, first part: from the game to the sessions

Each step is a proposition with modules of its own, proved from other steps taken as hypotheses. -/
noncomputable section
namespace HelpedWhiteout.Plan
open Common Common.Hop Classical Finset Function
variable {G : Setting} {w : ℕ} {α : Type}

/-! ## Events -/
/-- No two dealt requests have one digest. -/
def Apart (s : Mem G) : Prop := ∀ j b sv o j' b' sv' o', .dealt j b sv o ∈ s.log → .dealt j' b' sv' o' ∈ s.log → b'.rid = b.rid → b' = b
/-- Each nonce was new for its party, and no request that was dealt before listed it. -/
def Fresh (s : Mem G) : Prop := ∀ l₁ l₂ i x, s.log = l₁ ++ .hello i x :: l₂ →
  .hello i x ∉ l₂ ∧ ∀ j b sv o, .dealt j b sv o ∈ l₂ → b.nonce i ≠ x
/-- No other approved message has the `μ` of the output. -/
def OneMessage (f : Output w) (x : Fin f.n → Read) (s : Mem G) : Prop :=
  ∀ i b msg rq, .bound i b msg rq ∈ s.log → ∀ k, rq.rest.1 = (x k).1 → msg = f.msg
abbrev Reached (s : Mem G) : Prop := Book.Reach G.board Book.all s
/-- A win at distinct points. -/
def Points : Event G w := fun f ok x s => Wins f ok x s ∧ Injective fun i => (x i).2.1
/-- What the sessions need of a win. -/
def Counted : Event G w := fun f ok x s => ok ∧ Injective (fun i => (x i).2.1) ∧
  {rq | Book.Complete G.board s.log rq ∧ ∃ i, rq.rest.1 = (x i).1}.encard < f.n ∧ Book.Within G.board s.log

/-! ## Hidden keys and strict tags -/
abbrev Both (G : Setting) := Two (Side.Ans (G := G)) (Sessions.Point.Ans (G := G))
abbrev OnBoth (G : Setting) := Prog (Side G ⊕ Sessions.Point G) (Both G)
/-- The function of a pair. Tags and the cells of pairs with a corrupt party lie with the front, and the others with the sessions. -/
def cellOf (x : Cell G) : OnBoth G x.Ans :=
  if Known x.ends ∨ ∃ u, x = .word u then call (Sum.inl (Side.cell x)) else call (Sum.inr (Sessions.Point.cell x))
/-- The parties' own calls. -/
def ownCall : (x : Point G) → OnBoth G x.Ans
  | .h y => call (Sum.inr (Sessions.Point.h y)) | .com x sd => call (Sum.inr (Sessions.Point.com x sd))
  | .order r => call (Sum.inl (Side.order r)) | .keyed _ x => cellOf x
/-- The calls of the oracles by the caller. -/
def askCall (key : Party G × Party G → Key) : (x : Point G) → OnBoth G x.Ans
  | .keyed k x => if Known x.ends ∧ k = key x.ends then call (Sum.inl (Side.cell x)) else call (Sum.inl (Side.keyed k x))
  | x => ownCall x
def hiddenHost : (x : Hook G) → Secrets G → OnBoth G (x.Ans × Secrets G)
  | .ask y, s => (·, s) <$> askCall s.key y
  | x, s => (real x s).via ownCall
/-- The parties read a private function for each pair. -/
def hidden (G : Setting) : Game (Input G) (Hook.Ans (G := G)) Bool :=
  .on (laws Side.law Sessions.Point.law) (sample (unif _ >>= dealer)) hiddenHost fun b _ => pure b
/-- A tag between honest parties passes only if it was sent. -/
def strictly : (x : Hook G) → List (Word G) → Code G (x.Ans × List (Word G))
  | .tag u, s => (·, u :: s) <$> call (Hook.tag u)
  | .check u v, s => (fun r : Prop => (r ∧ (¬ Known (Cell.word u).ends → u ∈ s), s)) <$> call (Hook.check u v)
  | x, s => (·, s) <$> call x
def strict (B : Input G → Code G α) : Input G → Code G α := fun i => Prod.fst <$> (B i).serve strictly []
def Hook.isAsk : Hook G → Bool := (· matches .ask _)
def Hook.isCheck : Hook G → Bool := (· matches .check ..)
abbrev judged (E : Event G w) (𝒜 : Adversary G w) : Input G → Code G Bool := (desk (judge E)).run 𝒜
/-- The chance of an event with hidden keys and strict tags. -/
def sharp (E : Event G w) (𝒜 : Adversary G w) : ℝ := (hidden G).chance (strict (judged E 𝒜))

/-! ## What holds on every path under strict tags -/
/-- Each tag that was sent stands for an event, and a run with new nonces and distinct digests follows the machine. -/
structure Inv (s : Mem G) (given : List (Word G)) : Prop where
  dealt : ∀ rid i j, .dealt rid i j ∈ given → ∃ b sv o, .dealt i b sv o ∈ s.log ∧ b.rid = rid
  report : ∀ rid i j rep, .report rid i j rep ∈ given → .closed i rid rep ∈ s.log
  honest : ∀ p a, s.procs p = some a → a.i ∉ G.C
  reach : Apart s → Fresh s → Reached s
/-- Modules Lasting. Each step keeps `Inv` on all answers, and only adds to the log. -/
def Lasting : Prop := ∀ (G : Setting) tr (s : Mem G) given x, Inv s given →
  Leaves (fun r => Inv r.1.2 r.2 ∧ s.log <:+ r.1.2.log) ((step tr s x).serve strictly given)

/-! ## The steps -/
/-- Modules Split. -/
def Splits : Prop := ∀ (G : Setting) (w : ℕ) (𝒜 : Adversary G w), odds 𝒜 Wins ≤ twinTerm 𝒜 + odds 𝒜 Points
/-- Modules Clash. -/
def Clashes : Prop := ∀ (G : Setting) (w qS : ℕ) (𝒜 : Adversary G w) (v : Gains) (E : Event G w), Sends Move.isAsk 𝒜 qS →
  v.Bounds Move.isAsk 𝒜 → odds 𝒜 E ≤ odds 𝒜 (fun f ok x s => E f ok x s ∧ Apart s ∧ OneMessage f x s) +
    v.collide 1 (6 * (qS + 1) + 7 * w) (1 / 2 ^ 512)
/-- Modules Stale. -/
def Stales : Prop := ∀ (G : Setting) (w qS : ℕ) (𝒜 : Adversary G w) (E : Event G w), Sends Move.isAsk 𝒜 qS →
  odds 𝒜 E ≤ odds 𝒜 (fun f ok x s => E f ok x s ∧ Fresh s) + qS ^ 2 / 2 ^ 512
/-- Modules Keys, for any caller of the secret parts. -/
def Keys : Prop := ∀ (G : Setting) (B : Input G → Code G Bool) (v : Gains), v.Bounds Hook.isAsk B →
  Near ((vault G).chance B) ((hidden G).chance B) (v.hideX 1 0 (1 / 2 ^ 256)) (v.hideE 1 0 (1 / 2 ^ 256))
/-- Modules Tags, for any caller of the secret parts. -/
def Tags : Prop := ∀ (G : Setting) (B : Input G → Code G Bool) (n : ℕ), (∀ i, Law.Calls Hook.isCheck (B i) n) →
  (hidden G).chance B ≤ (hidden G).chance (strict B) + n / 2 ^ 256
/-- Modules Lasting. -/
def Reaches : Prop := ∀ (G : Setting) (w : ℕ) (𝒜 : Adversary G w) (E E' : Event G w),
  (∀ f ok x s, E f ok x s → Apart s ∧ Fresh s ∧ (Reached s → E' f ok x s)) → sharp E 𝒜 ≤ sharp E' 𝒜
/-- Modules Bridge. -/
def Bridges : Prop := ∀ (G : Setting), #G.C ≤ G.f → G.f < G.T → ∀ (w : ℕ) (𝒜 : Adversary G w),
  sharp (fun f ok x s => Counted f ok x s ∧ Apart s ∧ Fresh s) 𝒜 ≤ (Sessions.game G w).chance (front 𝒜)
/-- Modules Counts: what passes through the public part and the front. -/
def Passing : Prop := ∀ (G : Setting) (w qS : ℕ) (𝒜 : Adversary G w), Sends Move.isAsk 𝒜 qS →
  (∀ E i, Law.Calls Hook.isCheck (judged E 𝒜 i) (G.N * qS)) ∧ Sends Sessions.Call.isAsk (front 𝒜) (requests G qS) ∧
  ∀ v : Gains, v.Bounds Move.isAsk 𝒜 → (∀ E, (v.under id (6 * (qS + 1) + 7 * w)).Bounds Hook.isAsk (judged E 𝒜)) ∧
    (v.under (max · 1) (qS + 1)).Bounds Sessions.Call.isAsk (front 𝒜)
end HelpedWhiteout.Plan
