import Ml87.Glaze.Game.Statement.EngineWire
import Ml87.Glaze.MoulinUnaided.Statement.EngineWhole
-- A copy of `Glaze.Game.Statement.EngineParts` at the constants of ML-DSA-87.
/-! # Glaze on the engine's real messages, with calls of `G` for one part

In `Statement/EngineWire` one call of `G` makes each solver draw a whole toss, of about `2³³` entries, or 128 matrices. Here the adversary may also call `G` for
one part, as in `MoulinUnaided/Statement/EngineParts`: one entry of a toss or one ring element of a matrix. The game and all solvers keep the tables of `G`
part by part. Model, ideal parts and terms are those of `EngineWire`, and the claims hold for each protocol over the ideal coins. The adversary
names the pad of the key step, but for `RealPads`.

*Counts.* `q` counts calls for parts and for whole values alike. An entry of toss 1 has two bits, so one block of cSHAKE256 counts as 544 calls,
and `2¹⁸⁰` calls are `2^170.9` blocks. The step from byte streams to parts is not written.
*Draws.* `OneDraw` bounds the number of outcomes of what a solver draws for one call. It does not bound the time to make the draw or to search a table, or the draws
before the adversary starts and after it ends. A call for a whole value still costs the whole draw (`WholeIsHeavy`), and so does a message on which an honest party
opens or reads a toss. The solvers behind the compiler also draw a matrix and a trapdoor for each of 256 names at the start. `OneDraw` is not shown for the game
with the real pad. -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs)
open OnWire (limits desk)
open MoulinUnaided (EngineWire.toPrf EngineWire.Move EngineWire.Small EngineWire.Whole)
open MoulinUnaided.EngineWire (Suite Open Net Asker Asked Asks Indistinct Wider Wide constants toHash guesses naming wiring belowParts compilingParts
  parted toBase unparted lines atop drawingParts)

/-! ## The network and the compiler by parts -/
section
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G} (ρ : Moulin.Engine.Rules G) (K : After F α) (A : Asker F Φ α)
def wired (x : F.I × Crs G) : Prog _ (Asked F Φ) α := Prod.fst <$> (A x).serve (wiring limits x.2.W) (desk x.2)
/-- The real game with the streams of honest pairs left open. -/
def openGame : Open K Φ Prop := parted do
  let s ← constants
  let (i, k) ← toBase (K.init.via fun y => .ask (.inl y) .ret)
  let (a, z) ← (wired A (i, s)).serve (belowParts ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)
def chance : ℝ := (Env.random K.ν).Pr (Prod.fst <$> (EngineWire.toPrf K (openGame ρ K A)).serve (underKeys Φ.F) fun _ => none)
/-- What real messages cost, for `m` messages to honest parties and `q` calls of `G`. -/
def cost (m q : ℕ) : ℝ := let D := openGame ρ K A
  prfMany (.random K.ν) Φ.F (EngineWire.toPrf K D) + collision (.random K.ν) (fun y => pure (Φ.hash y)) (toHash K D) + guesses Φ m q
/-- The compiler to the engine's network. -/
def compile (x : F.I × Crs (naming limits G).N) : Net F α := parted <|
  Prod.fst <$> (wired A (x.1, (naming limits G).str x.2 ⟨.make 0⟩)).serve (compilingParts limits x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
/-- The same game with the pad of the key step from a zero-share under the keys of the channels, as in `MoulinUnaided/Statement/EngineWhole`. -/
def paddedGame (Ψ : Wider Φ) : Wide K Φ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, t) ← (A (i, s)).serve (fun x (t : EngineWire.Whole Φ × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
    (lines Ψ ρ limits s x t.1).serve (atop K) t.2) ((.init, desk s, (EngineWire.Whole.init (Γ := Φ)).2.2), k)
  (· = true) <$> (K.last a t.2).via fun y => .ask (.inl y) .ret
end

/-! ## The joined game -/
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R))
abbrev Attacker := Asker (rest C R M).face Φ (Forgery (types Γ))
variable {M Φ} (r : ℕ) (A : Attacker M Φ)
/-- **The chance of a forgery**, with at most `r` runs of the engine on real messages. -/
def forgery : ℝ := chance (rules r) ((rest C R M).after layout) A
/-- The adversary over ideal coins. -/
def reduce : Adversary P.scheme (Forgery (types Γ)) :=
  translate ((MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face) (naming limits _) (rules r)).run (compile A))
/-- The bound, if `x` bounds the chance over ideal coins. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let K := (draw (M := M)).after layout; let ν := naming limits (setup Γ C R)
  MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (compile A) + Moulin.Engine.soundnessError r +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (compile A) + x) +
    cost (rules r) ((rest C R M).after layout) A m q
def isOracle : EngineWire.Move (rest C R M).face Φ ⊕ EngineWire.Small Φ → Bool | .inl x => OnWire.isOracle x | .inr _ => false
def isMove : EngineWire.Move (rest C R M).face Φ ⊕ EngineWire.Small Φ → Bool | .inl x => OnWire.isMove x | .inr _ => false
/-- At most `k` calls of the protocol's oracles, and `l / 2` moves that call no oracle. -/
def Counted (k l : ℕ) : Prop := ∀ x, Law.Calls isOracle (A x) k ∧ Law.Calls isMove (A x) (l / 2)
/-- At most `q / 2³³` calls of `G` for a whole value, so that such a call weighs as much as its parts. -/
def Weighed (q : ℕ) : Prop := ∀ x, Law.Calls (· matches .inl (.G (.toss ..)) | .inl (.G (.crs _))) (A x) (q / 2 ^ 33)

/-! ## The draws for one call -/
section
variable {I Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (b : ℕ)
/-- A draw is light if it has at most `2 ^ b` outcomes, or is one Gaussian pair of 3,840 coefficients at no more than 1,347 times the squared widths of a listed row. -/
inductive Light : {β : Type} → PMF β → Prop
  | few {β : Type} {p : PMF β} : p.support.encard ≤ 2 ^ b → Light p
  | pair {ρ : Row} (a : ℝ) : ρ ∈ rows → a ≤ 1347 → Light (wide ρ a)
/-- The program makes one light draw, or one call that `o` marks, or neither. -/
def Brief (o : Q → Bool) : Prog Q R α → Prop
  | .ret _ => True
  | .draw p k => Light b p ∧ ∀ v, ∃ a, k v = .ret a
  | .ask x k => o x ∧ ∀ v, ∃ a, k v = .ret a
/-- `F` runs each adversary once under one host. The host answers each call that `o` marks by such a program, whose call `o'` marks. -/
def Frugal (o : Q → Bool) (o' : Q' → Bool) (F : (I → Prog Q R α) → Prog Q' R' β) : Prop :=
  ∃ (σ : Type) (first : Prog Q' R' (I × σ)) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (last : α × σ → Prog Q' R' β),
    (∀ A, F A = first >>= fun y => (A y.1).serve host y.2 >>= last) ∧ ∀ x s, o x → Brief b o' (host x s)
end
/-- The calls of `G` for a commitment or for one part, and the calls of the oracles that `c` marks. -/
def isSmall (c : P.O → Bool) : EngineWire.Move (rest C R M).face Φ ⊕ EngineWire.Small Φ → Bool
  | .inl (.G (.commit ..)) | .inr _ => true | .inl (.base (.inl (.oracle z))) => c z | _ => false

/-! ## The claims -/
/-- **The game and the compiler act as those of `EngineWire`** for the adversary that reads the whole value and keeps the part. -/
def ActAlike : Prop := ∀ (G : Setup) (α : Type) (F : Face G) (K : After F α) (ρ : Moulin.Engine.Rules G) (Φ : Suite G) (A : Asker F Φ α),
  Indistinct (openGame ρ K A) (OnWire.openGame ρ K (unparted A)) ∧ ∀ x, Indistinct (compile A x) (OnWire.compile (unparted A) x)
/-- **A forger on real messages is a forger over ideal coins**, but for the terms of the engine and of its channels. -/
def ToCoins : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : Attacker M Φ) m q,
  Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → Asks A m q →
  forgery r A ≤ total r A m q (OnEngine.advantage M C (reduce r A)) ∧ ∀ k l, Counted A k l → Moves k l (reduce r A)
/-- **A real pad in the key step costs one exchange of the term for the PRF**, so each bound on `forgery` carries over. The adversary `B` draws the pads of honest
pairs itself, and it keeps the counts. -/
def RealPads : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (Ψ : Wider Φ) r (A : Attacker M Φ),
  let K := (rest C R M).after layout; let D := paddedGame (rules r) K A Ψ; let B := drawingParts Ψ A
  (Env.random P.ν).Pr (Prod.fst <$> D.serve (underKeys Ψ.F) fun _ => none) - prfMany (.random P.ν) Ψ.F D ≤
    forgery r B - prfMany (.random P.ν) Φ.F (EngineWire.toPrf K (openGame (rules r) K B)) ∧
  (∀ m q, Asks A m q → Asks B m q) ∧ (∀ q, Weighed A q → Weighed B q) ∧ ∀ k l, Counted A k l → Counted B k l
/-- **One small call costs a solver one light draw or one oracle call.** This holds at `2¹⁷` bits for the reduction to the ideal coins and for the solvers of the PRF and
the hash. Each solver of the engine has the form `under` and keeps the oracles as its own, so for it the size of their answers counts too. -/
def OneDraw : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r, let K := (rest C R M).after layout
  let o := isSmall fun _ => true
  (∀ x, Frugal (2 ^ 17) o Move.isOracle fun A : Attacker M Φ => reduce r A x) ∧
  Frugal (2 ^ 17) o Sum.isLeft (fun A : Attacker M Φ => EngineWire.toPrf K (openGame (rules r) K A)) ∧
  Frugal (2 ^ 17) o (fun _ => true) (fun A : Attacker M Φ => toHash K (openGame (rules r) K A)) ∧
  ∀ b ≥ 2 ^ 17, (∀ z, Light b (P.ν z)) → ∀ (ι β : Type) (pre : ι → Moulin.Engine.M β) post accept i, Frugal b o (fun _ => false) fun A : Attacker M Φ =>
    (MoulinUnaided.Engine.Shared.under (naming limits _) (rules r) ((draw (M := M)).after layout) pre post accept).run (compile A) i
/-- **Controls.** The compiler does not answer a call for a whole toss by a draw that is light at `2³³` bits, or by a call. The compiler of `EngineWire` does not
answer a call for a part in this way. -/
def WholeIsHeavy : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) x,
  (¬ Frugal (2 ^ 33) (· matches .inl (.G (.toss ..))) (fun _ => true) fun A : Attacker M Φ => compile A x) ∧
  ¬ Frugal (2 ^ 33) (· matches .inr _) (fun _ => true) fun A : Attacker M Φ => OnWire.compile (unparted A) x

end Glaze.Game.OnParts
