import Ml87.Glaze.Centred.Statement.Keys
import Ml87.Glaze.Centred.Statement.Seeds
import Ml87.Glaze.Centred.Statement.Dealt
-- A copy of `Glaze.Centred.Statement.Joined` at the constants of ML-DSA-87.
/-! # The centred row under a generated key

The theorem of proofs/glaze-keygen.md: key generation in five rounds, the list, files and names, and the draws of the signers by programs, in one game. The coins are ideal (`Unforged`) or come from the
lattice engine on real messages, where the values of key generation come from one secret (`OnMessages`). `Closed` and `InNumbers` fix the variances and weights of key generation, the key check in integers, the steering, the programs and the sampler of heavy draws.

**Beside proofs/glaze-keygen.md.** `R` counts the lists of round 1 on which all honest parties open their coins, and the network can raise it to `R₀`. It
multiplies all terms but those of key generation and of the engine.
One reference string, one set of escrow matrices and one set of channel keys serve the engine under all keys, so its terms count the runs under all keys and stand outside `R`. The specification expands them
from each key. So this is a variant of the theorem: lemma F under a generated key, with its part of lemma N3 (d), is in no claim. At `R = 2²⁰`, which (G1) allows, the bound in numbers reads `2⁻⁴³` and under 20.54 bits on the lattice
terms. The end is grid MLWE at deviations under those of ML-DSA-87, so category 5 is not reached and no security level is claimed. The step to the grid adds up
to 0.02 bit inside `lattices`. Identity signatures do not call the verifier's hash (`Statement/Rounds`). Pieces, noises and `ψ` are exact draws, so the price of
their samplers (lemma 11 (a)) and failed draws are absent. The factor `1 + 2⁻⁵³` is the `e^Λ₀` of proofs/glaze-keygen.md. Work is not counted: the limits of
`Statement/Dealt` hold, the solvers draw `R` deals and
check all their rests (about `2⁵⁷` additions for a deal at 17 of 25 with all sets listed, computed), and a call of `pad` draws up to `2²¹` values. All that `Statement/Rounds`, `Statement/Seeds`, `Statement/Names` and `Game/Statement/EngineWire` keep ideal stays ideal. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives)
open Moulin.Engine (Task Account Crs)
open MoulinUnaided.Engine (Rest Consistent)

/-! ## Over ideal coins -/
section
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (n : Numbers) (Qr R R₀ : ℕ)
/-- The counts after key generation and the guess. -/
def keyed : Numbers := guessed { n with qM := 2 * n.qM }
/-- The forger that runs all simulators. -/
def forging [NeZero R] (j : Party Γ.ρ) (A : Adversary (scheme₅ π D test) (Claimed π Γ)) : Forger Γ := let n' := keyed n
  solver' C n'.unnamed Qr U j (recast' (unnamed' C n' Qr (picking test C U n' Qr (planting R₀ C U n Qr R A))))
/-- The bound around the advantages `x` at the end, for programs with the bound `e` on their centres. -/
def bound [Inhabited π.sig.Sig] (A : Adversary (scheme₅ π D test) (Claimed π Γ)) (e x : ℝ) : ℝ := let n' := keyed n
  primitiveTerms C (client R₀ C n Qr R A) + generationLoss n R Γ.ρ.N +
    (1 + 2⁻¹ ^ 53) * R * (nameLoss n' + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n'.unnamed.inPrint Qr x))
/-- **The theorem over ideal coins**, for all rules of steering, cuts that read no `u₀`, sound checks and programs that meet the table of precisions. -/
def Unforged : Prop := ∀ (Γ : Setting) (π : Primitives) [Inhabited π.sig.Sig] (P : Routine Γ.Δ Γ.R) e test C (U : PieceSet Γ.ρ) (n : Numbers) Qr R [NeZero R] R₀ j
  (A : Adversary (scheme₅ π P.draws test) _), Ready Γ test (keyed n).unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → Counted₅ n A →
  let B := forging C U n Qr R R₀ j A
  generated C n Qr R R₀ A ≤ bound C n Qr R R₀ A e (lattices U B) ∧
  ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((keyed n).unnamed.total + 2 ^ 22 * n.Qa)
end

/-! ## With the coins from the engine, and key generation from one secret -/
namespace Engined
variable {Γ : Setting} {π : Coined} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)} (n : Numbers) (Qr R R₀ : ℕ) {cap : ℕ}
/-- Stores the shares `u` of a session under the name of a key and a new name of a pool. -/
def store (w : Dig × B32) (t : Task (setup Γ C cap)) (u : ℕ → Party Γ.ρ → Coin) (g : Config (scheme₀ π D test)) : Config (scheme₀ π D test) :=
  let z := g.shared.coins w.1
  match z.coins w.2, (Moulin.Engine.honest t.old).head? with
  | none, some i₀ => let p : Coins Γ := { set := t.old, order := order t, last := i₀, named := 0, shares := some u }
    { g with shared.coins := update g.shared.coins w.1 { z with coins := update z.coins w.2 (some p) } }
  | _, _ => g
variable (π D test C cap)
/-- The protocol follows the engine. The adversary has no call of the ideal coins. -/
@[reducible] def rest : Rest (setup Γ C cap) (Claimed π.toPrimitives Γ) where
  σ := Config (scheme₀ π D test)
  Z := Hash₀ π Γ
  Q := Move (scheme₀ π D test)
  I := Unit × (Party Γ.ρ → Option (scheme₀ π D test).State)
  W := Dig × B32
  T := Unit
  V := Hashes₀ π Γ
  R := Move.Reply
  ν := laws₀
  init := (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> (scheme₀ π D test).setup
  answer | .ideal _ (.coins ..), g => pure (none, g) | .corrupt _, g => pure (none, g) | x, g => (model₀ π D test R₀ n.Qa n.Qs Qr).answer x g
  takes _ _ := True
  enter w e g := pure ((), store w e.t (fun k i => coinAt (e.shares i) k) g)
  last f g := (decide ·) <$> forged₀ R f g
variable {π D test C cap n Qr R R₀}
/-- The final call of the functionality as a written program. -/
def draw : MoulinUnaided.Engine.Draw (rest π D test C n Qr R R₀ cap) := fun w a u out g =>
  (fun x => ((), store w a.t (OnEngine.kept (C := C) a.t.old x) g)) <$> sample (named a u out).deal
/-- The translator passes moves on, draws the tosses, tests each account and names its shares to the ideal coins of the key. -/
def translator : (x : (rest π D test C n Qr R R₀ cap).Call) → OnEngine.Tossed (setup Γ C cap) →
    Prog (Move (scheme₀ π D test)) Move.Reply ((rest π D test C n Qr R R₀ cap).Reply x × OnEngine.Tossed (setup Γ C cap))
  | .inl (.ideal _ (.coins ..)), w => pure (none, w)
  | .inl (.corrupt _), w => pure (none, w)
  | .inl x, w => (·, w) <$> call x
  | .inr (none, .toss ρ v), w => if w.length < cap then
      (fun g => (some g, (ρ, v, g) :: w)) <$> sample (Common.unif Moulin.Engine.Coin) else pure (none, w)
  | .inr (some y, .final a u out), w => if Consistent layout w a u out then let p := named a u out
      (fun _ => (some (), w)) <$> call (Move.ideal (S := scheme₀ π D test) none (.coins y.1 ⟨.make y.2 p.set p.order p.last p.named, rfl⟩)) else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
open MoulinUnaided.EngineWire (naming guesses)
variable {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (r : ℕ) (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ (Claimed π.toPrimitives Γ))
/-- The chance of a forgery, the adversary over ideal coins, the bound around `x` and the counts, as in `Game/Statement/EngineWire`. -/
def forgery : ℝ := OnWire.chance (rules r) ((rest π D test C n Qr R R₀ cap).after layout) A
def reduce : Adversary (scheme₀ π D test) (Claimed π.toPrimitives Γ) := fun i => Prod.fst <$>
  ((MoulinUnaided.Engine.Shared.simulator (F := (rest π D test C n Qr R R₀ cap).face) (naming OnWire.limits _) (rules r)).run (OnWire.compile A) i).serve translator []
def terms (m q : ℕ) : ℝ × ℝ × ℝ := let K := (draw (n := n) (Qr := Qr) (R := R) (R₀ := R₀)).after layout; let ν := naming OnWire.limits (setup Γ C cap)
  (MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (OnWire.compile A), MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (OnWire.compile A),
    OnWire.cost (rules r) ((rest π D test C n Qr R R₀ cap).after layout) A m q)
def total (m q : ℕ) (x : ℝ) : ℝ := let t := terms r A m q; t.1 + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (t.2.1 + x) + t.2.2
def Counted : Prop := ∀ x, Law.Calls (· matches .base (.inl (.oracle _))) (A x) n.q ∧ Law.Calls (! · matches .base (.inl (.oracle _)) | .G _) (A x) (n.qM / 2)
/-- The advantages in these terms, each less its part that is no advantage. -/
def advantages (m q : ℕ) : ℝ := let t := terms r A m q
  (t.1 - 128 * (naming OnWire.limits (setup Γ C cap)).cover.card / 2 ^ 294) + Moulin.Engine.factor r * (t.2.1 - r * 2 ^ (-135 : ℝ)) + (t.2.2 - guesses Φ m q)

/-- **A forger on real messages is a forger over ideal coins**, with at most `r` runs of single parties under all keys. -/
def ToCoins : Prop := ∀ (Γ : Setting) π (D : Draws Γ.Δ Γ.R) test C n Qr R R₀ cap (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r
  (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ _) m q, Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → MoulinUnaided.EngineWire.Bounded A m q → Counted A →
  forgery r A ≤ total r A m q (generated₀ C n Qr R R₀ (reduce r A)) ∧ Counted₀ n (reduce r A)
/-- **The theorem on real messages.** -/
def OnMessages : Prop := ∀ (Γ : Setting) (π : Coined) [Inhabited π.sig.Sig] (P : Routine Γ.Δ Γ.R) e test C (U : PieceSet Γ.ρ) (n : Numbers) Qr R [NeZero R] R₀ j cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (A : MoulinUnaided.EngineWire.Attacker (rest π P.draws test C n Qr R R₀ cap).face Φ _) m q,
  Ready Γ test (keyed n).unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → Counted A →
  let A' := unseeded₀ C (reduce r A); let B := forging C U n Qr R R₀ j A'
  forgery r A ≤ total r A m q (secretLoss n Γ.ρ.N + bound C n Qr R R₀ A' e (lattices U B)) ∧
  ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((keyed n).unnamed.total + 2 ^ 22 * n.Qa)
/-- **The same with no clause on `R`**: for each cap in the win, however large, the bound holds at `R₀`. -/
def NoClause : Prop := ∀ (Γ : Setting) (π : Coined) [Inhabited π.sig.Sig] (P : Routine Γ.Δ Γ.R) e test C (U : PieceSet Γ.ρ) (n : Numbers) Qr R R₀ [NeZero R₀] j cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (A : MoulinUnaided.EngineWire.Attacker (rest π P.draws test C n Qr R R₀ cap).face Φ _) m q,
  Ready Γ test (keyed n).unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → Counted A → let A' := unseeded₀ C (reduce r A)
  forgery r A ≤ total r A m q (secretLoss n Γ.ρ.N + bound C n Qr R₀ R₀ A' e (lattices U (forging C U n Qr R₀ R₀ j A')))

/-! ## All choices made -/
/-- A claim for each class with `T < N` at the variances of key generation, each list that passes CheckList and starting values of the programs with 21 bits. -/
def AtLists (claim : ∀ (Γ : Setting) (_ : Draws Γ.Δ Γ.R) (_test : ℕ → Pair → Prop), Prop) : Prop := ∀ reciprocal root, Starts reciprocal root →
  ∀ ρ ∈ rows, ρ.fixed → ∀ L : Listing ρ, L.Checks → claim (L.setting ρ.cut) ((L.dealer ρ.cut).code reciprocal root).draws ρ.passes
/-- **The theorem with all choices made.** No premise on weights, check, steering, sampler or figures is left, and none on programs but the starting values. -/
def Closed : Prop := AtLists fun Γ D test => ∀ Qa Qs k qM, let n := Numbers.proved 1 Qa Qs k qM
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (keyed n).unnamed.total ≤ 2 ^ 180 → ∀ (π : Coined) [Inhabited π.sig.Sig] C (U : PieceSet Γ.ρ) Qr R [NeZero R] R₀ j cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → Counted A → let A' := unseeded₀ C (reduce r A); let B := forging C U n Qr R R₀ j A'
  forgery r A ≤ total r A m q (secretLoss n Γ.ρ.N + bound C n Qr R R₀ A' (2 ^ (-44.4 : ℝ)) (lattices U B)) ∧
  ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((keyed n).unnamed.total + 2 ^ 22 * Qa)
/-- **The bound in numbers**, at `R₀ ≤ 2²⁰` runs of a party as (G1) allows, `2¹²⁸` calls in all, `2⁷²` attempts and messages, `2⁶⁴` answered blocks, runs of the engine and first steps of pools,
`2¹⁸⁰` calls of `G` and tags of 256 bits. -/
def InNumbers : Prop := AtLists fun Γ D test => ∀ Qa Qs k qM, let n := Numbers.proved 1 Qa Qs k qM
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (keyed n).unnamed.total ≤ 2 ^ 128 → ∀ (π : Coined) [Inhabited π.sig.Sig] C (U : PieceSet Γ.ρ) Qr R [NeZero R] R₀ j cap
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (A : MoulinUnaided.EngineWire.Attacker (rest π D test C n Qr R R₀ cap).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → Counted A → R₀ ≤ 2 ^ 20 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A' := unseeded₀ C (reduce r A)
  forgery r A ≤ R / 2 ^ 63 + advantages r A m q + 1.0003 * (primitiveTerms C (client R₀ C n Qr R A') +
    2 ^ (0.5 : ℝ) * R * max (2⁻¹ ^ 192) (lattices U (forging C U n Qr R R₀ j A') + 2⁻¹ ^ 199))
end Engined

end Glaze.Game.Generated
