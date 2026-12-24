import Glaze.Finer.Game.Statement.WiredRuns
import Glaze.Finer.Game.Statement.EngineWire
-- A copy of `Glaze.Game.Statement.WiredEngine` for cells of 11 bits and more signers.
/-! # Glaze with key generation and with its coins from the lattice engine

The game of `Statement/Wired`, where the coins of all keys come from the engine, as in `Statement/Engine` and `Statement/EngineWire`. The network names the key and the pool
under which a session stores its shares, and a session stores nothing under a key that no honest party has loaded.

**A variant with one reference string.** Here one string, one set of escrow matrices and one set of channel keys serve all keys, so the engine's terms count the runs under all
keys and stand outside the factor `R`. The specification expands string and matrices from each public key, and proofs/glaze.md plants them for one view and pays `R` on the engine's
terms too. All that the three files keep ideal stays ideal, but for the coins. On real messages the engine's pair keys are still ideal, where proofs/glaze.md hashes them from the pair
keys of key generation. The signers draw exactly, so the terms for their samplers are absent. `store`, `rest` and `translator` differ from those of `Statement/Engine` in the name
of the key, the test that it is loaded, and the adversary's calls of the register.

**Counts.** On real messages `l` moves that call no oracle need `qM = 2 l` in `CountedW`, and key generation doubles them again. So `OnRealMessages` and `ClosedEngine` read
premises, bound and cap at `Q = k + 2³⁰ (4 l) + 2²³ (4 l + 1) + 2¹⁸ Qa` for `k` calls of the protocol's oracles.

No honest run is shown in this game. Work is not counted: the engine's solvers run all key generations and key checks in place of a dealer, and all other solvers run the
compiler and the engine's simulator. These draw about `2³³` entries for a call of `G`, so the lattice terms have content only under about `2¹⁵⁹` such calls (estimated), and `Statement/Parted` has no
form with key generation. No claim joins `ClosedEngine` to `Priced` and `Figure`. The limits that `Statement/Generated` names and the difference that `Statement/Wired` lists hold here too. -/
noncomputable section
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Moulin.Engine (Task Account Crs)
open MoulinUnaided.Engine (Rest Consistent)
open OnEngine (setup blocks layout coinAt named rules)
variable {Γ : Setting} {π : Suite Γ.ρ} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {cap : ℕ}

/-- Stores the shares `u` of a session under a loaded key and a new name. -/
def store (w : Ident Γ.ρ × B32) (t : Task (setup Γ C cap)) (u : ℕ → Party Γ.ρ → Coin) (g : Config (scheme₆ π test)) : Config (scheme₆ π test) :=
  let z := g.shared.coins w.1
  match z.coins w.2, (Moulin.Engine.honest t.old).head? with
  | none, some i₀ => let p : Coins Γ := { set := t.old, blocks := blocks t, last := i₀, named := 0, shares := some u }
    if w.1 ∈ g.shared.live then { g with shared.coins := update g.shared.coins w.1 { z with coins := update z.coins w.2 (some p) } } else g
  | _, _ => g
variable (π test C cap) (n : Numbers) (Qr : ℕ) (R : Log (scheme₆ π test) → ℕ) (R₀ : ℕ)
/-- The protocol follows the engine. The adversary has no call of the ideal coins. The cap `R` on views may read the log. -/
@[reducible] def rest : Rest (setup Γ C cap) (Claimed π) where
  σ := Config (scheme₆ π test)
  Z := Hash₆ Γ
  Q := Move (scheme₆ π test)
  I := Unit × (Party Γ.ρ → Option (scheme₆ π test).State)
  W := Ident Γ.ρ × B32
  T := Unit
  V := Hashes₆ Γ
  R := Move.Reply
  ν := laws₆
  init := (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none), ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> (scheme₆ π test).setup
  answer | .ideal _ (.coins ..), g => pure (none, g) | .corrupt _, g => pure (none, g) | x, g => (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).answer x g
  takes _ _ := True
  enter w e g := pure ((), store w e.t (fun k i => coinAt (e.shares i) k) g)
  last f g := (decide ·) <$> forgedOn (fun _ vk m s => pure (π.checks vk m s)) (R g.log) f g
variable {π test C cap n Qr R R₀}
/-- The final call of the functionality as a written program. -/
def draw : MoulinUnaided.Engine.Draw (rest π test C cap n Qr R R₀) := fun w a u out g =>
  (fun x => ((), store w a.t (OnEngine.kept (C := C) a.t.old x) g)) <$> sample (named a u out).deal
/-- The translator passes moves on, draws the tosses, tests each account and names its shares to the ideal coins of the key. -/
def translator : (x : (rest π test C cap n Qr R R₀).Call) → OnEngine.Tossed (setup Γ C cap) →
    Prog (Move (scheme₆ π test)) Move.Reply ((rest π test C cap n Qr R R₀).Reply x × OnEngine.Tossed (setup Γ C cap))
  | .inl (.ideal _ (.coins ..)), w => pure (none, w)
  | .inl (.corrupt _), w => pure (none, w)
  | .inl x, w => (·, w) <$> call x
  | .inr (none, .toss ρ v), w => if w.length < cap then
      (fun g => (some g, (ρ, v, g) :: w)) <$> sample (Common.unif Moulin.Engine.Coin) else pure (none, w)
  | .inr (some y, .final a u out), w => if Consistent layout w a u out then let p := named a u out
      (fun _ => (some (), w)) <$> call (Move.ideal (S := scheme₆ π test) none (.coins y.1 ⟨.make y.2 p.set p.blocks p.last p.named, rfl⟩)) else pure (none, w)
  | .inr (some _, .toss ..), w => pure (none, w)
  | .inr (none, .final ..), w => pure (none, w)
def translate (B : (rest π test C cap n Qr R R₀).I → Prog (rest π test C cap n Qr R R₀).Call (rest π test C cap n Qr R R₀).Reply (Claimed π)) :
    Adversary (scheme₆ π test) (Claimed π) := fun i => Prod.fst <$> (B i).serve translator []
variable (C n Qr R R₀) in
/-- The chance of a forgery over ideal coins. -/
def won (A : Adversary (scheme₆ π test) (Claimed π)) : ℝ := (Env.random laws₆).Pr ((modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game C
  (fun a g => forgedOn (fun _ vk m s => pure (π.checks vk m s)) (R g.log) a g) A)

/-! ## Over the engine's ideal channels -/
section
variable (r : ℕ) (A : (rest π test C cap n Qr R R₀).I × Crs (setup Γ C cap) →
  Prog (Moulin.Engine.Move (rest π test C cap n Qr R R₀).face) Moulin.Engine.Move.Reply (Claimed π))
/-- The chance of a forgery, the adversary over ideal coins, the bound around `x`, and the counts, as in `Statement/Engine`. -/
def forgery : ℝ := (((rest π test C cap n Qr R R₀).after layout).real (rules r)).chance A
def reduce : Adversary (scheme₆ π test) (Claimed π) :=
  translate ((Moulin.Engine.simulator (F := (rest π test C cap n Qr R R₀).face) (rules r)).run A)
def total (x : ℝ) : ℝ := let K := (draw (n := n) (Qr := Qr) (R := R) (R₀ := R₀)).after layout
  K.trapdoorTerms (rules r) A + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (K.hidingTerms (rules r) A + x)
def Counted : Prop := ∀ x, Law.Calls (· matches .base (.inl (.oracle _))) (A x) n.q ∧ Law.Calls (! · matches .base (.inl (.oracle _))) (A x) n.qM
end
/-- **A forger on the engine is a forger over ideal coins**, with at most `r` runs of single parties under all keys. -/
def ToCoins : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C cap n Qr R R₀ r A, Γ.ρ ∈ rows → #C < Γ.ρ.T →
  Counted (π := π) (test := test) (C := C) (cap := cap) (n := n) (Qr := Qr) (R := R) (R₀ := R₀) A →
  forgery r A ≤ total r A (won C n Qr R R₀ (reduce r A)) ∧ Counted₆ n (reduce r A)

/-! ## On the engine's real messages -/
section
open MoulinUnaided.EngineWire (naming)
variable {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (r : ℕ) (A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ (Claimed π))
/-- The same three as in `Statement/EngineWire`. -/
def forgeryW : ℝ := OnWire.chance (rules r) ((rest π test C cap n Qr R R₀).after layout) A
def reduceW : Adversary (scheme₆ π test) (Claimed π) := translate
  ((MoulinUnaided.Engine.Shared.simulator (F := (rest π test C cap n Qr R R₀).face) (naming OnWire.limits _) (rules r)).run (OnWire.compile A))
def totalW (m q : ℕ) (x : ℝ) : ℝ := let K := (draw (n := n) (Qr := Qr) (R := R) (R₀ := R₀)).after layout; let ν := naming OnWire.limits (setup Γ C cap)
  MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (OnWire.compile A) + Moulin.Engine.soundnessError r +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (OnWire.compile A) + x) +
    OnWire.cost (rules r) ((rest π test C cap n Qr R R₀).after layout) A m q
/-- At most `q` calls of the protocol's oracles, and `qM / 2` moves that call no oracle. -/
def CountedW : Prop := ∀ x, Law.Calls (· matches .base (.inl (.oracle _))) (A x) n.q ∧
  Law.Calls (! · matches .base (.inl (.oracle _)) | .G _) (A x) (n.qM / 2)
end
/-- **The same on real messages**, for `m` messages to honest parties and `q` calls of `G`. The forger over ideal coins makes up to twice the moves. -/
def ToCoinsW : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C cap n Qr R R₀ (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r
  (A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ _) m q, Γ.ρ ∈ rows → #C < Γ.ρ.T → MoulinUnaided.EngineWire.Bounded A m q → CountedW A →
  forgeryW r A ≤ totalW r A m q (won C n Qr R R₀ (reduceW r A)) ∧ Counted₆ n (reduceW r A)
/-- **Unforgeability on real messages**, around the bound of `UnforgedWired`. -/
def OnRealMessages : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test C cap n Qr R [NeZero R] R₀ (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r
  (U : PieceSet Γ.ρ) j (A : MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr (fun _ => R) R₀).face Φ _) m q, let n' := doubled n; let B := reduceW r A
  Ready Γ test (guessed n') → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → CountedW A →
  forgeryW r A ≤ totalW r A m q (primitiveTerms C (client R₀ C test n Qr R B) + wireLoss R₀ n Γ.ρ.N + generationLoss n' R₀ Γ.ρ.N +
    (1 + 2⁻¹ ^ 53) * R * (guessed n').inPrint Qr (lattices U
      (solver' C (guessed n') Qr U j (picking test C n' Qr (planting test C n' Qr R₀ R (wiring R₀ C test n Qr B))))))
/-- **All choices made**, around the bound of `ClosedWired`, with no clause on the number of views. Runs, messages, calls of `G`, the length of tags and `R₀` have no cap here. -/
def ClosedEngine : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs k qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs k qM with R := 1 }
  let n' := doubled n
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n').total ≤ 2 ^ 180 → ∀ (π : Suite Γ.ρ) [Inhabited π.sig.Sig] (C : Finset (Party ρ)) cap Qr R₀ [NeZero R₀]
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (U : PieceSet ρ) j
  (A : MoulinUnaided.EngineWire.Attacker (rest π (tried ρ) C cap n Qr (fun w => #(numbered (unsigned w))) R₀).face Φ _) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → CountedW A → let A' := reduceW r A
  let B := solver' C (guessed n') Qr U j (picking (tried ρ) C n' Qr (planting (tried ρ) C n' Qr R₀ R₀ (wiring R₀ C (tried ρ) n Qr A')))
  let bound (x : ℝ) := totalW r A m q (primitiveTerms C (client R₀ C (tried ρ) n Qr R₀ A') + wireLoss R₀ n ρ.N + generationLoss n' R₀ ρ.N +
    (1 + 2⁻¹ ^ 53) * R₀ * (guessed n').inPrint Qr x)
  forgeryW r A ≤ bound (lattices U B) ∧
    ∀ o a key, Law.Calls (fun _ => true) (B o a key) ((guessed n').total + 2 ^ 22 * Qa)
/-- The terms of engine and channels that are no advantages, and those of `WiredFigure` under the engine's factor, are at most `R/2⁶³` at `2⁶⁴` runs, `2⁷²` messages,
`2¹⁸⁰` calls of `G` and tags of 256 bits. In `ClosedEngine` this `R` is `R₀`, up to `2⁴⁰`, where the figure reads `2⁻²³`. -/
def Figure : Prop := ∀ (G : Moulin.Engine.Setup) (Φ : MoulinUnaided.EngineWire.Suite G) (r m q : ℕ) (n : Numbers) (R R₀ Qr N : ℕ), let n' := doubled n
  r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 → N ≤ 25 → 1 ≤ R → R₀ ≤ 2 ^ 40 → (guessed n').total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → n.Qa ≤ 2 ^ 72 →
  (128 * #(MoulinUnaided.EngineWire.naming OnWire.limits G).cover / 2 ^ 294 : ℝ) + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) +
    MoulinUnaided.EngineWire.guesses Φ m q + Moulin.Engine.factor r * (wireLoss R₀ n N + generationLoss n' R₀ N + (1 + 2⁻¹ ^ 53) * R *
      ((guessed n').total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165)) ≤ R / 2 ^ 63
/-- An adversary over ideal coins that calls no coins, as a network that starts no session of the engine. -/
def lifted {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)} (A : Adversary (scheme₆ π test) (Claimed π)) :
    MoulinUnaided.EngineWire.Attacker (rest π test C cap n Qr R R₀).face Φ (Claimed π) := fun x => (A x.1).via fun y =>
  (·.getD (match y with | .oracle z => (laws₆ z).support_nonempty.some | .step .. | .corrupt _ | .ideal .. => none)) <$>
    call (MoulinUnaided.EngineWire.Move.base (F := (rest π test C cap n Qr R R₀).face) (Γ := Φ) (.inl y))
/-- **Control.** If each identity signature passes, the network of `Generated.NeedsSignatures` forges for certain in the game of `ClosedEngine`. -/
def NeedsSignatures : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test cap n Qr R₀ (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ cap)) r M,
  (∀ k m s, π.checks k m s) → forgeryW (π := π) (test := test) (n := n) (Qr := Qr) (R := fun w => #(numbered (unsigned w))) (R₀ := R₀) (Φ := Φ) r
    (lifted (pretender M)) = 1

end Glaze.Game.Generated.Engined
