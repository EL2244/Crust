import Ml87.Glaze.Game.Statement.Engine
import Ml87.Glaze.MoulinUnaided.Statement.EngineCompiled
-- A copy of `Glaze.Game.Statement.EngineWire` at the constants of ML-DSA-87.
/-! # Glaze with its coins from the lattice engine on real messages

The claims of `Statement/Engine`, where the engine's rounds travel on the real messages of `MoulinUnaided/Statement/EngineWire`: running digests,
tags under a PRF, hash commitments and tosses from a random oracle `G`. This is the part of lemma F of the proof on digests, tags and tosses.
One point changes. There a batch reads the escrow matrices of an earlier key generation on the engine. Glaze has none, so a pool reads
the constant matrices, one for each party (`desk`), and the first honest party starts no session that deals.

*Ideal:* nonces, coins, the reference string with the escrow matrices, the keys of honest pairs, the store of outputs, and names of pools
that serve once. The specification expands the matrices under a hash of the public key, hashes the channel keys from the pair keys of the
signing key, and hashes the name from the last digest. These steps of lemma F are in no claim here.
*Differences:* a pair has a key for each count of blocks, where the specification has one key, and `G` is apart from Glaze's oracles. The term for collisions reads whole tasks and replies of the model, so it is 1 for a digest that skips unused fields, as the specified one does, and a network that fills them; `Game/Bytes` and `Game/OnCalls` bound it for networks in form.
*Named by the adversary:* the pad of the key step. *Left out:* the pads of openings. `Statement/EngineParts` adds calls of `G` for one part
and a real pad in the key step. All else is as the two files list it.
`Witness/Engine` shows that a pool reads the matrix of each party. `Witness/WireSigns` shows that an honest run signs on real messages with a
positive chance, with no rate and no corrupt party.
*Terms*, for `r` runs, `m` messages to honest parties and `q` calls of `G`. The engine's terms count 256 names of matrices in place of the parties:
`8192 + 262 r` advantages, where proofs/glaze.md has `32 (T - 1) + r (2 (N - T + 1) + 5)`. Tags cost `256 m` guesses and tosses `6 (q + 520 m)²/2⁵¹²`. The term
for the PRF is one advantage under all keys, up to one for each run and peer. One call of `G` makes each solver draw a whole toss, of about
`2³³` entries, or 128 matrices, and work is not counted. -/
noncomputable section
namespace Glaze.Game.OnWire
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs nth)
open MoulinUnaided (EngineWire.Desk EngineWire.Code EngineWire.toPrf EngineWire.below EngineWire.Attacker EngineWire.Move)
open MoulinUnaided.EngineWire (Suite Limits Open Net wire constants toHash guesses naming compiling Bounded)

/-! ## The real network, with the constant matrices from the start -/
section
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G}
/-- Committee 0, and no session that deals. -/
def limits : Limits := ⟨0, 0⟩
/-- The channel code starts with the constant matrices as those of committee 0, where party `j` has the index `j + 1`. -/
def desk (s : Crs G) : EngineWire.Desk G := ⟨fun _ => none, fun _ => {}, fun _ => [], fun x => if x = (0, 0) then some (nth s.W ·) else none⟩
variable (ρ : Moulin.Engine.Rules G) (K : After F α) (A : EngineWire.Attacker F Φ α)
def wired (x : F.I × Crs G) : EngineWire.Code F Φ α := Prod.fst <$> (A x).serve (wire limits x.2.W) (desk x.2)
/-- The real game with the streams of honest pairs left open. -/
def openGame : Open K Φ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (wired A (i, s)).serve (EngineWire.below ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
def chance : ℝ := (Env.random K.ν).Pr (Prod.fst <$> (EngineWire.toPrf K (openGame ρ K A)).serve (underKeys Φ.F) fun _ => none)
/-- What real messages cost, for `m` messages to honest parties and `q` calls of `G`. -/
def cost (m q : ℕ) : ℝ := let D := openGame ρ K A
  prfMany (.random K.ν) Φ.F (EngineWire.toPrf K D) + collision (.random K.ν) (fun y => pure (Φ.hash y)) (toHash K D) + guesses Φ m q
/-- The compiler to the engine's network. It runs the adversary once, with the same channel code. -/
def compile (x : F.I × Crs (naming limits G).N) : Net F α :=
  Prod.fst <$> (wired A (x.1, (naming limits G).str x.2 ⟨.make 0⟩)).serve (compiling limits x.2)
    (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩)
end

/-! ## The joined game -/
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R))
abbrev Attacker := EngineWire.Attacker (rest C R M).face Φ (Forgery (types Γ))
variable {M Φ} (r : ℕ) (A : Attacker M Φ)
/-- **The chance of a forgery**, with at most `r` runs of the engine on real messages. -/
def forgery : ℝ := chance (rules r) ((rest C R M).after layout) A
/-- The adversary over ideal coins: the compiler and the engine's simulator around `A`, under the translator. -/
def reduce : Adversary P.scheme (Forgery (types Γ)) :=
  translate ((MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face) (naming limits _) (rules r)).run (compile A))
/-- The bound, if `x` bounds the chance over ideal coins. -/
def total (m q : ℕ) (x : ℝ) : ℝ := let K := (draw (M := M)).after layout; let ν := naming limits (setup Γ C R)
  MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (compile A) + Moulin.Engine.soundnessError r +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (compile A) + x) +
    cost (rules r) ((rest C R M).after layout) A m q
def isOracle : EngineWire.Move (rest C R M).face Φ → Bool | .base (.inl (.oracle _)) => true | _ => false
def isMove : EngineWire.Move (rest C R M).face Φ → Bool | .base (.inl (.oracle _)) | .G _ => false | _ => true
/-- At most `k` calls of the protocol's oracles, and `l / 2` moves that call no oracle. -/
def Counted (k l : ℕ) : Prop := ∀ x, Law.Calls isOracle (A x) k ∧ Law.Calls isMove (A x) (l / 2)

/-! ## The claims -/
/-- **A forger on real messages is a forger over ideal coins**, but for the terms of the engine and of its channels. -/
def ToCoins : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) r (A : Attacker M Φ) m q,
  Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → Bounded A m q →
  forgery r A ≤ total r A m q (OnEngine.advantage M C (reduce r A)) ∧ ∀ k l, Counted A k l → Moves k l (reduce r A)
/-- **Unforgeability on real messages**, with the bound of `Unforgeable` inside these terms. -/
def Secure : Prop := ∀ (Γ : Setting) C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
  (A : Attacker (P := glaze Γ) (model₃ Γ n.Qa n.Qs Qr) Φ) m q, Γ.Specified n → C ⊆ U.1 → Bounded A m q → Counted A n.q n.qM → let B := solver C n Qr U j (reduce r A)
  forgery r A ≤ total r A m q (bound n Qr Γ.ρ.N (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- The join, with the claim over ideal coins as a hypothesis. -/
def Joined : Prop := Unforgeable → Secure
/-- The terms that are no advantages, at `2⁶⁴` runs, `2⁷²` messages, `2¹⁸⁰` calls of `G` and tags of 256 bits. -/
def Small : Prop := ∀ (G : Setup) (Φ : Suite G) r m q, r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  (128 * #(naming limits G).cover / 2 ^ 294 : ℝ) + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) +
    guesses Φ m q ≤ 1 / 2 ^ 66 + 1 / 2 ^ 148

end Glaze.Game.OnWire
