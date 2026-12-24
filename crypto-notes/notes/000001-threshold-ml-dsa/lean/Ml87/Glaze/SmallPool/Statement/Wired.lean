import Ml87.Glaze.Joined.Statement.Wired
import Ml87.Glaze.Joined.Statement.DriverWire
import Ml87.Glaze.SmallPool.Statement.Secure
import Ml87.Glaze.SmallPool.Statement.OnWire
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: Theorem S on real messages

The bounds of `Joined/Statement/Wired`, word for word, for the session of `Statement/OnWire`, and the honest network of `DriverWire` on a served task. The limits in the heads of these files hold, and their ranges on `r`, advantages, keys and calls of `G` do not.

**Ranges**, with nobody corrupt, on the yardstick of `2¹⁹²` steps. The engine has `8,192 + 262 r` advantages, and `Statement/Secure` gives `r`, the soundness
term and the factor. At `Qa = 2⁷²` the five pools of that file give `2^77.6` (row 203) to `2^79.8` (row 205) advantages, which have content only under `2^114.4`
to `2^112.2` steps, or `2^81.6` to `2^79.5` calls of `G`, while the cap admits about `2¹⁵⁷` such calls. The PRF
serves up to `2^73.5` to `2^76.3` keys, and the soundness term is `2^-61.1` to `2^-59.0`, so `Wire.Small` reaches none of these pools. Each solver plays all runs and draws three tosses of `2^32.8` entries in each. This
alone puts the engine's terms at `2^-10.4` to `2^-6.1`. One block on row 225 gives `2^83.1` advantages, `2^79.6` keys and terms above 1. At the cap of `2⁶⁴`
runs in proofs/glaze-small-pool.md there are `2^72.0` advantages, with content
under `2^120.0` steps, the tosses give `2^-21.6`, and `Wire.Small` applies for tags of 256 bits and up to `2¹⁰⁶` moves.

The honest run has the limits that `Statement/Secure` names, with escrow matrices zero and one value for all keys. It also runs with empty tags, and no control wins on real messages. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Function Classical
open Finset hiding image
open MoulinUnaided.EngineWire (Suite Message)
open MoulinUnaided.EngineWire.Witness (answerTo bodies nonces tagsFor)
export OnEngine.Squares (pool task number)

/-- **Theorem S on real messages**, for Theorem A, for at most `r` runs of single parties, under any PRF, hash and encoding. -/
def Secure : Prop := ∀ [Cap] (Γ : Setting) oneKey d C (Φ : Suite (setup Γ C)) r (n : Numbers) (U : PieceSet Γ.ρ) j (A : Adversary (protocol Γ (wired Φ r) oneKey d) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 → 128 * n.qM ≤ Cap.R →
  let n' := n.unnamed.extracted; let A' := pruned (lowered n C A); let B := solver n'.delayed C U j (reduce A')
  forgery n C A ≤ upperLoss n d Γ.ρ.N + total n' A' (128 * n.qM) (32 * n.qM) (n'.delayed.boarded Γ.ρ (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- The terms of the engine and its channels, but for the soundness term. -/
def otherTerms [Cap] {Γ : Setting} {τ : Testing} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {r : ℕ} (n : Numbers)
    (A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))) (m q : ℕ) : ℝ := total n A m q 0 - Moulin.Engine.soundnessError r
/-- A claim for the setting of a list and the programs of the code, under the plain win or the stricter one of `Statement/Refused`. -/
def Coded (strict : Bool) : Prop := ∀ [Cap], ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ oneKey d C (Φ : Suite (setup Γ C)) r (R : ℝ) Qa Qs q qM (U : PieceSet ρ) j (A : Adversary (Draws.protocol (Γ := Γ) (Joined.coded Γ.line reciprocal root) (wired Φ r) oneKey d) _),
  let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 180 → 128 * qM ≤ Cap.R →
  let n' := n.unnamed.extracted; let A' := pruned (Draws.lowered n C (bif strict then Draws.swapped A else A))
  (bif strict then Draws.strict n C A else Draws.forgery n C A) ≤ seedLoss n d ρ.N + nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) * max (2⁻¹ ^ 192)
    (otherTerms n' A' (128 * qM) (32 * qM) + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint (hardness U (solver n'.delayed C U j (reduce A'))))
/-- **The same for Corollary A1** of proofs/glaze-joined.md, for the setting of a list and the programs of the code. -/
def WithCode : Prop := Coded false
/-- **The same, where a command to move the key counts for nothing.** -/
def StrictWithCode : Prop := Coded true
/-! ## An honest network -/
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} (a : ℕ) (T : Finset (Party Γ.ρ)) (B : Order Γ)
/-- `n` rounds of the honest coordinator. -/
def relay (n : ℕ) (y : Party Γ.ρ → Option (Message Φ)) : Calling Φ (Party Γ.ρ → Option (Message Φ)) :=
  let t := task a T B
  (List.range n).foldlM (fun y _ => roll T fun j => Option.join <$> call (R := Net.Reply)
    (.act (.reply (seatOf T j) (answerTo t y (layout t)) (MoulinUnaided.Engine.Witness.held t (layout t) (bodies y) j) (tagsFor t y j)))) y
variable (Φ) in
def driver (r : ℕ) : (wired Φ r).Driver where
  before id T B := do
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.start j T (number a B))
    let _ ← relay a T B (3 + (pool (task (C := C) a T B)).R) (← roll T fun j => Option.join <$> call (R := Net.Reply) (.act (.begin (seatOf T j) (nonces (task (C := C) a T B)))))
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))
  after _ T B := do
    let y ← relay a T B 4 (← roll T fun j => call (R := Net.Reply) (.fetch (seatOf T j)))
    (T.sort (· ≤ ·)).head?.elim (pure ()) fun h => (fun _ => ()) <$> call (R := Net.Reply) (.act (.pass 0 (tagsFor (task a T B) y h)))
end
/-- **The engine on real messages can be played**, for each family and shape that is served. -/
def Playable : Prop := ∀ [Cap] (Γ : Setting) (Φ : Suite (setup Γ ∅)) a r id (T : Finset (Party Γ.ρ)) (B : Order Γ), Γ.OnLines → Γ.ρ.N ≤ r → Γ.ρ.T ≤ #T → B.row < 256 →
  B.blocks < 2 ^ 16 → B.file = [] → Served (task (C := ∅) a T B) → (driver Φ a r).Plays id T B
/-- **The protocol signs on real messages**, as `Squares.Signs`. The event names no key there and here. -/
def Signs : Prop := ∀ [Cap] (Γ : Setting) (Φ : Suite (setup Γ ∅)) a r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → Γ.ρ.N ≤ r → J.B.row < 256 → Served (task (C := ∅) a J.S J.B) → 0 < drivenSigns (driver Φ a r) J oneKey d Qa Qs kept last
end Glaze.Game.Joined.OnEngine.Wire.Squares
