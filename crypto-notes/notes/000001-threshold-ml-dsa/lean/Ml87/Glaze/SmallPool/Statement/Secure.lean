import Ml87.Glaze.Joined.Statement.Secure
import Ml87.Glaze.Joined.Statement.Programmed
import Ml87.Glaze.Joined.Statement.Driven
import Ml87.Glaze.SmallPool.Statement.Session
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: Theorem S on the engine

The claims of `Joined/Statement/Secure` and the two on the engine in `Joined/Statement/Programmed`, word for word, for the session of `Statement/Session`. They are variants of Theorem S, with the model
and the limits that `SmallPool/Main` states for the engine with ideal channels. `Refused.Swaps` and `SwapsDrawn` (proved in `Joined/Proof/Whole/Refused` and
`Joined/Proof/Draws/Join`) hold over each session, so they lift the loss
by a refused command to move the key here too.

**Ranges**, with nobody corrupt. The count `r` of runs is free, and small pools use it up sooner than the pools for which the joined files give ranges. On five
pools (five blocks on the rows 201, 202, 203, 221 and 205), `Qa = 2⁷²` needs `r` from `2^69.6` (row 203) to `2^71.7` (row 205). There the engine has `2^75.4` to
`2^77.5` advantages, which have content only under `2^116.6` to `2^114.5` steps on the
yardstick of `2¹⁹²` steps, its soundness term is `2^-61.1` to `2^-59.0`, and its factor costs 0.02 to 0.09 bit. Five blocks need `2^71.9` on row 204 and `2^72.7` on row 225. One block needs `2^71.9` to `2^75.1`,
with up to `2^80.9` advantages, the term `2^-55.6` and 0.88 bit. All these exceed the cap `2⁶⁴` of `InNumbers`. This cap covers `2^64.3` to `2^66.4` attempts on
the five pools, `2^63.3` at five blocks of row 225,
and `2^60.9` to `2^64.1` at one block. On the five pools it holds `2^61.7` to `2^63.5` blocks, and `2^59.4` to `2^61.2` pools (proofs/glaze-small-pool.md counts fewer runs for a
pool, as `T - 1` parties are corrupt), with
`2^68.7` to `2^69.8` advantages, which have content only under `2^122.2` to `2^123.3` steps. Each solver plays all runs and draws three tosses of `2^32.8` entries in each. This alone puts the
engine's terms at `2^-12.6` (row 203) to `2^-8.4` (row 205), at `2^-1.7` for one block on row 225, and at `2^-24.9` to `2^-23.8` at the cap of `InNumbers`.

**The format is not the level.** The argument and the engine stay at level 192, and the bounds do not reach category 5. The step to the grid stands inside the ends, at 0.02 bit, or at half a bit from row 221
on. With it the loss beside `log₂ R` and the engine's factor at `2⁻¹⁹²` is 0.55 bit on the rows 201 to 205 and 1.03 bits on the narrower key, or 1.13 and 1.61 bits with the programs of the code, which cost 0.58 bit.

**The honest run** is one path of positive chance, with one pool, nobody corrupt and tosses of weight zero, so the final check passes any opened values on it. A session whose members guess their shares
also meets `Plays`, and the event of `Signs` holds the key zero. So these claims show that each value is reached, and `Values` and `Gives` alone test the program. No run holds pools of both families under one
key, and none uses the programs of `WithCode`. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image

/-- **Theorem S on the engine**, for Theorem A: the claim `OnEngine.Secure` with this session. -/
def Secure : Prop := ∀ (Γ : Setting) oneKey d r (n : Numbers) C (U : PieceSet Γ.ρ) j (A : Adversary (protocol Γ (engine Γ C r) oneKey d) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 → let n' := n.unnamed.extracted; let B := solver n'.delayed C U j (reduce (lowered n C A))
  forgery n C A ≤ upperLoss n d Γ.ρ.N + total n' (lowered n C A) (n'.delayed.boarded Γ.ρ (hardness U B)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
def otherTerms {Γ : Setting} {τ : Testing} {C : Finset (Party Γ.ρ)} {r : ℕ} (n : Numbers) (A : Adversary (scheme₂ Γ τ (engine Γ C r)) (Forgery (types Γ))) : ℝ :=
  total n A 0 - Moulin.Engine.soundnessError r
def ForLists (cap : ℕ) (claim : ∀ (_ : Numbers) (_d _N _r : ℕ) (_win _other _x : ℝ), Prop) : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ oneKey d r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (protocol Γ (engine Γ C r) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ cap → let n' := n.unnamed.extracted
  claim n d ρ.N r (forgery n C A) (otherTerms n' (lowered n C A)) (hardness U (solver n'.delayed C U j (reduce (lowered n C A))))
/-- **The same for the setting of a list**, and **in numbers**: the bounds of `OnEngine.Closed` and `OnEngine.InNumbers`. -/
def Closed : Prop := ForLists (2 ^ 180) fun n d N r win other x =>
  win ≤ seedLoss n d N + other + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint x
def InNumbers : Prop := ForLists (2 ^ 128) fun n d _ r win other x => d ≤ 2 ^ 100 → r ≤ 2 ^ 64 →
  win ≤ 1 / 2 ^ 64 + n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d + other + 2 ^ (0.529 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)
/-- **Theorem S for Corollary A1** of proofs/glaze-joined.md, for programs that meet the tables, and for the programs of the code. -/
def WithSamplers : Prop := ∀ (Γ : Setting) P T e η oneKey d r (n : Numbers) C (U : PieceSet Γ.ρ) j
  (A : Adversary ((sampling P T).protocol (engine Γ C r) oneKey d) (Forgery (types Γ))), Γ.Specified n → Γ.Tabled P T e η → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 →
  let n' := n.unnamed.extracted; let A' := Draws.lowered n C A; let B := solver n'.delayed C U j (reduce A')
  Draws.forgery n C A ≤ seedLoss n d Γ.ρ.N + nameLoss n +
    n.sampled (Γ.ρ.N - #C) e η (total n' A' (n'.delayed.boarded Γ.ρ (hardness U B)) + proofLoss n.unnamed Γ.ρ.N) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
def WithCode : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more reciprocal root, Starts reciprocal root →
  let Γ := L.written cut more
  ∀ oneKey d r (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (Draws.protocol (Γ := Γ) (Joined.coded Γ.line reciprocal root) (engine Γ C r) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ 2 ^ 180 →
  let n' := n.unnamed.extracted; let A' := Draws.lowered n C A
  Draws.forgery n C A ≤ seedLoss n d ρ.N + nameLoss n + 2⁻¹ ^ 290 + Qa / 2 ^ 204 + 2 ^ (0.58 : ℝ) *
    max (2⁻¹ ^ 192) (otherTerms n' A' + Moulin.Engine.soundnessError r + Moulin.Engine.factor r * n.inPrint (hardness U (solver n'.delayed C U j (reduce A'))))

/-! ## An honest network -/
section
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} (a : ℕ) (T : Finset (Party Γ.ρ)) (B : Order Γ)
/-- The task of a pool, where the number `a` holds the bytes above the name. -/
def number : ℕ := OnEngine.coded B + 2 ^ 24 * 256 ^ 64 * a
def task : Moulin.Engine.Task (setup Γ C) := ⟨.batch T 0 (number a B) 4⟩
/-- The honest network of `Joined/Statement/Driver`, on this task. -/
def summed (m : Party Γ.ρ → Moulin.Engine.Body (setup Γ C)) : Moulin.Engine.Common (setup Γ C) :=
  ⟨MoulinUnaided.Engine.Witness.common (task a T B) (layout (task a T B)) m, fun i => if i ∈ T then .inl (seatOf T i) else .inr 0, fun _ => [], 0⟩
def relay (n : ℕ) (y : Party Γ.ρ → Moulin.Engine.Seen (setup Γ C)) : Calling Γ C (Party Γ.ρ → Moulin.Engine.Seen (setup Γ C)) :=
  (List.range n).foldlM (fun y _ => let m j := (y j).elim {} (·.1)
    roll T fun j => call (R := Net.Reply) (.reply (seatOf T j) (summed a T B m) (MoulinUnaided.Engine.Witness.held (task a T B) (layout (task a T B)) m j))) y
variable (Γ C) in
def driver (r : ℕ) : (engine Γ C r).Driver where
  before id T B := do
    let _ ← relay a T B (3 + (pool (task (C := C) a T B)).R) (← roll T fun j => call (R := Net.Reply) (.start j T (number a B)))
    (T.sort (· ≤ ·)).forM fun j => (fun _ => ()) <$> call (R := Net.Reply) (.seat id (seatOf T j))
  after _ T B := do let _ ← relay a T B 4 fun _ => some ({}, 0); (fun _ => ()) <$> call (R := Net.Reply) (.pass 0)
end
/-- The family byte 1 and the seven bytes of a shape. -/
def Shape.number (x : Shape) : ℕ := Nat.ofDigits 256 [1, x.c.toNat, x.l.toNat, x.h.toNat, x.t.toNat, x.g₄, x.g₃, x.g₂]
/-- **Both families are served.** The task that names an accepted shape runs on squares with this shape, and the task with no byte above the name runs by kinds, at each cap on tosses. -/
def Named : Prop := ∀ [Cap] (Γ : Setting) C (T : Finset (Party Γ.ρ)) (B : Order Γ), B.row < 256 → B.blocks < 2 ^ 16 → B.file = [] → #T = B.line.T' →
  (∀ x : Shape, x.Accepted (request B) → let t := task (C := C) x.number T B; Served t ∧ layout t = (onSquares (request B) x).layout True _) ∧
  ((request B).Accepted → let t := task (C := C) 0 T B; Served t ∧ layout t = (request B).layout True _)
/-- **The session can be played**, for each family and shape that is served. -/
def Plays : Prop := ∀ (Γ : Setting) a r id (T : Finset (Party Γ.ρ)) (B : Order Γ), Γ.OnLines → Γ.ρ.N ≤ r → Γ.ρ.T ≤ #T → B.row < 256 → B.blocks < 2 ^ 16 → B.file = [] →
  Served (task (C := ∅) a T B) → (driver Γ ∅ a r).Plays id T B
/-- **The protocol signs** on each such pool, with a positive chance. -/
def Signs : Prop := ∀ (Γ : Setting) a r oneKey d Qa Qs kept (J : Job Γ) last R, 0 < d → Γ.OnLines → Γ.R = .spec → Γ.Sound R → J.B.file.length = 619072 →
  J.Fits Qa Qs → 0 < J.B.blocks → last ∈ J.S → Γ.ρ.N ≤ r → J.B.row < 256 → Served (task (C := ∅) a J.S J.B) → 0 < drivenSigns (driver Γ ∅ a r) J oneKey d Qa Qs kept last

end Glaze.Game.Joined.OnEngine.Squares
