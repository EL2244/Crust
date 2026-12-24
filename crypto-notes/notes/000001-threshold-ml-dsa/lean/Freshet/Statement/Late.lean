import Freshet.Statement.Core
/-! # The one-signer core with one term of MLWE

`Core.BoundAnswer` reduces the core to one signer of `ShortLived` once for each guess of a slot, so it pays MLWE and the
budget `cap + 1` times. This file states the bound in the order of the design's proof, where the guess comes after the
key has left. The game is that of `Freshet.Statement.Core`, with consent at the answer, and is not changed.

The order of the proof:
1. A binding draws its salt, so the point `μ ‖ w₁` of its challenge is new, and the proof sets `H` there to a value of its
   own. This step pays `fresh`, which also covers a second input for the digest of a slot.
2. The set values and their challenges are drawn at the start. The challenges exceed the budget with chance
   `overBudget`, or two of them are read at one input with chance at most `cap² / 2^384`. Both are paid once.
3. All responses are hints on the share for challenges known at the start, so the key hides under ML-DSA-65's own MLWE,
   as in `ShortLived.Statement.Bound`. One reduction, `toKey`, serves the key and guesses nothing.
4. The key is now uniform. The point of the forgery was set for no slot, or for one slot that never answered. The
   reduction `toSis` guesses which. For the guessed slot it shows a uniform image, which costs the factor `1 + e` for all
   matrices but a share `δ`, and leaves the point to `H`, which costs the slot's part of `fresh` again. Then the forgery
   solves ML-DSA-65's own SelfTargetMSIS.

So the bound has one term of MLWE and `cap + 1` terms of SelfTargetMSIS for a key. At the rows (`Witness.Rows` and
`Witness.RowsRaw`) both factors are at most 1.004, `overBudget ≤ 2^-160`, `δ = 2^-200` and `e < 2^-238`. The design's proof has
`2^-168` for the budget, `2^-219` for `δ` and `2^-109` for `e`. The two terms `fresh` add up to about `cap · q · 2^-383`, the
design's term for new points, which pays all of it in step 1, where this bound has half of it under the factors of step 4.
The design pays collisions of `H` once for all keys, before these steps; here `cap² / 2^384` and the second inputs for a
digest are paid for each key. The design's one reduction with a uniform guess, at the factor `cap + 1`, is the sum over the
guesses here.

Each reduction runs the adversary once. It makes `cap` calls of `H` at the start, at most one for each call of the
adversary, at most three for each binding and at most six at the end (`Calls`). The premise `S.Fit` is that of `ShortLived`. Its clause
on the mass of `w₁` holds for every signer at the mass bound 1, and the mass bound does not enter the bound below, since the
salt makes the points new.

What the bound leaves out is what `Core` leaves out: corruption is static and the other parties are the adversary's
offsets, `H` is a classical random oracle, running time is not counted, `toKey` draws continuous Gaussians and `toSis`
discrete ones exactly, and SelfTargetMSIS is the form with two calls of `H`. -/
noncomputable section
namespace Freshet.Core.Late
open Common Common.Ladder ShortLived Classical Finset Function

/-! ## The simulated signer -/
/-- A shown slot as the simulated signer keeps it: its response, the digest `μ` and the named `w₁` of its binding once made,
and whether it has answered. -/
structure Held where (z : Vec 5 ℤ) (bound : Option (Bytes × Vec 6 (ZMod 16))) (answered : Bool)
/-- The points set so far with their values, the key with its image part, and the slots. -/
structure Sim where (table : Bytes → Option Out) (t : Option (Vec 6 Fq × Vec 6 Fq)) (slots : ℕ → Option Held)
def Sim.empty : Sim := ⟨fun _ => none, none, fun _ => none⟩
variable (S : Signer)
/-- The simulated signer on the values `p` that a reduction fixed ahead. Its share and nonces stand for the rotated ones, so
it reads no rotation. `show` gives the public form of `Ā h - c' t`, for the slot's hint `h` and the key's image part `t`, which is
`Ā X^g y` in the real run. `bind` draws the salt, computes `μ` and sets the point `μ ‖ w₁` to the slot's value. `answer` gives the
hint's first part. The guessed slot shows the form of a uniform image, reads `H` at its point and sets nothing, and never
answers. -/
def simStep (a : Rho × Mat) (p : Fixed) (guess : Option ℕ) : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)
  | .hash x, st => (·, st) <$> look st.table x
  | .key _ o, st => pure (match st.t with
    | none => (some (p.key o).1, { st with t := some (p.key o) })
    | some _ => (none, st))
  | .show k _, st => match st.t, st.slots k with
    | some t, none => if k < S.cap then do
        let u ← if guess = some k then sample (unif (Vec 6 Fq)) else pure (image a.2 (p.h k) - scale (p.cs' k) t.2)
        pure (some (S.form u), { st with slots := update st.slots k (some ⟨if guess = some k then 0 else (p.h k).1, none, false⟩) })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .bind k msg w1, st => match st.t, st.slots k with
    | some t, some ⟨z, none, b⟩ => do
        let salt ← sample (unif Salt)
        let mu ← digest (look st.table) (PK.of a t.1) (formatted salt msg)
        let x := mu ++ w1Encode w1
        let table ← if guess = some k then (fun _ => st.table) <$> look st.table x
          else pure (update st.table x (some (p.outs k)))
        pure (some salt, ⟨table, st.t, update st.slots k (some ⟨z, some (mu, w1), b⟩)⟩)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.slots k with
    | some ⟨z, some b, _⟩ => if (∀ i ≤ k, (st.slots i).isSome) ∧ guess ≠ some k then
        (some z, { st with slots := update st.slots k (some ⟨z, some b, true⟩) }) else (none, st)
    | _ => (none, st))
/-- The test of the MLWE reduction: the stock verifier accepts the signature, the challenges fit the budget, no slot that
answered has the digest of the forged message, and no two slots have the same digest and `w₁`. -/
def test (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (out : Bytes × Salt × Sig) (st : Sim) : Prg Prop := match st.t with
  | none => pure False
  | some t => do
    let ok ← accepts (look st.table) 55 (PK.of a t.1) (formatted out.2.1 out.1) out.2.2
    let mu ← digest (look st.table) (PK.of a t.1) (formatted out.2.1 out.1)
    pure (ok ∧ Fits S.B (List.ofFn fun k : Fin S.cap => cs k) ∧ (∀ k z b, st.slots k = some ⟨z, some b, true⟩ → b.1 ≠ mu) ∧
      ∀ k j z z' b c d, st.slots k = some ⟨z, some b, c⟩ → st.slots j = some ⟨z', some b, d⟩ → k = j)

/-! ## The reductions -/
variable {S}
/-- **The MLWE reduction**, one for the key. The key's image part is the MLWE sample plus the image of the share's rest, and the
hints come from the noisy copy, as in `ShortLived.toKey`. No slot is guessed. -/
def toKey (W : Widths) (𝒜 : Adversary S) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (ν, hs) ← sample (copied W S.B fun k : Fin S.cap => cs' k)
  let t := b + image a.2 ν
  let p : Fixed := ⟨fun o => (t + o, t), outs, cs, cs', fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩
  let r ← (𝒜 a).serve (simStep S a p none) .empty
  test S a cs r.1 r.2
/-- **The SelfTargetMSIS reductions**, one for each guess of a slot and one with no guess. The key is the target, and the hints
are real on a share that the key does not hold. The output is the forgery's `μ`, `w₁` and `z`. -/
def toSis (W : Widths) (guess : Option ℕ) (𝒜 : Adversary S) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target := do
  let (outs, cs) ← ahead S
  let s ← sample (gauss₂ W.s1 W.s2)
  let ys ← sample (each S.cap fun _ => gauss₂ W.y1 W.y2)
  let h k := if hk : k < S.cap then (scale (cs k) s.1 + (ys ⟨k, hk⟩).1, scale (cs k) s.2 + (ys ⟨k, hk⟩).2) else 0
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t, t - o), outs, cs, cs, h⟩ guess) .empty
  let x ← recompute (look r.2.table) (PK.of a t) (formatted r.1.2.1 r.1.1) r.1.2.2
  pure (x.1, x.2.1, r.1.2.2.z)

/-! ## The bound -/
/-- The image of an exact Gaussian nonce is at most `1 + e` times as likely as a uniform vector at each point, for all matrices
but a share `δ`. -/
def RawNear (W : Widths) (e δ : ℝ) : Prop :=
  mean (unif Mat) (fun A => if RatioLe (.ofReal (1 + e)) ((gauss₂ W.y1 W.y2).map (Common.image A)) (unif (Vec 6 Fq)) then 0 else 1) ≤
    .ofReal δ
variable (S)
/-- For each of the `cap` slots and at most `q + 5 cap + 8` calls of `H` in all: the salted input of the slot's digest was read
before the binding (`2^-384` a call), its point was read before it, or another input gives the slot's digest, before or after
it (`2^-512` a call each). -/
def fresh (q : ℕ) : ℝ := S.cap * (q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512)
/-- **Consent at the answer, with one term of MLWE.** A forger with at most `q` calls of `H` that no answer allowed wins at most
as often as `toKey` breaks MLWE and the `cap + 1` reductions `toSis` solve SelfTargetMSIS, up to the factors of `ShortLived`
and `1 + e`, the term `fresh` twice, and the other statistical terms once. -/
def Bound : Prop := ∀ (S : Signer) (W : Widths) (eS mass e δ : ℝ), S.Fit W eS mass → 0 ≤ e → RawNear W e δ → 0 ≤ δ →
  ∀ (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  chance S consentAnswer 𝒜 ≤ fresh S q + overBudget S + S.cap ^ 2 / 2 ^ 384 +
    keyFactor S W eS * World.rom.mlwe65 (toKey W 𝒜) +
    endFactor S W eS * (World.rom.stmsis65 (toSis W none 𝒜) + δ +
      (1 + e) * (∑ n ∈ range S.cap, World.rom.stmsis65 (toSis W (some n) 𝒜) + fresh S q))
/-- **What the reductions call.** Around a forger with at most `q` calls of `H`, each makes at most `q + 4 cap + 6`. -/
def Calls : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  ∀ (a : Rho × Mat) (t : Vec 6 Fq), (toKey W 𝒜 a t).Calls (fun _ => true) (q + 4 * S.cap + 6) ∧
    ∀ guess, (toSis W guess 𝒜 a t).Calls (fun _ => true) (q + 4 * S.cap + 6)
end Freshet.Core.Late
