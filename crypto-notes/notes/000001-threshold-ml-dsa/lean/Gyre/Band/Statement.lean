import Gyre.Online.Statement
/-! # Gyre with wide masks: open the masks on the band of doubt, and assume nothing beyond stock unforgeability

As in `Gyre.Online`, an attempt holds a wide nonce `ξ`, uniform modulo `q`, and opens the high bits `w₁` first. Here the nonce of
the signature is `y = ⌊ξ/8⌋ - 523776` itself, and two wide masks of 15 and 13 bits are added to the two responses. A public test
decides each coefficient that lies far from every bound, whatever its mask is. The other coefficients form the *band*, with
about 85 of 2,816 members in simulations. If the band has at most 120 members, their masks open, and the tests of FIPS 204 are
decided in public. The rest of `m` opens only if all pass. Every value that opens after the message is a linear form in
shared values, so the parties multiply nothing then.

The masks that stay shut hold more entropy than a vector of `R_q^6`, so what an attempt shows is statistically near to uniform
values. A forger therefore gives a forger of the stock signer with no further lattice term, for every function in place of
the hash and of ExpandA. The loss is statistical and depends on the matrix. `Small` bounds the mean of its matrix term over a uniform matrix by
`2^-199` for each attempt. For a fixed ExpandA, such as the one from SHAKE128, a small mean over seeds is a premise.

The reduction runs the forger once, programs nothing, and asks for at most one signature for each attempt. For each attempt it
runs about `L` simulated passes in the mean and at most `208 L²`, one fit, and at most 128 uniform views. The claims hold for each
bound `L ≥ 6` on the stock signer's loop, and FIPS 204 asks for `L ≥ 814`.

The stock game shows all of `t`, and `Gyre.Band.Corollary` removes `t₀` from it. The preparation is ideal here, and the forger sees all
openings of an attempt at once. `Gyre.Band.Circuit` covers the circuit on shared values, and `Gyre.Band.Engine` the parties. The names
`Shown`, `attempt`, `game`, `failing`, `fit`, `simulated` and those of the claims are the names of `Gyre.Online`, defined again for these types. -/
noncomputable section
namespace Gyre.Band
open Classical Finset Common Common.Regularity
open Gyre.Online (offset View Key Ask Log kappa asks)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## One attempt -/

/-- The masks `m` on `[0, 2^15)` and `m'` on `[0, 2^13)`. -/
abbrev Masks := Vec 5 (Fin 32768) × Vec 6 (Fin 8192)
/-- Adds `8 m` to `ξ + 8 c s₁` and `16 m'` to `x - 16 c s₂`. -/
def cover (v : View) (m : Masks) : View :=
  (v.1, fun i => v.2.1 i + 8 * ((m.1 i).val : Fq), fun k => v.2.2 k + 16 * ((m.2 k).val : Fq))
/-- The test on an unmasked coefficient of the response: it keeps `8β` away from both ends, so it has not wrapped. -/
def Inside (x : ℤ) : Prop := 8 * 196 ≤ x ∧ x < q - 8 * 196
/-- The test on an unmasked coefficient `x` of the low part, where `r` is `LowBits(w - c s₂)` and `e` is `c t₀`. It gives `none` if `x` may
have wrapped or `r` fails the standard's test, and else tells whether the coefficient takes a hint. -/
def verdict (d : Fq) (w : ZMod 16) (e x : ℤ) : Option Bool :=
  let r := (x + w.val) / 16 - 261880
  if offset d + 16 * 196 ≤ x ∧ x < offset d + q - 16 * 196 ∧ |r| < 261888 - 196 then
    some (decide (261888 < r + e ∨ r + e < if w = 0 then -261888 else -261887))
  else none
/-- The coefficients of the response that fail the test under the least or the greatest mask. -/
def bandZ (v : View) : Finset (Fin (5 * 256)) := {i | ¬ (Inside ((v.2.1 i).val - 8 * 32767) ∧ Inside (v.2.1 i).val)}
/-- The coefficients of the low part that fail, or differ in their hint, under the least or the greatest mask. -/
def bandR (d : Vec 6 Fq) (e : Vec 6 ℤ) (v : View) : Finset (Fin (6 * 256)) :=
  {k | ¬ ∃ b, verdict (d k) (v.1 k) (e k) ((v.2.2 k).val - 16 * 8191) = some b ∧
    verdict (d k) (v.1 k) (e k) (v.2.2 k).val = some b}
/-- The masks on the band. -/
abbrev Opened := Vec 5 (Option (Fin 32768)) × Vec 6 (Option (Fin 8192))
/-- The masks open on the band if it has at most 120 members. Else the attempt stops. -/
def opened (d : Vec 6 Fq) (e : Vec 6 ℤ) (v : View) (m : Masks) : Option Opened :=
  if #(bandZ v) + #(bandR d e v) ≤ 120 then
    some (fun i => if i ∈ bandZ v then some (m.1 i) else none, fun k => if k ∈ bandR d e v then some (m.2 k) else none)
  else none
/-- The public verdict. It removes the opened masks, and reads the other coefficients as they are. -/
def Accepts (d : Vec 6 Fq) (e : Vec 6 ℤ) (v : View) (o : Opened) : Prop :=
  let low k := verdict (d k) (v.1 k) (e k) (v.2.2 k - 16 * (((o.2 k).getD 0).val : Fq)).val
  (∀ i, Inside (v.2.1 i - 8 * (((o.1 i).getD 0).val : Fq)).val) ∧ (∀ k, low k ≠ none) ∧ #{k | low k = some true} ≤ 55
/-- All that an attempt shows: the view, the masks on the band, and `m` if it is accepted. -/
abbrev Shown := View × Option Opened × Option (Vec 5 (Fin 32768))
def shown (t : Vec 6 Fq) (c : Fin 256 → ℤ) (d : Vec 6 Fq) (v : View) (m : Masks) : Shown :=
  let e := scale c (low t)
  (v, opened d e v m, if ∃ o ∈ opened d e v m, Accepts d e v o then some m.1 else none)
/-- The signature of an accepted attempt, with `z = ⌊(ψ - 8 m)/8⌋ - 523776`. -/
def signature (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (x : Shown) : Option Sig :=
  x.2.2.map fun m => Online.signature A t ct c (x.1.1, fun i => x.1.2.1 i - 8 * ((m i).val : Fq), x.1.2.2) 0

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- One attempt on `μ`. `Online.view` at `b = 0` gives `w₁`, `ξ + 8 c s₁` and `x - 16 c s₂` for `x = 16 (A y + 261880) + u`. -/
def attempt (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let m ← sample (unif Masks)
  let (v, ct, c) ← Online.view hash A s 0 d mu
  let x := shown (image A s) c d (cover v m) m
  pure (x, signature A (image A s) ct c x)
/-- What a uniform view with uniform masks shows. It reads no key. -/
def flat (t d : Vec 6 Fq) (mu : Bytes) : Prog Q R Shown := do
  let m ← sample (unif Masks); let v ← sample (unif View)
  let (_, c) ← challengeOf hash mu v.1
  pure (shown t c d v m)
end Attempt

/-- The irregularity of `A` for this circuit: the largest distance, over all hash functions, keys with coefficients of size at most 4, values of
`D` and messages,
between what an attempt shows before its last opening and what uniform values show. -/
def irregular (A : Mat) : ℝ :=
  ⨆ p : (Bytes → Out) × {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} × Vec 6 Fq × Bytes,
    let (H, s, d, mu) := p
    statDist (law ((fun r => (r.1.1, r.1.2.1)) <$> attempt (fixedHash H) A s d mu))
      (law ((fun x => (x.1, x.2.1)) <$> flat (fixedHash H) (image A s) d mu))

/-! ## The game -/

section Game
variable (W : World)
/-- A forger calls the oracles, or starts a fresh attempt, with `D` and a message of its choice, and sees all that it shows. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R fun _ => Shown) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls Sum.isRight N
/-- The forger wins with a signature that the stock verifier accepts. In the ordinary game its message went to no attempt.
In the strong game no attempt gave that message and signature. The signature of an accepted attempt counts as given, also
where a protocol would stop before its last opening. -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk := PK.of a (image a.2 s)
  let ((m, σ), log) ← (B (a, image a.2 s)).serve (σ := Log) (fun
    | .inl y, log => (·, log) <$> call y
    | .inr (d, m), log => do
      let r ← attempt W.hash a.2 s d (← digest W.hash pk m)
      pure (r.1, (m, r.2) :: log)) []
  pure ((← accepts W.hash 55 pk m σ) ∧ if strong then (m, some σ) ∉ log else m ∉ log.map Prod.fst)
end Game

/-! ## The reduction -/

section Reduction
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The first uniform view that is not accepted, among 128. The zero view, which stops, stands in if all are accepted. -/
def failing (t d : Vec 6 Fq) (mu : Bytes) : Prog Q R Shown :=
  (·.getD (0, none, none)) <$> firstSome ((fun x => if x.2.2 = none then some x else none) <$> flat hash t d mu) 128
/-- Draws masks beside a stock signature, rebuilds the openings, and keeps them if they are accepted. -/
def fit (A : Mat) (t d : Vec 6 Fq) (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let m ← sample (unif Masks); let l ← sample (boxInt 5 0 7); let u ← sample (unif (Vec 6 (ZMod 16)))
  let r := A.app σ.z - scale c t
  let phi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + 523776) + l i
  let v : View := (highBits r, modq phi,
    fun k => 16 * (lowBits r k + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  let x := shown t c d (cover v m) m
  pure (if (∀ i, 0 ≤ phi i ∧ phi i < q) ∧ x.2.2 ≠ none then some x else none)
/-- An attempt with no key. It asks `signer` at most once, by the coin of `Gyre.Online`, shows the answer if it fits, and else shows
a view that is not accepted. -/
def simulated (L : ℕ) (A : Mat) (t d : Vec 6 Fq) (signer : Prog Q R (Option Sig)) (mu : Bytes) : Prog Q R Shown := do
  let σ ← if ← asks hash L t mu then signer else pure none
  (← σ.elim (pure none) (fit hash A t d)).elim (failing hash t d mu) pure
variable (W : World)
/-- The forger of the stock signer. It knows no key, and answers each attempt by `simulated`. -/
def toStock (L : ℕ) (B : Forger W) : (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  (B pk).via fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (d, m) => do
      simulated hash L pk.1.2 pk.2 d (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest hash (.of pk.1 pk.2) m)
end Reduction

/-! ## The claims -/

/-- A forger that starts `N` attempts gives a forger of the stock signer with `L ≥ 6` passes, in the ordinary and in the strong
game, for every function in place of the hash and of ExpandA. No hard problem but forgery appears. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * (irregular (expandA rho) + 7 / 4 * fine (expandA rho)))) + N / 2 ^ 299
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) + loss ∧
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) + loss + N * L / 2 ^ 25600
/-- The reduction asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (W : World) (L N : ℕ) (B : Forger W), Starts W B N → ∀ pk, (toStock W L B pk).Calls Sum.isRight N
/-- Every accepted attempt gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (d : Vec 6 Fq) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← attempt (fixedHash H) a.2 s d (← digest (fixedHash H) pk m)
    r.2.elim (pure True) (accepts (fixedHash H) 55 pk m)) = 1
/-- One distribution. An accepted attempt shows what a stock pass that signs and fits shows, and is `κ` times as likely. So
every signature is one that a stock signer gives, but only those that fit occur: `z` lies in `[-523580, 523580]`, where the
stock range reaches 524,091. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (x : Shown) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 →
  Env.closed.Pr ((· = (x, some σ)) <$> attempt (fixedHash H) A s d mu) = kappa * Env.closed.Pr (do
    let answer ← Stock.attempt (fixedHash H) 55 A s mu
    pure (answer = some σ ∧ (← fit (fixedHash H) A (image A s) d σ) = some x))
/-- The matrix term of one attempt's loss is small: over a uniform matrix its mean is at most `2^-199`. -/
def Small : Prop := 𝔼 A, min 1 (irregular A + 7 / 4 * fine A) ≤ 1 / 2 ^ 199
/-- The cap on the band is seldom passed: a uniform view stops with chance at most `1/160`, for every value of `D` and `c t₀`, and an
attempt with at most `irregular A` more. -/
def Stops : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  Env.closed.Pr ((·.2.1 = none) <$> flat (fixedHash H) (image A s) d mu) ≤ 1 / 160 ∧
  Env.closed.Pr ((·.1.2.1 = none) <$> attempt (fixedHash H) A s d mu) ≤ 1 / 160 + irregular A
end Gyre.Band
