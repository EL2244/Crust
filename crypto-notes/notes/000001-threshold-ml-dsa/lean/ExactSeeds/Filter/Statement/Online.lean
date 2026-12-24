import ExactSeeds.Filter.Statement.Tails
import ExactSeeds.Statement.Further
/-! # The online game with both holes

This file takes the engine as ideal, as `ExactSeeds/Statement/Online` does. An attempt holds a
nonce on `Y'`, whose kept part is new or carried from an earlier attempt. The adversary drives it in this order, and may stop at any step.

1. `attempt` makes it and shows its drop bit. A dropped attempt takes no message.
2. `top` takes a message and a map from `w₁` to the adversary's summands of the gate, and shows `w₁`. The message is then signed.
3. `next` opens the rest of the *plain view*, one piece at a time: whether the low part is refused, whether the nonce is refused or overflows, the
   low part under the gate with its band, and the signature. The second piece spends the kept part.

Before step 2 the adversary may `spoil` an attempt, dropped or not, and see its nonce. Until the second piece it may carry the kept part into a
new attempt, which closes the old one. The key has the standard's distribution given that it passes the test.

**No step answers a lie.** The game takes as given that a false reply shows refusals and uniform values only, and the claim needs this: at a false shift of -196
half of the hole passes. So the game covers the order of steps, stops, spoils and carried parts. The
summands of the gate are fixed with the message, as in proofs/exact-fewer-rounds.md, where a request names its gate. This gives the adversary less than the game of
`ExactSeeds/Statement/Online`, where it names them when the low part opens. Each attempt has a hidden summand of its own.

The claim holds for every ExpandA and every *typical* function in place of the hash. For SHAKE256 this is a premise that nobody can test, and
`RandomTypical` and `OverHashes` say what holds for a random function. The reduction runs the forger once, programs nothing and asks the stock
signer at most once for each message that an attempt takes. The stock game shows all of `t`.

What is left out: the engine, locks and blinds, and so the steps from a protocol to this game with their terms (`ε_run`, `ε_keys`, `Q_m 2^-256`, the
factor `n_key` and the cut at `Q 2^-259`); parties, thresholds, approval and corruption; parts that lack a place; the joint distribution of the
places of a batch and the count of lines that fill a part after the drops; the rate at which attempts release; the step to the standard's public
key; the loop on carried parts; the strong game in the mean over a random function, and the random oracle world; running time and
quantum calls. The claim for the hole in the nonce alone is in `Statement/Alone`. The reduction computes `ϰ` to 320 bits, and tests the predicate `Over` of
the sorting, whose cost is visible for `tree` alone. The stock signer draws its key and nonces. The terms for the matrix are numbers for a uniform
matrix, and a premise for a fixed ExpandA. -/
noncomputable section
namespace ExactSeeds.Filter
open Classical Finset Common Common.Regularity
open Online (Setting Band Log Key opening)
open LowerBounds.Exact (law fixedHash simulate allFail)
open scoped BigOperators ENNReal

/-! ## Plain views -/

/-- What follows `w₁`: refused on the low part, refused on the nonce, or the low part under the gate, its band and the signature if the count
lets it go. -/
inductive Outcome | refusedW | refusedY | opened (V : Vec 6 ℤ) (band : Option Band) (sig : Option Sig)
abbrev View := Tops × Outcome
/-- A map from `w₁` to the sum of the adversary's `f` summands of the gate. -/
abbrev Named (f : ℕ) := Tops → Vec 6 (Fin (1023 * f + 1))
/-- At most 55 places hint. -/
def Few (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) : Prop := #{k | Hints (w1 k) (scale c (low t) k) (u k)} ≤ 55
/-- A coin that shows `true` with chance `p`. -/
def coin (p : ℝ) : PMF Bool := .ofFintype (fun b => if b then min (.ofReal p) 1 else 1 - min (.ofReal p) 1) (by simp)
/-- The same, cut at `2^-320`. -/
def cutCoin (p : ℝ) : PMF Bool := (fun j => decide (j.val < ⌊p * 2 ^ 320⌋₊)) <$> unif (Fin (2 ^ 320))

section Views
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (S : Setting) (ρ : Row)
/-- The view in which the low part `u` opens under a gate with a uniform hidden summand. -/
def opens (t : Vec 6 Fq) (named : Named S.f) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) (sig : Option Sig) : Prog Q R View :=
  (fun o => (w1, .opened o.1 o.2 sig)) <$> opening S t w1 c u true fun k => (named w1 k).val
/-- The plain view of a kept attempt on the nonce `y`, under the key `s`. -/
def plain (A : Mat) (s : Pair) (mu : Bytes) (named : Named S.f) (y : Vec 5 ℤ) : Prog Q R View := do
  let w := A.app (modq y)
  let (ct, c) ← challengeOf hash mu (tops w)
  let u : Vec 6 ℤ := fun k => kappa (w k) + scale c s.2 k
  if ¬ AllPass (leakW w (scale c s.2)) then pure (tops w, .refusedW)
  else if ¬ S.σ.ClearY (leakY y (scale c s.1)) then pure (tops w, .refusedY)
  else opens S (image A s) named (tops w) c u (if Few (image A s) (tops w) c u then
    some (assemble A (image A s) (tops w) ct c (modq y + scale c (modq s.1))) else none)

/-- **Step 1 of the simulated attempt.** One round of the draw of `LowerBounds.Exact.round`, thinned by coins from `flip`. It tells whether `i` is 0, or gives
`none`. A round with `i ≥ 2` stands with chance `ϰ`. One with `i = 1` stands with chance `ϰ` if its failed view missed at the count, and with chance
`(ϰ (2 - a₀) - 1)/(1 - a₀)` if it failed a norm test. -/
def thinned (flip : ℝ → PMF Bool) (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) : Prog Q R (Option Bool) := do
  let k := stays S.σ ρ
  let stands (p : ℝ) : Prog Q R (Option Bool) := (fun b => if b then some false else none) <$> sample (flip p)
  let once (v : LowerBounds.Exact.View) := stands (if (∀ i, v.2.2.1 i = true) ∧ ∀ j, v.2.2.2 j ≠ none then k else (k * (2 - a0) - 1) / (1 - a0))
  if ← sample (unif Bool) then
    let v ← simulate hash t mu
    if LowerBounds.Exact.Passes v.2.2 then pure (some true)
    else if ← allFail hash t mu 1 then (if ← allFail hash t mu (L - 1) then pure none else stands k)
    else once v
  else
    let i ← sample (unif (Fin (L + 1)))
    if i.val = 0 then pure (some true)
    else if i.val = 1 then do
      let v ← simulate hash t mu
      if LowerBounds.Exact.Passes v.2.2 then pure none else once v
    else if ← allFail hash t mu i then stands k else pure none
/-- **Step 2.** One round of the draw of a view that is not accepted, from the middle run with no shift and a bit. -/
def refusing (t : Vec 6 Fq) (mu : Bytes) (named : Named S.f) : Prog Q R (Option View) := do
  let (y, w) ← sample middleDraw
  let (_, c) ← challengeOf hash mu (tops w)
  let u : Vec 6 ℤ := fun k => kappa (w k)
  let many : Prog Q R (Option View) := if Few t (tops w) c u then pure none else some <$> opens S t named (tops w) c u none
  if ← sample (unif Bool) then
    if AllPass (leakW w 0) ∧ AllPass (leakY y 0) ∧ S.σ.Over (leakW w 0) (leakY y 0) then many else pure none
  else if ¬ Stays S.σ ρ (y, w) then pure none
  else if ¬ AllPass (leakW w 0) then pure (some (tops w, .refusedW))
  else if ¬ S.σ.ClearY (leakY y 0) then pure (some (tops w, .refusedY))
  else many
/-- The view of a stock signature, read off `A z - c t`. -/
def accepted (A : Mat) (t : Vec 6 Fq) (named : Named S.f) (σ : Sig) : Prog Q R View := do
  let c := sampleInBall (← hash σ.ct)
  let r := A.app σ.z - scale c t
  opens S t named (tops r) c (fun k => kappa (r k)) (some σ)
/-- The simulated attempt, for a signer of `L + 1` passes, with 520 and 800 rounds and cut coins. It knows no key. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (named : Named S.f) (signer : Prog Q R (Option Sig)) : Prog Q R View := do
  let zero ← firstSome (thinned hash S ρ cutCoin L t mu) 520
  let answer ← if zero = some true then signer else pure none
  answer.elim ((·.getD (0, .refusedW)) <$> firstSome (refusing hash S ρ t mu named) 800) (accepted hash S A t named)
end Views

section One
variable (H : Bytes → Out) (S : Setting) (ρ : Row) (L : ℕ) (A : Mat) (s : Pair) (mu : Bytes) (named : Named S.f)
/-- `R`: the plain view of a kept attempt on a nonce of its own. -/
def realView : PMF View :=
  (given (short ρ.r 5) fun y => Kept S.σ.low ρ.r (A.app (modq y))).bind fun y => law (plain (fixedHash H) S A s mu named y)
/-- The stock signer with `L + 1` passes. -/
def stockSigner : Prog Empty (fun _ => Unit) (Option Sig) := firstSome (Stock.attempt (fixedHash H) 55 A s mu) (L + 1)
/-- `S`: the simulated attempt with no caps and exact coins. -/
def idealView : PMF View := do
  let zero ← given (law (thinned (fixedHash H) S ρ coin L (image A s) mu)) (· ≠ none)
  let answer ← if zero = some true then law (stockSigner H L A s mu) else pure none
  answer.elim ((·.getD (0, .refusedW)) <$> given (law (refusing (fixedHash H) S ρ (image A s) mu named)) (· ≠ none))
    fun σ => law (accepted (fixedHash H) S A (image A s) named σ)
end One
/-- `θ = 1 + δ/2`. -/
def theta (S : Setting) : ℝ := 1 + S.σ.delta / 2
/-- The premises on slots and row. All rows of `table` with both holes meet them at the design's slots. -/
structure Fit (S : Setting) (ρ : Row) : Prop where (both : ρ.both = true) (radius : ρ.r ≤ 196) (delta : S.σ.delta < 1) (stays : 0.671 ≤ stays S.σ ρ)
/-- `ε'_k`: the distance of `kept`, for nonces on `Y'`. -/
def keptShort (r : ℕ) (A : Mat) : ℝ :=
  statDist ((fun y => (keptOf y, lowView (A.app (modq y)))) <$> short r 5) (do pure (← short r 3, lowView (← unif (Vec 6 Fq))))

/-! ## The game -/

/-- What the adversary asks. Attempts are counted from 0 in order of creation. -/
inductive Ask (f : ℕ) | attempt (carried : Option ℕ) | spoil (a : ℕ) | top (a : ℕ) (msg : Bytes) (named : Named f) | next (a : ℕ)
/-- A piece of a view. -/
inductive Piece | bit (refused : Bool) | low (V : Vec 6 ℤ) (band : Option Band) | release (sig : Option Sig)
/-- The answers. The outer `none` is a refusal, which changes nothing. -/
abbrev Ask.Reply {f : ℕ} : Ask f → Type
  | .attempt _ => Option Bool | .spoil _ => Option (Vec 5 ℤ) | .top .. => Option Tops | .next _ => Option Piece
/-- Piece number `n` of an outcome. -/
def Outcome.piece : Outcome → ℕ → Option Piece
  | .refusedW, 0 => some (.bit true)
  | _, 0 => some (.bit false)
  | .refusedY, 1 => some (.bit true)
  | .opened .., 1 => some (.bit false)
  | .opened V band _, 2 => some (.low V band)
  | .opened _ _ sig, 3 => some (.release sig)
  | _, _ => none
/-- How far an attempt has gone. `shown` holds the message, the outcome and the number of pieces that have opened. -/
inductive Stage | ready | dropped | shown (msg : Bytes) (o : Outcome) (n : ℕ) | closed
/-- The kept part may be carried. -/
def Stage.Free : Stage → Prop
  | .ready | .dropped => True | .shown _ _ n => n ≤ 1 | .closed => False
structure State where (attempts : List (Vec 5 ℤ × Stage)) (log : Log)

/-- The order of steps, as one host. `hand` gives the kept part that a nonce hands on, and `see` the view of a nonce on a message. -/
def host {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (S : Setting) (ρ : Row) (A : Mat) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hand : Vec 5 ℤ → PMF (Vec 3 ℤ)) (see : Vec 5 ℤ → Bytes → Named S.f → Prog Q R View) :
    (x : Q₀ ⊕ Ask S.f) → State → Prog Q R (Two R₀ Ask.Reply x × State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.attempt old), st =>
    let make (k : PMF (Vec 3 ℤ)) (l : List (Vec 5 ℤ × Stage)) : Prog Q R (Option Bool × State) := do
      let y := join (← sample k) (← sample (short ρ.r 2))
      let drop : Bool := ¬ Kept S.σ.low ρ.r (A.app (modq y))
      pure (some drop, ⟨l ++ [(y, if drop then .dropped else .ready)], st.log⟩)
    match old with
    | none => make (short ρ.r 3) st.attempts
    | some a => match st.attempts[a]? with
      | some (y, g) => if S.carry ∧ g.Free then make (hand y) (st.attempts.set a (y, .closed)) else pure (none, st)
      | none => pure (none, st)
  | .inr (.spoil a), st =>
    match st.attempts[a]? with
    | some (y, .ready) | some (y, .dropped) => pure (some y, ⟨st.attempts.set a (y, .closed), st.log⟩)
    | _ => pure (none, st)
  | .inr (.top a msg named), st =>
    match st.attempts[a]? with
    | some (y, .ready) => (fun v => (some v.1, ⟨st.attempts.set a (y, .shown msg v.2 0), (msg, none) :: st.log⟩)) <$> see y msg named
    | _ => pure (none, st)
  | .inr (.next a), st =>
    match st.attempts[a]? with
    | some (y, .shown msg o n) => pure (match o.piece n with
      | none => (none, st)
      | some p => (some p, ⟨st.attempts.set a (y, .shown msg o (n + 1)),
          (match p with | .release (some σ) => [(msg, some σ)] | _ => []) ++ st.log⟩))
    | _ => pure (none, st)

section Game
variable (W : World) (S : Setting) (ρ : Row)
/-- A forger calls the oracles or asks for steps of attempts. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask S.f) (Two W.R Ask.Reply) (Bytes × Sig)
/-- The forger starts at most `Q` attempts and asks at most `Qs` times that an attempt take a message (be *settled*), wasted asks included. -/
def Within (B : Forger W S) (Q Qs : ℕ) : Prop := ∀ pk,
  (B pk).Calls (fun | .inr (.attempt _) => true | _ => false) Q ∧ (B pk).Calls (fun | .inr (.top ..) => true | _ => false) Qs
/-- The forger wins with a signature that the stock verifier accepts, on a message that no attempt took (ordinary game), or with a pair that no
release gave (strong game). -/
def game (strong : Bool) (B : Forger W S) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample (given Stock.key ρ.Passes)
  let k : PK := .of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (host S ρ a.2 (fun y => call y) (fun y => pure (keptOf y))
    fun y msg named => do plain W.hash S a.2 s (← digest W.hash k msg) named y) ⟨[], []⟩
  pure ((← accepts W.hash 55 k m σ) ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)
/-- The forger of the stock signer. It knows no key and runs the forger once. Each attempt has a nonce of its own, which gives the drop bit and
shows at a spoil, and its view is simulated. -/
def toStock (L : ℕ) (B : Forger W S) : (W.mldsa true Stock.key (L + 1) 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  Prod.fst <$> (B pk).serve (host S ρ pk.1.2 (fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) (fun _ => short ρ.r 3)
    fun _ msg named => do
      simulated hash S ρ L pk.1.2 pk.2 (← digest hash (.of pk.1 pk.2) msg) named (call (R := Two W.R fun _ => Option Sig) (Sum.inr msg))) ⟨[], []⟩
end Game

/-! ## The claims -/

/-- **One message.** There is a measure under `R` that lacks a mass of at most `2 ε + 3 ε_w` and has a moment of order 256 of at most `θ^256 exp(256 Λ)`
against `S`. The caps and the cut of coins cost at most `2^-299`. -/
def OneMessage : Prop := ∀ (H : Bytes → Out) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (L : ℕ) (A : Mat) (s : Pair) (mu : Dig) (named : Named S.f),
  Fit S ρ → Typical S.σ ρ Λ δ' H → ρ.Passes s → 1 ≤ L →
  let R := realView H S ρ A s (List.ofFn mu) named
  let I := idealView H S ρ L A s (List.ofFn mu) named
  (∃ R' : View → ℝ≥0∞, (∀ v, R' v ≤ R v) ∧ 1 ≤ ∑' v, R' v + .ofReal (2 * fine A + 3 * wide S.B A) ∧
    ∑' v, R' v ^ (256 : ℝ) / I v ^ (255 : ℝ) ≤ .ofReal (theta S ^ 256 * Real.exp (256 * Λ))) ∧
  statDist I (law (simulated (fixedHash H) S ρ L A (image A s) (List.ofFn mu) named (stockSigner H L A s (List.ofFn mu)))) ≤ 1 / 2 ^ 299
/-- The terms of one attempt that depend on the matrix. -/
def term (S : Setting) (ρ : Row) (A : Mat) : ℝ := 2 * fine A + 3 * wide S.B A + if S.carry then 2 * keptShort ρ.r A else 0
/-- The further terms of one attempt in the strong game. -/
def guess (S : Setting) (L : ℕ) (A : Mat) : ℝ := (L + 1) / 2 ^ 3600 + fine A + 2 * wide S.B A
/-- **Unforgeability over the ideal engine,** for one key, ordinary and strong. The left side is multiplied by `π_key`. The first term is added, whatever
the stock advantage is. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (Q Qs L : ℕ)
    (B : Forger (.plain H expandA) S), Fit S ρ → Typical S.σ ρ Λ δ' H → Within _ S B Q Qs → Qs ≤ Q → 1 ≤ L →
  let W : World := .plain H expandA
  let first : ℝ := 𝔼 rho, min 1 (Q * term S ρ (expandA rho))
  let factor : ℝ := theta S ^ Qs * Real.exp (Qs * Λ)
  ρ.share * W.Pr (game W S ρ false B) ≤
    first + factor * (W.euf65 true (L + 1) (toStock W S ρ L B) + Q / 2 ^ 299) ^ (1 - 1 / 256 : ℝ) ∧
  ρ.share * W.Pr (game W S ρ true B) ≤ first + factor *
    (W.suf65 true (L + 1) (toStock W S ρ L B) + Q / 2 ^ 299 + 𝔼 rho, min 1 (Q * guess S L (expandA rho))) ^ (1 - 1 / 256 : ℝ)
/-- **The same over a random function,** in the ordinary game. The function is uniform on a finite set `D` of inputs as in `RandomTypical`, and the
forger may read all of it. The premise on the hash gives way to `Room`, which the rows meet. -/
def OverHashes : Prop := ∀ (D : Finset Bytes) (H₀ : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (Q Qs L : ℕ)
    (B : (H : Bytes → Out) → Forger (.plain H expandA) S), Fit S ρ → Room S.σ ρ Λ δ' → (∀ H, Within _ S (B H) Q Qs) → Qs ≤ Q → 1 ≤ L →
  (∀ c : Seed, List.ofFn c ∈ D) → (∀ (mu : Dig) (w1 : Tops), List.ofFn mu ++ w1Encode w1 ∈ D) →
  let H (T : D → Out) (y : Bytes) : Out := if h : y ∈ D then T ⟨y, h⟩ else H₀ y
  ρ.share * 𝔼 T, (World.plain (H T) expandA).Pr (game _ S ρ false (B (H T))) ≤
    (2 ^ 2 ^ 260)⁻¹ + (𝔼 rho, min 1 (Q * term S ρ (expandA rho))) + theta S ^ Qs * Real.exp (Qs * Λ) *
      ((𝔼 T, (World.plain (H T) expandA).euf65 true (L + 1) (toStock _ S ρ L (B (H T)))) + Q / 2 ^ 299) ^ (1 - 1 / 256 : ℝ)
/-- The reduction asks its signer at most `Qs` times in all. At the counts of `Sizes` this allows more than `2^64` calls,
and no mean is claimed. -/
def Asks : Prop := ∀ (W : World) (S : Setting) (ρ : Row) (L Q Qs : ℕ) (B : Forger W S), Within W S B Q Qs →
  ∀ pk, (toStock W S ρ L B pk).Calls Sum.isRight Qs
/-- The reduction makes at most `(1040 L + 2643) Qs` oracle calls beside the forger's own, where one hash value costs at most one call. For a fixed
hash, as in the claims of unforgeability, no call is counted. -/
def Hashes : Prop := ∀ (W : World) (S : Setting) (ρ : Row) (L Q Qs n : ℕ) (B : Forger W S), (∀ x, (W.hash x).Calls (fun _ => true) 1) →
  1 ≤ L → Within W S B Q Qs → (∀ pk, (B pk).Calls Sum.isLeft n) → ∀ pk, (toStock W S ρ L B pk).Calls Sum.isLeft ((1040 * L + 2643) * Qs + n)
/-- **The kept part.** For radii up to 48, `ε'_k` has mean under `2^-191` over a uniform matrix. -/
def MeanKept : Prop := ∀ r ≤ 48, 𝔼 A, keptShort r A ≤ 1 / 2 ^ 191
/-- The signature in a view. -/
def View.sig : View → Option Sig | (_, .opened _ _ sig) => sig | _ => none
/-- One attempt on a new nonce and the message `msg`, with all steps in order. It gives the release. -/
def once (f : ℕ) (msg : Bytes) (named : Named f) : Prog (Empty ⊕ Ask f) (Two (fun _ => Unit) Ask.Reply) (Option Sig) := do
  let ask (x : Ask f) := call (R := Two (fun _ : Empty => Unit) Ask.Reply) (Sum.inr x)
  let _ ← ask (.attempt none); let _ ← ask (.top 0 msg named)
  let _ ← ask (.next 0); let _ ← ask (.next 0); let _ ← ask (.next 0)
  match ← ask (.next 0) with
  | some (.release sig) => pure sig
  | _ => pure none
/-- **The tie.** On a kept low part, the signature in the plain view is that of the stock pass on the same nonce, unless a part of the nonce
overflows. In the game, one attempt in order draws a nonce on `Y'` and releases this signature if the attempt is kept. -/
def Tie : Prop := ∀ (H : Bytes → Out) (S : Setting) (ρ : Row) (a : Rho × Mat) (s : Pair) (named : Named S.f), size s.1 ≤ 4 → size s.2 ≤ 4 →
  (∀ mu y, (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) → Kept S.σ.low ρ.r (a.2.app (modq y)) →
    law (View.sig <$> plain (fixedHash H) S a.2 s mu named y) =
      if S.σ.Over (leakW (a.2.app (modq y)) 0) (leakY y 0) then pure none else law (pass (fixedHash H) a.2 s mu y)) ∧
  ∀ msg, let see (y : Vec 5 ℤ) (msg : Bytes) (named : Named S.f) := do
      plain (fixedHash H) S a.2 s (← digest (fixedHash H) (.of a (image a.2 s)) msg) named y
    law (Prod.fst <$> (once S.f msg named).serve (host S ρ a.2 (fun y => call y) (fun y => pure (keptOf y)) see) ⟨[], []⟩) =
      (short ρ.r 5).bind fun y => if Kept S.σ.low ρ.r (a.2.app (modq y)) then law (View.sig <$> see y msg named) else pure none
/-- **The distribution** of a release on a nonce of its own. `p` is the chance that a stock pass signs. The loop on carried parts is not claimed. -/
def Distribution : Prop := ∀ (H : Bytes → Out) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (A : Mat) (s : Pair) (mu : Dig) (named : Named S.f),
  Fit S ρ → Typical S.σ ρ Λ δ' H → ρ.Passes s →
  Further.chance H A s (List.ofFn mu) * statDist (given ((realView H S ρ A s (List.ofFn mu) named).map View.sig) (· ≠ none))
      (given (law (Stock.attempt (fixedHash H) 55 A s (List.ofFn mu))) (· ≠ none)) ≤ a0 * (S.σ.delta + δ') + wide S.B A
/-- **Sizes,** at the design's slots, `f ≤ 12` and the figures of `table`. With `ε_w ≤ 2^-80` the bound of `Distribution` is under `2^-70 · 0.132` at radius 32 and under
`2^-67 · 0.144` at radius 40. At radius 40, for `2^65.9` settled attempts of `2^66.3` and for `2^67.2` of `2^67.5`, `θ^Qs` is under 1.02 and 1.05, `exp(Qs Λ)` costs
under 0.3 and 0.7 bit, and over a uniform ExpandA the first term has mean under `2^-123` and `2^-122`, and the term of the strong game under `2^-151`. No claim
ties these counts of attempts to a number of signatures. At radii 44 and 48 the same figures cost over 6 and 48 bits at `2^65.9` settled
attempts, and over 256 bits on the row with the larger cap. The figures are upper bounds, and Lean does not have the exact maxima. -/
def Sizes : Prop := ∀ (f : ℕ) (carry : Bool) (ρ : Row), f ≤ 12 →
  let S : Setting := ⟨design, f, carry⟩
  a0 * (design.delta + 2 ^ (-77.4 : ℝ)) + 1 / 2 ^ 80 ≤ 0.132 / 2 ^ 70 ∧ a0 * (design.delta + 2 ^ (-67.6 : ℝ)) + 1 / 2 ^ 80 ≤ 0.144 / 2 ^ 67 ∧
  (∀ Q Qs L : ℕ, ρ.r = 40 → L + 1 ≤ 2 ^ 64 →
    ((Qs : ℝ) ≤ 2 ^ (65.9 : ℝ) → (Q : ℝ) ≤ 2 ^ (66.3 : ℝ) → theta S ^ Qs ≤ 1.02 ∧ Real.exp (Qs * 2 ^ (-68.3 : ℝ)) ≤ 2 ^ (0.3 : ℝ) ∧
      Further.middle Q (term S ρ) ≤ 1 / 2 ^ 123) ∧
    ((Qs : ℝ) ≤ 2 ^ (67.2 : ℝ) → (Q : ℝ) ≤ 2 ^ (67.5 : ℝ) → theta S ^ Qs ≤ 1.05 ∧ Real.exp (Qs * 2 ^ (-68.3 : ℝ)) ≤ 2 ^ (0.7 : ℝ) ∧
      Further.middle Q (term S ρ) ≤ 1 / 2 ^ 122 ∧ Further.middle Q (guess S L) ≤ 1 / 2 ^ 151)) ∧
  ∀ P ∈ [((63.8 : ℝ), (6 : ℕ)), (60.8, 48), (58.4, 256)], 2 ^ P.2 ≤ Real.exp (2 ^ (65.9 : ℝ) * 2 ^ (-P.1))
end ExactSeeds.Filter
