import ExactSeeds.Filter.Statement.Online
/-! # The online game with the hole in the nonce alone

The game runs over an ideal engine, with the terms of `Statement/Online`. No attempt is dropped, and the key
test reads `s₁` alone. Two steps differ.

* The first piece after `w₁` is the *marks* of the low part: nothing if all are 0, else the leak of `ExactSeeds/Statement/Values`, from which they follow.
* In place of this piece the adversary may `lie`: it names a false challenge and sees the leak of the low part at its shift. Then nothing more opens
  of the attempt, and its kept part may still be carried. The further error `err` adds no power, since the leak at `e + err` follows from the leak at
  `e`. That false replies give no other shift is Lemma 4 of proofs/yedoma.md, which the game takes as given.

The claim needs four limits that the order of steps gives. The game has no locks, so a protocol must enforce them. Without 3, a pass of the kept part under `c`
and a later release `z` on it under `c'` show that `z + (c - c') s₁` passes the norm test, which bounds the key. Limit 3 also gives the weight `a_w` in `Φ`. No
claim shows the need for 3 or 4.
1. One view of the low part for each attempt. Two leaks of one low part give the difference of the shifts at its live places, about three, so
   some hundreds of such attempts give `s₂` (an estimate that no claim states; no forger is written).
2. No lie meets the verdict on the nonce. A false shift lets half of the hole pass.
3. After a mark the verdict on the nonce does not open.
4. No lie meets the gate, the band or the release.

Other limits: one key, `t` shown, summands of the gate fixed with the message, classical calls, no parties or locks, no running time, and a typical
hash, which for SHAKE256 is a premise that nobody can test. `OverHashes` has the ordinary game only, for a fixed ExpandA. The stock signer draws
its key and nonces. The terms for the matrix are numbers for a uniform matrix, and a premise for a fixed ExpandA. Left out as in `Statement/Online`:
the steps from a protocol to this game with their terms, the rate of releases and the loop on carried parts. The reduction tests the predicate
`Over`, whose cost is visible for `tree` alone. -/
noncomputable section
namespace ExactSeeds.Filter.Alone
open Classical Finset Common Common.Regularity
open Online (Setting Band Log Key)
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A view, and the leak of the low part if a mark shows. -/
abbrev Sight := View × Option (Leak 6)
section Views
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (S : Setting) (ρ : Row)
/-- The plain view on the nonce `y`: the leak if a mark of the low part is 1, and else the view of `Statement/Online`. -/
def plain (A : Mat) (s : Pair) (mu : Bytes) (named : Named S.f) (y : Vec 5 ℤ) : Prog Q R Sight := do
  let w := A.app (modq y)
  let (_, c) ← challengeOf hash mu (tops w)
  if S.σ.low.Clear (leakW w (scale c s.2)) then (·, none) <$> Filter.plain hash S A s mu named y
  else pure ((tops w, .refusedW), some (leakW w (scale c s.2)))
/-- One round of the draw of a view that is not accepted. -/
def refusing (t : Vec 6 Fq) (mu : Bytes) (named : Named S.f) : Prog Q R (Option Sight) := do
  let (y, w) ← sample middleDraw
  let (_, c) ← challengeOf hash mu (tops w)
  let u : Vec 6 ℤ := fun k => kappa (w k)
  let many : Prog Q R (Option Sight) := if Few t (tops w) c u then pure none else (fun v => some (v, none)) <$> opens S t named (tops w) c u none
  if ← sample (unif Bool) then
    if AllPass (leakW w 0) ∧ AllPass (leakY y 0) ∧ S.σ.Over (leakW w 0) (leakY y 0) then many else pure none
  else if ¬ Stays S.σ ρ (y, w) then pure none
  else if ¬ S.σ.low.Clear (leakW w 0) then pure (some ((tops w, .refusedW), some (leakW w 0)))
  else if ¬ S.σ.ClearY (leakY y 0) then pure (some ((tops w, .refusedY), none))
  else many
/-- The simulated attempt, with the draw, caps and coins of `Statement/Online`. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (named : Named S.f) (signer : Prog Q R (Option Sig)) : Prog Q R Sight := do
  let zero ← firstSome (thinned hash S ρ cutCoin L t mu) 520
  let answer ← if zero = some true then signer else pure none
  answer.elim ((·.getD ((0, .refusedW), none)) <$> firstSome (refusing hash S ρ t mu named) 800) fun σ => (·, none) <$> accepted hash S A t named σ
end Views
/-- A leak from uniform values in the cells of `w₁`, with no shift. The draw splits by coefficient. -/
def afresh (w1 : Tops) : PMF (Leak 6) := (leakW · 0) <$> given (unif (Vec 6 Fq)) (tops · = w1)
/-- The premises on slots and row. At the design's slots both rows have `ϰ ≥ 0.898` (`TailRows`). The claims hold from 0.671 on, since the event that a draw stays reads the nonce alone. -/
structure Fit (S : Setting) (ρ : Row) : Prop where (alone : ρ.both = false) (radius : ρ.r ≤ 196) (delta : S.σ.delta < 1) (stays : 0.671 ≤ stays S.σ ρ)

/-- What the adversary asks. Attempts are counted from 0. -/
inductive Ask (f : ℕ)
  | attempt (carried : Option ℕ) | spoil (a : ℕ) | top (a : ℕ) (msg : Bytes) (named : Named f) | low (a : ℕ) | lie (a : ℕ) (c : Chal) (err : Vec 6 ℤ)
  | next (a : ℕ)
/-- The answers. The outer `none` is a refusal, which changes nothing. -/
abbrev Ask.Reply {f : ℕ} : Ask f → Type
  | .attempt _ => Option Unit | .spoil _ => Option (Vec 5 ℤ) | .top .. => Option Tops | .low _ => Option (Option (Leak 6)) | .lie .. => Option (Leak 6)
  | .next _ => Option Piece
/-- `topped` holds the message and the view. `shown` follows the marks, with the number of pieces that have opened. -/
inductive Stage | ready | topped (msg : Bytes) (v : Sight) | shown (msg : Bytes) (o : Outcome) (n : ℕ) | lied | closed
/-- The kept part may be carried. -/
def Stage.Free : Stage → Prop
  | .shown _ _ n => n ≤ 1 | .closed => False | _ => True
structure State where (attempts : List (Vec 5 ℤ × Stage)) (log : Log)

/-- The order of steps. `fib` gives the leak after a lie, from the nonce, `w₁` and the lie. -/
def host {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (S : Setting) (ρ : Row) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hand : Vec 5 ℤ → PMF (Vec 3 ℤ)) (see : Vec 5 ℤ → Bytes → Named S.f → Prog Q R Sight) (fib : Vec 5 ℤ → Tops → Chal → Vec 6 ℤ → PMF (Leak 6)) :
    (x : Q₀ ⊕ Ask S.f) → State → Prog Q R (Two R₀ Ask.Reply x × State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.attempt old), st =>
    let make (k : PMF (Vec 3 ℤ)) (l : List (Vec 5 ℤ × Stage)) : Prog Q R (Option Unit × State) := do
      pure (some (), ⟨l ++ [(join (← sample k) (← sample (short ρ.r 2)), .ready)], st.log⟩)
    match old with
    | none => make (short ρ.r 3) st.attempts
    | some a => match st.attempts[a]? with
      | some (y, g) => if S.carry ∧ g.Free then make (hand y) (st.attempts.set a (y, .closed)) else pure (none, st)
      | none => pure (none, st)
  | .inr (.spoil a), st =>
    match st.attempts[a]? with
    | some (y, .ready) => pure (some y, ⟨st.attempts.set a (y, .closed), st.log⟩)
    | _ => pure (none, st)
  | .inr (.top a msg named), st =>
    match st.attempts[a]? with
    | some (y, .ready) => (fun v => (some v.1.1, ⟨st.attempts.set a (y, .topped msg v), (msg, none) :: st.log⟩)) <$> see y msg named
    | _ => pure (none, st)
  | .inr (.low a), st =>
    match st.attempts[a]? with
    | some (y, .topped msg v) => pure (some v.2, ⟨st.attempts.set a (y, .shown msg v.1.2 1), st.log⟩)
    | _ => pure (none, st)
  | .inr (.lie a c err), st =>
    match st.attempts[a]? with
    | some (y, .topped _ v) => (fun l => (some l, ⟨st.attempts.set a (y, .lied), st.log⟩)) <$> sample (fib y v.1.1 c err)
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
/-- The forger starts at most `Q` attempts and asks at most `Qs` times that an attempt take a message. -/
def Within (B : Forger W S) (Q Qs : ℕ) : Prop := ∀ pk,
  (B pk).Calls (fun | .inr (.attempt _) => true | _ => false) Q ∧ (B pk).Calls (fun | .inr (.top ..) => true | _ => false) Qs
/-- The game, ordinary or strong. A lie shows the leak of the true low part at the shift `c s₂ + err`. -/
def game (strong : Bool) (B : Forger W S) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample (given Stock.key ρ.Passes)
  let k : PK := .of a (image a.2 s)
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (host S ρ (fun y => call y) (fun y => pure (keptOf y))
    (fun y msg named => do plain W.hash S a.2 s (← digest W.hash k msg) named y)
    fun y _ c err => pure (leakW (a.2.app (modq y)) (scale c s.2 + err))) ⟨[], []⟩
  pure ((← accepts W.hash 55 k m σ) ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)
/-- The forger of the stock signer. It knows no key, runs the forger once and answers a lie by a fresh leak. -/
def toStock (L : ℕ) (B : Forger W S) : (W.mldsa true Stock.key (L + 1) 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  Prod.fst <$> (B pk).serve (host S ρ (fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)) (fun _ => short ρ.r 3)
    (fun _ msg named => do
      simulated hash S ρ L pk.1.2 pk.2 (← digest hash (.of pk.1 pk.2) msg) named (call (R := Two W.R fun _ => Option Sig) (Sum.inr msg)))
    fun _ w1 _ _ => afresh w1) ⟨[], []⟩
end Game

/-- The terms of one attempt that depend on the matrix. -/
def term (S : Setting) (ρ : Row) (A : Mat) : ℝ := 3 * fine A + 9 * wide S.B A + if S.carry then 2 * keptShort ρ.r A else 0
/-- **Unforgeability over the ideal engine,** for one key, ordinary and strong. The left side is multiplied by the share of keys that pass. The first
term is added, whatever the stock advantage is. `Qs` counts attempts that end in a lie or a stop too. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (Q Qs L : ℕ)
    (B : Forger (.plain H expandA) S), Fit S ρ → Typical S.σ ρ Λ δ' H → Within _ S B Q Qs → Qs ≤ Q → 1 ≤ L →
  let W : World := .plain H expandA
  let first : ℝ := 𝔼 rho, min 1 (Q * term S ρ (expandA rho))
  let factor : ℝ := theta S ^ Qs * Real.exp (Qs * Λ)
  ρ.share * W.Pr (game W S ρ false B) ≤
    first + factor * (W.euf65 true (L + 1) (toStock W S ρ L B) + Q / 2 ^ 299) ^ (1 - 1 / 256 : ℝ) ∧
  ρ.share * W.Pr (game W S ρ true B) ≤ first + factor *
    (W.suf65 true (L + 1) (toStock W S ρ L B) + Q / 2 ^ 299 + 𝔼 rho, min 1 (Q * guess S L (expandA rho))) ^ (1 - 1 / 256 : ℝ)
/-- The ordinary game in the mean over a function that is uniform on `D` and fixed elsewhere, and that the forger may read whole. -/
def OverHashes : Prop := ∀ (D : Finset Bytes) (H₀ : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (ρ : Row) (Λ δ' : ℝ) (Q Qs L : ℕ)
    (B : (H : Bytes → Out) → Forger (.plain H expandA) S), Fit S ρ → Room S.σ ρ Λ δ' → (∀ H, Within _ S (B H) Q Qs) → Qs ≤ Q → 1 ≤ L →
  (∀ c : Seed, List.ofFn c ∈ D) → (∀ (mu : Dig) (w1 : Tops), List.ofFn mu ++ w1Encode w1 ∈ D) →
  let H (T : D → Out) : Bytes → Out := fun x => if h : x ∈ D then T ⟨x, h⟩ else H₀ x
  ρ.share * 𝔼 T, (World.plain (H T) expandA).Pr (game _ S ρ false (B (H T))) ≤
    (2 ^ 2 ^ 260)⁻¹ + (𝔼 rho, min 1 (Q * term S ρ (expandA rho))) + theta S ^ Qs * Real.exp (Qs * Λ) *
      ((𝔼 T, (World.plain (H T) expandA).euf65 true (L + 1) (toStock _ S ρ L (B (H T)))) + Q / 2 ^ 299) ^ (1 - 1 / 256 : ℝ)
/-- The reduction asks the signer at most `Qs` times, which at the counts of `Sizes` is over `2^64`. It makes at most `(1040 L + 2643) Qs` oracle
calls beside the forger's own, where one hash value costs at most one call. For a fixed hash, as in the claims of unforgeability, no call is counted. -/
def Calls : Prop := ∀ (W : World) (S : Setting) (ρ : Row) (L Q Qs : ℕ) (B : Forger W S), Within W S B Q Qs → ∀ pk,
  (toStock W S ρ L B pk).Calls Sum.isRight Qs ∧ ∀ n, (∀ x, (W.hash x).Calls (fun _ => true) 1) → 1 ≤ L → (B pk).Calls Sum.isLeft n →
    (toStock W S ρ L B pk).Calls Sum.isLeft ((1040 * L + 2643) * Qs + n)
/-- **The tie and the distribution of a release.** For a short key the signature in the plain view is that of the stock pass on the same nonce, unless a part overflows. Under `Fit`,
for a typical function and a key that passes, the chance `p` that a stock pass signs, times the distance of a release on a nonce of its own from a
stock signature, is at most `a₀ (δ + δ') + ε_w`. No lower bound on `p` is claimed. -/
def Release : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (named : Named S.f),
  (∀ mu y, size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) →
    law ((·.1.sig) <$> plain (fixedHash H) S A s mu named y) =
      if S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then pure none else law (pass (fixedHash H) A s mu y)) ∧
  ∀ (ρ : Row) (Λ δ' : ℝ) (mu : Dig), Fit S ρ → Typical S.σ ρ Λ δ' H → ρ.Passes s →
    Further.chance H A s (List.ofFn mu) *
      statDist (given ((short ρ.r 5).bind fun y => law ((·.1.sig) <$> plain (fixedHash H) S A s (List.ofFn mu) named y)) (· ≠ none))
        (given (law (Stock.attempt (fixedHash H) 55 A s (List.ofFn mu))) (· ≠ none)) ≤ a0 * (S.σ.delta + δ') + wide S.B A
/-- One attempt with all steps in order, and the signature that it releases. -/
def once (f : ℕ) (msg : Bytes) (named : Named f) : Prog (Empty ⊕ Ask f) (Two (fun _ => Unit) Ask.Reply) (Option Sig) := do
  let step (x : Ask f) := call (R := Two (fun _ : Empty => Unit) Ask.Reply) (Sum.inr x)
  let _ ← step (.attempt none); let _ ← step (.top 0 msg named); let _ ← step (.low 0)
  let _ ← step (.next 0); let _ ← step (.next 0)
  match ← step (.next 0) with
  | some (.release sig) => pure sig
  | _ => pure none
/-- **The game releases the signature of its view.** -/
def Plays : Prop := ∀ (S : Setting) (ρ : Row) (hand) (see : Vec 5 ℤ → Bytes → Named S.f → Prog Empty (fun _ => Unit) Sight) (fib) (msg : Bytes) (named : Named S.f),
  law (Prod.fst <$> (once S.f msg named).serve (host S ρ (fun y => call y) hand see fib) ⟨[], []⟩) =
    (short ρ.r 5).bind fun y => law ((·.1.sig) <$> see y msg named)
/-- **Sizes,** at the design's slots, where `δ ≤ 0.6063 · 2^-70`, and at the figures of `table`. With `ε_w ≤ 2^-80` the bound of `Release` is at most
`2^-69 · 0.146` at radius 40 and `2^-65 · 0.117` at 44. Up to `22 · 2^64` attempts, which covers `2^64` signatures in blocks of 21 (a block holds a pass with
chance `1 - 0.785^21 > 0.993` and its count fails with chance under 0.004, so a signature takes under 21.3 attempts; this count is not claimed), `θ^Qs` is at
most 1.12,
`exp(Qs Λ)` costs at most 0.21 and 5 bits, and over a uniform ExpandA the first term has mean at most `2^-121` and the strong term at most `2^-150`. At
`Λ = 2^-66.7`, the upper bound in `table` for radius 44, `exp(Qs Λ)` costs at least 128 bits at `Qs = 2^74`. -/
def Sizes : Prop := a0 * (design.delta + 2 ^ (-70.2 : ℝ)) + 1 / 2 ^ 80 ≤ 0.146 / 2 ^ 69 ∧ a0 * (design.delta + 2 ^ (-65.8 : ℝ)) + 1 / 2 ^ 80 ≤ 0.117 / 2 ^ 65 ∧
  (∀ (f : ℕ) (carry : Bool) (ρ : Row) (Q L : ℕ), f ≤ 12 → ρ.r ≤ 44 → Q ≤ 22 * 2 ^ 64 → L + 1 ≤ 2 ^ 64 →
    theta ⟨design, f, carry⟩ ^ Q ≤ 1.12 ∧ Real.exp (Q * 2 ^ (-71.3 : ℝ)) ≤ 2 ^ (0.21 : ℝ) ∧ Real.exp (Q * 2 ^ (-66.7 : ℝ)) ≤ 2 ^ 5 ∧
      Further.middle Q (term ⟨design, f, carry⟩ ρ) ≤ 1 / 2 ^ 121 ∧ Further.middle Q (guess ⟨design, f, carry⟩ L) ≤ 1 / 2 ^ 150) ∧
  2 ^ 128 ≤ Real.exp (2 ^ 74 * 2 ^ (-66.7 : ℝ))
end ExactSeeds.Filter.Alone
