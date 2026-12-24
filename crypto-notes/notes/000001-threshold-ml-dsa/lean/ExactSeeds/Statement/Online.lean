import ExactSeeds.Statement.Views
/-! # The online game: attempts that show their parts step by step, and answer lies

This file takes the engine as ideal and gives the adversary more than the parties show. An attempt holds a nonce, whose kept
part is new or carried from an earlier attempt. The adversary drives it in this order, and may stop at any step.

1. `top` takes a message and shows the high bits `w₁`. The message is then signed.
2. `low` tests the low part. With no lie it shows nothing if all marks are 0, and else the whole leak of the part. With a
   lie, which names any polynomial in place of the challenge, it shows the leak under that polynomial.
3. `nonce` does the same for the two parts of the nonce, and spends the kept part. After a mark or a lie at step 2 it always
   shows the leak.
4. `window` opens the low part under a gate, if step 2 showed nothing. The adversary names its summands of the gate at this
   moment. If step 3 showed nothing too and the count is in doubt, the hidden summand shows on the places in doubt.
5. `release` shows the signature, if steps 2 and 3 showed nothing and at most 55 places hint.

Before step 1 the adversary may `spoil` an attempt and see its nonce. Before step 3 it may carry the kept part into a new
attempt, which closes the old one.

This game has no parties. The number `f` sets the range of the summands that the adversary names for a gate, and nothing else.
A message counts as signed once the adversary asks for step 1 on it. `Statement.Simulator` states a reduction of the parties'
protocol to this game.

The claim holds for every function in place of the hash and of ExpandA. A forger gives a forger of the stock signer, which is
asked at most once for each attempt. The reduction runs the forger once and programs nothing. The loss is a factor `θ` for each
attempt, since a part may overflow its slots, and statistical terms for the matrix. The stock game shows all of `t`, with `t₀`.
`Further.StandardKey` removes `t₀` from it.

What is left out: an engine that computes the steps and shows no more; parties, thresholds, approval and corruption; key
generation by the parties, and more than one key (the seed is one uniform draw); running time and quantum calls. The terms for
the matrix are numbers for a uniform matrix. At the standard's ExpandA they rest on SHAKE128 behaving as a uniform matrix for
these functions. The stock signer here draws its key and nonces (`Common.Stock`). `Further.AsWritten` takes the step to derived
ones, under five further assumptions on the hash. No claim here is stated for a random `H`. `N` counts attempts and not
signatures, and it counts the attempts that the adversary wastes. -/
noncomputable section
namespace ExactSeeds.Online
open Classical Finset Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators

/-- The slots, the number `f` of summands that the adversary names in a gate, and whether kept parts are carried. In the
protocol `f` is the number of corrupt parties borne. -/
structure Setting where (σ : Slots) (f : ℕ) (carry : Bool)
/-- The largest value of a gate, a sum of `f + 1` numbers of ten bits. -/
def Setting.B (S : Setting) : ℕ := (S.f + 1) * 1023
/-- `θ = (1 + δ/4)/(1 - δ)`. -/
def Setting.theta (S : Setting) : ℝ := (1 + S.σ.delta / 4) / (1 - S.σ.delta)

/-- What the adversary asks. Attempts are counted from 0 in order of creation. -/
inductive Ask
  | attempt (carried : Option ℕ)
  | spoil (a : ℕ)
  | top (a : ℕ) (msg : Bytes)
  | low (a : ℕ) (lie : Option Chal)
  | nonce (a : ℕ) (lie : Option Chal)
  | window (a : ℕ) (named : Vec 6 ℤ)
  | release (a : ℕ)
/-- The hidden summand of the gate on the places in doubt. -/
abbrev Band := Vec 6 (Option (Fin 1024))
/-- The answers. The outer `none` is a refusal, which changes nothing. -/
abbrev Ask.Reply : Ask → Type
  | .attempt _ => Option Unit
  | .spoil _ => Option (Vec 5 ℤ)
  | .top .. => Option Tops
  | .low .. => Option (Option (Leak 6))
  | .nonce .. => Option (Option (Leak 5))
  | .window .. => Option (Vec 6 ℤ × Option Band)
  | .release _ => Option (Option Sig)
def Ask.isAttempt : Ask → Bool
  | .attempt _ => true
  | _ => false
/-- How far an attempt has gone. The flags say that step 2, or step 3, showed nothing. -/
inductive Stage
  | ready | topped | low (clear : Bool) | nonce (clearW clearY : Bool) | opened (clearY : Bool) | closed
/-- The kept part of an attempt at this stage may be carried. -/
def Stage.Free : Stage → Prop
  | .ready | .topped | .low _ => True
  | _ => False
/-- How attempts are answered, from hidden data of type `δ`. `make` gets the index of the new attempt and the data of the
attempt whose kept part it carries. -/
structure Core (Q : Type) (R : Q → Type) (δ : Type) where
  make : ℕ → Option δ → Prog Q R δ
  spoil : δ → Prog Q R (Vec 5 ℤ)
  top : δ → Bytes → Prog Q R (Tops × δ)
  low : δ → Option Chal → Prog Q R (Option (Leak 6))
  nonce : δ → Bool → Option Chal → Prog Q R (Option (Leak 5))
  window : δ → Bool → Vec 6 ℤ → Prog Q R (Vec 6 ℤ × Option Band)
  release : δ → Option Sig
/-- Messages, each alone once it is signed, and with a signature once that is given. -/
abbrev Log := List (Bytes × Option Sig)
structure Rec (δ : Type) where (hidden : δ) (stage : Stage) (msg : Bytes)
structure State (δ : Type) where (attempts : List (Rec δ)) (log : Log)
def State.put {δ : Type} (st : State δ) (a : ℕ) (r : Rec δ) (more : Log := []) : State δ :=
  ⟨st.attempts.set a r, more ++ st.log⟩

/-- The order of steps, as one host: calls to the oracles pass on by `up`, and attempts are answered by `core`. -/
def host {Q₀ Q δ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (S : Setting) (up : (y : Q₀) → Prog Q R (R₀ y))
    (core : Core Q R δ) : (x : Q₀ ⊕ Ask) → State δ → Prog Q R (Two R₀ Ask.Reply x × State δ)
  | .inl y, st => (·, st) <$> up y
  | .inr (.attempt none), st => do
    pure (some (), { st with attempts := st.attempts ++ [⟨← core.make st.attempts.length none, .ready, []⟩] })
  | .inr (.attempt (some a)), st =>
    match st.attempts[a]? with
    | some r => if S.carry ∧ r.stage.Free then do
        let h ← core.make st.attempts.length (some r.hidden)
        pure (some (), { st with attempts := st.attempts.set a { r with stage := .closed } ++ [⟨h, .ready, []⟩] })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.spoil a), st =>
    match st.attempts[a]? with
    | some ⟨h, .ready, m⟩ => do pure (some (← core.spoil h), st.put a ⟨h, .closed, m⟩)
    | _ => pure (none, st)
  | .inr (.top a msg), st =>
    match st.attempts[a]? with
    | some ⟨h, .ready, _⟩ => do
      let (w1, h) ← core.top h msg
      pure (some w1, st.put a ⟨h, .topped, msg⟩ [(msg, none)])
    | _ => pure (none, st)
  | .inr (.low a lie), st =>
    match st.attempts[a]? with
    | some ⟨h, .topped, m⟩ => do
      let o ← core.low h lie
      pure (some o, st.put a ⟨h, .low o.isNone, m⟩)
    | _ => pure (none, st)
  | .inr (.nonce a lie), st =>
    match st.attempts[a]? with
    | some ⟨h, .low clear, m⟩ => do
      let o ← core.nonce h clear lie
      pure (some o, st.put a ⟨h, .nonce clear o.isNone, m⟩)
    | _ => pure (none, st)
  | .inr (.window a named), st =>
    match st.attempts[a]? with
    | some ⟨h, .nonce true clear, m⟩ => if ∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023 then do
        pure (some (← core.window h clear named), st.put a ⟨h, .opened clear, m⟩)
      else pure (none, st)
    | _ => pure (none, st)
  | .inr (.release a), st =>
    match st.attempts[a]? with
    | some ⟨h, .opened true, m⟩ =>
      pure (some (core.release h), st.put a ⟨h, .closed, m⟩ ((core.release h).elim [] fun σ => [(m, some σ)]))
    | _ => pure (none, st)

section Cores
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (S : Setting)
/-- The low part `u` under a gate: a uniform hidden summand, and the adversary's. -/
def opening (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) (clear : Bool) (named : Vec 6 ℤ) :
    Prog Q R (Vec 6 ℤ × Option Band) := do
  let m ← sample (unif Gate)
  let V : Vec 6 ℤ := fun k => u k + (m k).val + named k
  let e' := scale c (low t)
  pure (V, if clear ∧ Banded S.B w1 e' V then some fun k => if k ∈ doubt S.B w1 e' V then some (m k) else none else none)
/-- The data of a true attempt: its nonce, and `c~` and `c` once it has taken a message. -/
structure Truth where (y : Vec 5 ℤ) (ct : Bytes) (c : Chal)
/-- The true answers, under the key `s`. -/
def real (a : Rho × Mat) (s : Pair) : Core Q R Truth where
  make _ old := do
    let k ← old.elim (sample (nonce 3)) fun h => pure (keptOf h.y)
    pure ⟨join k (← sample (nonce 2)), [], 0⟩
  spoil h := pure h.y
  top h msg := do
    let w1 := tops (a.2.app (modq h.y))
    let (ct, c) ← challengeOf hash (← digest hash (.of a (image a.2 s)) msg) w1
    pure (w1, ⟨h.y, ct, c⟩)
  low h lie :=
    let l := leakW (a.2.app (modq h.y)) (scale (lie.getD h.c) s.2)
    pure (if lie = none ∧ S.σ.low.Clear l then none else some l)
  nonce h clear lie :=
    let l := leakY h.y (scale (lie.getD h.c) s.1)
    pure (if clear ∧ lie = none ∧ S.σ.ClearY l then none else some l)
  window h clear named :=
    let w := a.2.app (modq h.y)
    opening S (image a.2 s) (tops w) h.c (fun k => kappa (w k) + scale h.c s.2 k) clear named
  release h :=
    let w := a.2.app (modq h.y)
    if #{k | Hints (tops w k) (scale h.c (low (image a.2 s)) k) (kappa (w k) + scale h.c s.2 k)} ≤ 55 then
      some (assemble a.2 (image a.2 s) (tops w) h.ct h.c (modq h.y + scale h.c (modq s.1))) else none

/-- What a simulated attempt shows if nobody lies: the high bits, the challenge, the answers of steps 2 and 3, the low part
and the signature. -/
structure Plan where
  (w1 : Tops) (c : Chal) (low : Option (Leak 6)) (nonce : Option (Leak 5)) (u : Vec 6 ℤ) (sig : Option Sig)
/-- The plan that stands in before a message comes, or if all rounds of `refused` fail. -/
def Plan.blank : Plan := ⟨0, 0, some default, some default, 0, none⟩
/-- One round of the draw of a view that is not accepted. It takes the middle run with no shift, and a bit. If all places
pass and a part overflows, the bit picks the view with its marks or the view that ignores the overflow. Else it keeps the
view at one value of the bit. -/
def refusedRound (t : Vec 6 Fq) (mu : Bytes) : Prog Q R (Option Plan) := do
  let (y, w) ← sample middleDraw
  let (_, c) ← challengeOf hash mu (tops w)
  let lw := leakW w 0; let ly := leakY y 0
  let u : Vec 6 ℤ := fun k => kappa (w k)
  let plain : Plan := ⟨tops w, c, if S.σ.low.Clear lw then none else some lw, if S.σ.ClearY ly then none else some ly, u, none⟩
  let bit ← sample (unif Bool)
  let view : Option Plan :=
    if !bit then some plain
    else if (∀ k, ¬ Refused (lw k)) ∧ (∀ i, ¬ Refused (ly i)) ∧ S.σ.Over lw ly then some ⟨tops w, c, none, none, u, none⟩
    else none
  pure (view.filter fun p =>
    ¬ (p.low = none ∧ p.nonce = none ∧ #{k | Hints (p.w1 k) (scale c (low t) k) (u k)} ≤ 55))
/-- The first such view among 420 rounds. A round ends with chance at least 0.4, so all fail with chance under `2^-300`. -/
def refused (t : Vec 6 Fq) (mu : Bytes) : Prog Q R Plan := (·.getD .blank) <$> firstSome (refusedRound hash S t mu) 420
/-- The view of a stock signature, read off `A z - c t`. -/
def accepted (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Prog Q R Plan := do
  let c := sampleInBall (← hash σ.ct)
  let r := A.app σ.z - scale c t
  pure ⟨tops r, c, none, none, fun k => kappa (r k), some σ⟩
/-- The answers with no key. At the message an attempt asks `signer` at most once, by the draw of `LowerBounds.Exact` for a signer of
`L + 1` passes. After a mark or a lie it draws afresh: leaks from uniform values in the cells of `w₁` (a draw that splits by
coefficient), and a low part that is uniform among the passing values. The 300 rounds of the draw all fail with chance at most
`2^-300`. The answers test `Over` of the sorting, which may be any predicate. It is fixed before the key, and its cost is visible
for `tree` alone. -/
def simulated (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (signer : Bytes → Prog Q R (Option Sig)) : Core Q R Plan where
  make _ _ := pure .blank
  spoil _ := sample (nonce 5)
  top _ msg := do
    let mu ← digest hash (.of a t) msg
    let zero ← firstSome (LowerBounds.Exact.round hash L t mu) 300
    let answer ← if zero = some true then signer msg else pure none
    let p ← answer.elim (refused hash S t mu) (accepted hash a.2 t)
    pure (p.w1, p)
  low p lie := if lie = none then pure p.low else
    (fun w => some (leakW w 0)) <$> sample (given (unif (Vec 6 Fq)) fun w => tops w = p.w1)
  nonce p clear lie := if clear ∧ lie = none then pure p.nonce else (fun y => some (leakY y 0)) <$> sample (nonce 5)
  window p clear named := do
    let u ← if clear then pure p.u else sample (boxInt 6 197 523382)
    opening S t p.w1 p.c u clear named
  release p := p.sig
end Cores

section Game
variable (W : World) (S : Setting)
/-- The seed, the matrix and all of `t`. -/
abbrev Key := (Rho × Mat) × Vec 6 Fq
/-- A forger calls the oracles or asks for steps of attempts. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R Ask.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- The forger wins with a signature that the stock verifier accepts, on a message that no attempt took (ordinary game),
or with a pair that no release gave (strong game). -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (host S (fun y => call y) (real W.hash S a s)) ⟨[], []⟩
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧
    if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst)
/-- The forger of the stock signer. It knows no key, runs the forger once and answers each attempt by `simulated`. -/
def toStock (L : ℕ) (B : Forger W) : (W.mldsa true Stock.key (L + 1) 55).Forger (Bytes × Sig) := fun pk =>
  Prod.fst <$> (B pk).serve (host S (fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y))
    (simulated (fun x => LowerBounds.Exact.up W (W.hash x)) S L pk.1 pk.2
      fun m => call (R := Two W.R fun _ => Option Sig) (Sum.inr m))) ⟨[], []⟩
end Game

/-! ## The claims -/

/-- The terms of one attempt that depend on the matrix: `ε/2 + 3 ε_w + 2 ε_k`, with no `ε_k` if nothing is carried. -/
def Setting.term (S : Setting) (A : Mat) : ℝ := fine A / 2 + 3 * wide S.B A + if S.carry then 2 * kept A else 0
/-- **Unforgeability.** A forger that starts `N` attempts gives a forger of the stock signer with `L + 1` passes, for every
function in place of the hash and of ExpandA, and for every sorting with `δ < 1`. The stock game shows `t₀`. For a fixed ExpandA
a small middle term is a premise, which nobody can compute for a given seed. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (N L : ℕ)
    (B : Forger (.plain H expandA)), Starts _ B N → S.σ.delta < 1 →
  let W : World := .plain H expandA
  W.Pr (game W S false B) ≤ S.theta ^ N *
    (W.euf65 true (L + 1) (toStock W S L B) + (𝔼 rho, min 1 (N * S.term (expandA rho))) + N / 2 ^ 299)
/-- **Strong unforgeability.** The same for the strong games. A signature counts as given at its release. The further terms
pay for a guess of an answer of the stock signer that was never released. The nonce and the hidden summand of the gate hold
40,960 bits, and a view with at most 200 open masks shows under 37,360 bits, which leaves 3,600. -/
def StrongUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (N L : ℕ)
    (B : Forger (.plain H expandA)), Starts _ B N → S.σ.delta < 1 →
  let W : World := .plain H expandA
  W.Pr (game W S true B) ≤ S.theta ^ N * (W.suf65 true (L + 1) (toStock W S L B) +
    (𝔼 rho, min 1 (N * (S.term (expandA rho) + ((L + 1) / 2 ^ 3600 + fine (expandA rho) / 2 + wide S.B (expandA rho))))) +
    N / 2 ^ 299)
/-- The reduction asks for at most one signature for each attempt. This is the worst case. At the count of `Sizes` it allows
`5.14 · 2^64` calls of the signer, which is more than `2^64`. For a long loop the draw asks in about one attempt of five at most, and no
claim states this mean. -/
def Asks : Prop := ∀ (W : World) (S : Setting) (L N : ℕ) (B : Forger W), Starts W B N →
  ∀ pk, (toStock W S L B pk).Calls Sum.isRight N
/-- **The distribution.** With no lie, the release of an attempt on a nonce of its own lies within
`(0.195356 δ + ε_w)/p` of a stock signature, where `p` is the chance that a stock pass signs. All places pass on uniform values
with chance under 0.195356. The claim gives no number until `p` has a lower bound, which is a premise on the key and the hash
(`Further.Close`). It speaks of `honest`, and `Further.Tie` shows that the game releases the same. The summands `named` do not
change the result. -/
def Distribution : Prop := ∀ (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) →
  let stock := law (Stock.attempt (fixedHash H) 55 A s mu)
  let ours := law (do
    let y ← sample (nonce 5); let m ← sample (unif Gate)
    honest (fixedHash H) S.σ S.B A s mu y fun k => (m k).val + named k)
  (stock.toOuterMeasure {x | x ≠ none}).toReal * statDist (given ours (· ≠ none)) (given stock (· ≠ none)) ≤
    0.195356 * S.σ.delta + wide S.B A
/-- **Sizes.** At the design's slots, with gates for `f ≤ 12` and `5.14 · 2^64` attempts, the factor is under 1.07, and the middle
term of the ordinary game has mean under `2^-130` over a uniform ExpandA, or `2^-152` if nothing is carried. Honest runs of one
attempt at a time spend about 5.14 attempts for each signature (computed, not claimed), so the count stands for `2^64` signatures
on that schedule alone. `Statement.Further` sizes the strong game, eight attempts at once and the range of the factor. -/
def Sizes : Prop := ∀ (f N : ℕ) (carry : Bool), f ≤ 12 → (N : ℝ) ≤ 5.14 * 2 ^ 64 →
  let S : Setting := ⟨design, f, carry⟩
  S.σ.delta < 1 ∧ S.theta ^ N ≤ 1.07 ∧
    (𝔼 e : Rho → Mat, 𝔼 rho, min 1 (N * S.term (e rho))) ≤ if carry then 1 / 2 ^ 130 else 1 / 2 ^ 152
end ExactSeeds.Online
