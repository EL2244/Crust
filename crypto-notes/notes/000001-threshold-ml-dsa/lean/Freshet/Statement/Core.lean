import ShortLived.Statement.Bound
import ShortLived.Statement.Rounded
/-! # The one-signer core: nonces shown ahead, a salt drawn at binding

In the finalization from two votes, the high bits `w₁` of every nonce of a key stand in a public table before any
message is known. The challenge of a view is fixed only when its block is notarized: then a quorum lock opens a value
that nobody could predict, and its hash, the *salt*, goes in front of the block in the signed message. So the point
`μ ‖ w₁` of the challenge is new when it is fixed, though `w₁` was public long before. This file states the game of one
honest signer in that setting and reduces it to the one-signer game of `ShortLived.Statement.Game`, whose bound rests on
ML-DSA-65's own MLWE and SelfTargetMSIS. `Freshet.Statement.Views` states the protocol's game, and
`Freshet.Statement.Reduction` reduces it to this one.

The signer holds a short share `s` of a key and the nonces of `cap` slots, as in `ShortLived`, with three steps.
* `show k g` draws the nonce `y` of slot `k` and shows `X^g y` in its public form. No message is named.
* `bind k msg w₁` takes the high bits `w₁` that the adversary names for the slot, as the coordinator's table does after
  it has seen the commitments (no party tests them against the commitments), then draws a salt of 48 bytes, returns it,
  and fixes the challenge of slot `k` as FIPS 204's signer would for the message `salt ‖ msg` under the empty context:
  `μ = H(tr ‖ 0 ‖ 0 ‖ salt ‖ msg)`, then `c` from `H(μ ‖ w₁)`. Naming `w₁` at binding, with the message in view, gives the
  adversary more than the protocol's table, which is fixed before any message. The salt in front of the block is the
  form of the specification and the code. No argument changes if it stands in the context string.
* `answer k` gives the response `X^g y₁ + c X^r s₁` of a bound slot, once every slot up to `k` has been shown. No ledger
  is kept.

The adversary outputs a message, a salt and a signature that the stock verifier must accept for `salt ‖ msg` under the
key. It wins with *consent at binding* if no slot was bound to `msg`, and with *consent at the answer* if no slot that
answered was bound to `msg`. In the protocol the first counts notarize votes and the second finalize votes.

The price of consent at the answer. `BoundAnswer` rests on `ShortLived.bound` once for each of the `cap + 1` reductions,
so it carries `cap + 1` terms of MLWE, where the proof of Theorem 1 in proofs/freshet.md moves its guess of a slot after the key has
left and keeps one term of MLWE with the factor `cap + 1` on SelfTargetMSIS alone. At `cap = 1,024` the Lean bound is
about 10 bits weaker on MLWE than that theorem. `BoundAnswer` also pays `overBudget` and `small` once for each of the `cap + 1`
reductions: at the rows (`Witness.Rows`, `overBudget ≤ 2^-160`) that is `2^-150` a key, and `2^-130` over `2^20` keys, where that proof pays `2^-168` a key, once; likewise
`cap · δ` is `2^-190` at the rows (`δ = 2^-200`), where that proof has `2^-219`. `Core.Late.Bound` (Statement/Late) is a
second bound for the same game that pays MLWE, the budget and `δ` once, as proofs/freshet.md does, though at the rows'
figures for the budget (`2^-160` a key, against `2^-168` there) and for `δ` (`2^-200`, against `2^-219` there);
`Rows.RowsLate` evaluates it at the rows.

What the core inherits from `ShortLived`: one signer whose co-signers are the adversary's offsets, static corruption,
classical random oracles, and no count of running time; its reduction to MLWE (`toKey`) draws continuous Gaussians
exactly, and its SelfTargetMSIS is the form with two calls of `H`.

What the model leaves out. Corruption and the other parties are the adversary's, through the offsets, as in `ShortLived`.
`H` is a classical random oracle. Running time is not counted. -/
noncomputable section
namespace Freshet.Core
open Common ShortLived Classical Finset Function

/-- A salt: 48 bytes. -/
abbrev Salt := Fin 48 → Fin 256
/-- The message that FIPS 204 signs for `msg` with the salt in front, under the empty context: `0 ‖ 0 ‖ salt ‖ msg`. -/
def formatted (salt : Salt) (msg : Bytes) : Bytes := [0, 0] ++ List.ofFn salt ++ msg

/-! ## The signer -/
/-- The adversary calls `H`, fixes the key by a rotation `X^r` of the share and an offset, shows slot `k < cap` with a
rotation `X^g` of its nonce, binds a shown slot to a message with the `w₁` that it names, or asks for the response of a
slot. The type `Off` of offsets is the signer's, for the reductions. -/
inductive Move (X Off : Type)
  | hash (x : Bytes) | key (r : ZMod 512) (o : Vec 6 Fq) | «show» (k : ℕ) (g : ZMod 512)
  | bind (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) | answer (k : ℕ)
/-- A refused request gets `none` and changes nothing. -/
abbrev Move.Reply {X Off : Type} : Move X Off → Type
  | .hash _ => Out | .key .. => Option (Vec 6 Fq) | .show .. => Option X | .bind .. => Option Salt
  | .answer _ => Option (Vec 5 ℤ)
/-- The calls of the hash. -/
def Move.isHash {X Off : Type} : Move X Off → Bool | .hash _ => true | _ => false

/-- What the binding of a slot fixed: the message, the named `w₁`, the salt, the digest `μ` and the challenge. -/
structure Binding where (msg : Bytes) (w1 : Vec 6 (ZMod 16)) (salt : Salt) (mu : Bytes) (c : Fin 256 → ℤ)
/-- A shown slot: its nonce, the nonce's rotation, its binding once made, and whether it has answered. -/
structure Slot where (y : Pair) (g : ZMod 512) (bound : Option Binding) (answered : Bool)
/-- The signer's share, its key vector once fixed with the share's rotation, and its slots. -/
structure State (S : Signer) where (s : Pair) (t : Option (Vec 6 Fq)) (r : ZMod 512) (slots : ℕ → Option Slot)

/-- Every slot up to `k` has been shown. -/
def State.shownTo {S : Signer} (st : State S) (k : ℕ) : Prop := ∀ i ≤ k, (st.slots i).isSome

variable (S : Signer)
/-- The signer's steps. The key is `Ā X^r s + o`, fixed once. `show` draws a nonce and shows it; `bind` draws the salt
and computes `μ` and `c` as FIPS 204's verifier does for `salt ‖ msg` at the named `w₁`; `answer` gives the response of a bound slot, as
often as asked, once every slot up to it has been shown. -/
def step (a : Rho × Mat) : (x : Move S.X S.Off) → State S → Prg (x.Reply × State S)
  | .hash x, st => (·, st) <$> call x
  | .key r o, st => pure (match st.t with
    | none => (some (image a.2 (rotP r st.s) + o), { st with t := some (image a.2 (rotP r st.s) + o), r := r })
    | some _ => (none, st))
  | .show k g, st => match st.t, st.slots k with
    | some _, none => if k < S.cap then do
        let y ← sample S.nonce
        let x := S.form (image a.2 (rotP g y))
        pure (some x, { st with slots := update st.slots k (some ⟨y, g, none, false⟩) })
      else pure (none, st)
    | _, _ => pure (none, st)
  | .bind k msg w1, st => match st.t, st.slots k with
    | some t, some e => match e.bound with
      | none => do
        let salt ← sample (unif Salt)
        let mu ← digest call (PK.of a t) (formatted salt msg)
        let (_, c) ← challengeOf call mu w1
        pure (some salt, { st with slots := update st.slots k (some { e with bound := some ⟨msg, w1, salt, mu, c⟩ }) })
      | some _ => pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => pure (match st.slots k with
    | some e => match e.bound with
      | some b => if st.shownTo k then
          (some (rot e.g e.y.1 + scale b.c (rot st.r st.s.1)),
            { st with slots := update st.slots k (some { e with answered := true }) })
        else (none, st)
      | none => (none, st)
    | none => (none, st))

/-! ## The game -/
/-- The adversary gets the seed and the matrix, and outputs a message, a salt and a signature. -/
abbrev Adversary := Rho × Mat → Prog (Move S.X S.Off) Move.Reply (Bytes × Salt × Sig)
variable {S}
/-- Consent at binding: no slot was bound to the message. -/
def consentBind (slots : ℕ → Option Slot) (msg : Bytes) : Prop :=
  ∀ k, ∀ e ∈ slots k, ∀ b ∈ e.bound, b.msg ≠ msg
/-- Consent at the answer: no slot that answered was bound to the message. -/
def consentAnswer (slots : ℕ → Option Slot) (msg : Bytes) : Prop :=
  ∀ k, ∀ e ∈ slots k, e.answered = true → ∀ b ∈ e.bound, b.msg ≠ msg
/-- The adversary wins if the stock verifier accepts its signature for `salt ‖ msg` under the key, and the rule of consent
`consent` holds for `msg`. -/
def wins (consent : (ℕ → Option Slot) → Bytes → Prop) (a : Rho × Mat) (out : Bytes × Salt × Sig) (st : State S) :
    Prg Prop := match st.t with
  | none => pure False
  | some t => do
    let ok ← accepts call 55 (PK.of a t) (formatted out.2.1 out.1) out.2.2
    pure (ok ∧ consent st.slots out.1)
variable (S)
/-- The game, in the random oracle model, for a rule of consent. -/
def game (consent : (ℕ → Option Slot) → Bytes → Prop) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (step S a) ⟨s, none, 0, fun _ => none⟩
  wins consent a r.1 r.2
def chance (consent : (ℕ → Option Slot) → Bytes → Prop) (𝒜 : Adversary S) : ℝ := Pr (game S consent 𝒜)
end Freshet.Core

/-! ## The reductions to one signer of `ShortLived` -/
namespace Freshet.Core
open Common ShortLived Classical Finset Function

/-- A shown slot as the reductions keep it: the slot of `ShortLived` that stands for it (none for the guessed slot); the
points of `H` that only that slot reads, namely the input of its digest and its point `μ ‖ w₁`, with `H`'s value `v` at the
point (none for the guessed slot); the message and salt of its binding; and whether it has answered. -/
structure SimSlot where
  (inShort : Option ℕ) (hidden : List Bytes) (v : Out) (bound : Option (Bytes × Salt)) (answered : Bool)
/-- The reductions' table of written values of `H`, their own answers at the points that they hide, the key vector once
known, the shown slots, and whether the guessed slot was asked to answer, which stops the run. -/
structure Sim where
  (table : Bytes → Option Out) (own : Bytes → Option Out) (t : Option (Vec 6 Fq)) (slots : ℕ → Option SimSlot)
  (stopped : Bool)
/-- The points that the reductions hide from the adversary: those that only a slot of `ShortLived` reads. -/
def Sim.Hides (st : Sim) (x : Bytes) : Prop :=
  ∃ k e, st.slots k = some e ∧ x ∈ e.hidden
/-- The slot of `ShortLived` for slot `k`: the same number, or with the guessed slot `n` left out. -/
def Sim.index (guess : Option ℕ) (k : ℕ) : Option ℕ := match guess with
  | none => some k
  | some n => if k < n then some k else if k = n then none else some (k - 1)

variable {S : Signer}
/-- `H` below, as the signer of `ShortLived` calls it. -/
def below (x : Bytes) : Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply Out := call (ShortLived.Move.hash x)
/-- `H` as the adversary sees it: a written value; at a hidden point, an answer of the reductions' own, drawn once; and
otherwise the value below. -/
def lookBelow (st : Sim) (x : Bytes) : Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply (Out × Sim) :=
  match st.table x with
  | some v => pure (v, st)
  | none => if st.Hides x then
      match st.own x with
      | some v => pure (v, st)
      | none => do
        let v ← sample (unif Out)
        pure (v, { st with own := update st.own x (some v) })
    else (·, st) <$> below x

/-- The reduction's host. `show` opens a slot of `ShortLived` on a message of 64 random bytes after the byte 1, which no
formatted message begins with, and reads `H` below at the key's encoding, at the input of the slot's digest and at its point `μ ‖ w₁`, and hides the last two; the guessed slot
instead shows the form of a uniform vector. `bind` draws the salt and, unless the slot is the guessed one, writes at `μ ‖ w₁`
of the salted message the value of `H` at the point of the slot of `ShortLived`. `answer` asks `ShortLived` for the
response, and stops the run at the guessed slot. -/
def simHost (a : Rho × Mat) (o₀ : S.Off) (guess : Option ℕ) :
    (x : Move S.X S.Off) → Sim → Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply (x.Reply × Sim)
  | .hash x, st => lookBelow st x
  | .key r o, st => do
    let rep ← call (ShortLived.Move.key (X := S.X) (Off := S.Off) r o)
    pure (rep, match rep with | some t => { st with t := some t } | none => st)
  | .show k g, st => match st.t with
    | none => pure (none, st)
    | some t => if (st.slots k).isSome ∨ S.cap ≤ k then pure (none, st) else
      match Sim.index guess k with
      | none => do
        let u ← sample (unif (Vec 6 Fq))
        let x := S.form u
        pure (some x, { st with slots := update st.slots k (some ⟨none, [], 0, none, false⟩) })
      | some k' => do
        let d ← sample (unif (Fin 64 → Fin 256))
        let dummy := [1] ++ List.ofFn d
        let rep ← call (ShortLived.Move.open k' dummy g o₀)
        match rep with
        | some x => do
          let h0 ← below (PK.of a t).encode
          let inp := take 64 h0 ++ dummy
          let muD := take 64 (← below inp)
          let pt := muD ++ w1Encode (S.point o₀ x)
          let v ← below pt
          let e : SimSlot := ⟨some k', [inp, pt], v, none, false⟩
          pure (some x, { st with slots := update st.slots k (some e) })
        | none => pure (none, st)
  | .bind k msg w1, st => match st.t, st.slots k with
    | some t, some e => match e.bound with
      | none => do
        let salt ← sample (unif Salt)
        let (h0, st1) ← lookBelow st (PK.of a t).encode
        let (hX, st2) ← lookBelow st1 (take 64 h0 ++ formatted salt msg)
        let mu := take 64 hX
        let e' := { e with bound := some (msg, salt) }
        let st3 := match e.inShort with
          | some _ => { st2 with table := update st2.table (mu ++ w1Encode w1) (some e.v) }
          | none => st2
        pure (some salt, { st3 with slots := update st3.slots k (some e') })
      | some _ => pure (none, st)
    | _, _ => pure (none, st)
  | .answer k, st => match st.slots k with
    | some e => if e.bound.isSome ∧ ∀ i ≤ k, (st.slots i).isSome then
        match e.inShort with
        | none => pure (none, { st with stopped := true })
        | some k' => do
          let rep ← call (ShortLived.Move.answer (X := S.X) (Off := S.Off) k')
          pure (rep, match rep with
            | some _ => { st with slots := update st.slots k (some { e with answered := true }) }
            | none => st)
      else pure (none, st)
    | none => pure (none, st)

/-- The reduction with a guess: it runs the adversary on its host and outputs the salted message with the signature, or
nothing if the run stopped. -/
def embedWith (o₀ : S.Off) (guess : Option ℕ) (𝒜 : Adversary S) : ShortLived.Adversary S := fun a => do
  let r ← (𝒜 a).serve (simHost a o₀ guess) ⟨fun _ => none, fun _ => none, none, fun _ => none, false⟩
  pure (if r.2.stopped then ([], []) else (formatted r.1.2.1 r.1.1, [r.1.2.2]))
/-- **The reduction**, with no guess. -/
def embed (o₀ : S.Off) (𝒜 : Adversary S) : ShortLived.Adversary S := embedWith o₀ none 𝒜
/-- **The reduction that guesses slot `n`.** -/
def embedAt (o₀ : S.Off) (n : ℕ) (𝒜 : Adversary S) : ShortLived.Adversary S := embedWith o₀ (some n) 𝒜

/-! ## Claims -/
variable (S)
/-- The bound of `ShortLived.Bound` for a reduction `𝔅` of an adversary with `q` calls of `H`: the reduction adds at most
five calls for each slot and outputs one signature. -/
def shortBound (W : Widths) (eS μ : ℝ) (q : ℕ) (𝔅 : ShortLived.Adversary S) : ℝ :=
  S.cap * (q + 9 * S.cap + 12) * μ + keyFactor S W eS * World.rom.mlwe65 (toKey W 𝔅) +
    endFactor S W eS * World.rom.stmsis65 (toSis W 𝔅)
/-- The chance that `cap` challenges drawn from uniform answers of `H` exceed the budget `B` at some root. -/
def overBudget : ℝ := Pr (do
  let o ← sample (unif (Fin S.cap → Out))
  pure (¬ Fits S.B (List.ofFn fun i => sampleInBall (o i))))
/-- The small terms, for `n = q + 9 cap + 16` calls of `H` in all: a salted point, a point of a slot of `ShortLived` or
the first 48 bytes of a value of `H` met ahead of time, and collisions of the first 64 bytes of values of `H`. -/
def small (q : ℕ) : ℝ := (16 * S.cap * (q + 9 * S.cap + 16) + (q + 9 * S.cap + 16) ^ 2 / 2 ^ 128) / 2 ^ 384
/-- The image of a nonce, in its public form, is at most `1 + e` times as likely as the form of a uniform vector, at every
rotation, for all matrices but a share `δ`. -/
def ImageNear (e δ : ℝ) : Prop :=
  mean (unif Mat) (fun A => if ∀ g, RatioLe (.ofReal (1 + e)) (S.nonce.map fun y => S.form (image A (rotP g y)))
    ((unif (Vec 6 Fq)).map S.form) then 0 else 1) ≤ .ofReal δ

/-- **Consent at binding.** A forger that no binding allowed wins at most as often as the reduction `embed` forges one
signer of `ShortLived`, plus the chance that the challenges exceed the budget and the small terms. -/
def BoundBind : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (q : ℕ) (o₀ : S.Off),
  (∀ a, (𝒜 a).Calls Move.isHash q) →
  chance S consentBind 𝒜 ≤ shortBound S W eS μ q (embed o₀ 𝒜) + overBudget S + small S q

/-- **Consent at the answer.** A forger that no answer allowed wins at most as often as `embed`, or `embedAt n` for one of
the `cap` slots at the factor `1 + e`, forges one signer of `ShortLived`. -/
def BoundAnswer : Prop := ∀ (S : Signer) (W : Widths) (eS μ e δ : ℝ), S.Fit W eS μ → 0 ≤ e → ImageNear S e δ →
  0 ≤ δ → ∀ (𝒜 : Adversary S) (q : ℕ) (o₀ : S.Off), (∀ a, (𝒜 a).Calls Move.isHash q) →
  chance S consentAnswer 𝒜 ≤ shortBound S W eS μ q (embed o₀ 𝒜) +
    ∑ n ∈ range S.cap, ((1 + e) * shortBound S W eS μ q (embedAt o₀ n 𝒜) + δ) + (S.cap + 1) * (overBudget S + small S q)
end Freshet.Core
