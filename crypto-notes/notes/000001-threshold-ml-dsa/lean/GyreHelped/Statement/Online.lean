import GyreHelped.Statement.Prep
/-! # The online game with false replies

In the signing protocol the coordinator answers round 1 with a sum `E*` of its own choice. If its reply changes the high bits
that the signers read, `w₁* = (-D - E*) mod 16`, they open `ψ` and `ψ'` at the challenge `c*` of `w₁*` in round 2, and the lock
keeps `m` shut. (A false reply that keeps the high bits opens at the true challenge, and the lock still keeps `m` shut.) The wrapped game of `prep` has no room for this, so this file states a game with one change: the opening of an
attempt names the high bits `w₁*` that the signers read. It shows `(ψ(c*), ψ'(c*))`, and the mask `m` only if `w₁* = w₁` and
the test passes. A nonce has one attempt, as in the protocol.

The reduction `toWrapped` passes nonces, attempts and true openings on to the wrapped game, and answers an opening at false
high bits with uniform values. The change costs two terms of decision MLWE at the masks' distribution for each attempt, one added and one subtracted (each
advantage carries a sign, `Common.Hardness`).
The distinguishers `lieTest` plant the sample in attempt `τ`, accept only if attempt `τ` is opened at false high bits, and
answer that opening from the sample's view and the key, or uniformly. On a true sample their difference is the step from
true to uniform answers at attempt `τ`. On a uniform sample the view is uniform (`UniformView`), so both answers are uniform
and the two distinguishers agree. -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-- `(ψ, ψ')` at the challenge `c'`, from the view at the challenge `c` and the key. -/
def atChallenge (s : Pair) (c c' : Fin 256 → ℤ) (v : View) : Vec 5 Fq × Vec 6 Fq :=
  (v.2.1 - 8 • scale c (modq s.1) + 8 • scale c' (modq s.1), v.2.2 + 16 • scale c (modq s.2) - 16 • scale c' (modq s.2))

/-! ## The game -/

/-- What the adversary asks of the parties. -/
inductive Ask
  /-- A new nonce after the opened value `D`, which the adversary names. -/
  | nonce (d : Vec 6 Fq)
  /-- The attempt of nonce `n` (counted from 0) on a formatted message. It shows `w₁`, or nothing if the nonce does not exist
  or already has an attempt. -/
  | attempt (n : ℕ) (msg : Bytes)
  /-- Opens the attempt of nonce `n` at the high bits `w₁*`. It shows `(ψ(c*), ψ'(c*))` for the challenge `c*` of `w₁*`, and `m`
  if `w₁* = w₁` and the attempt passes. It shows nothing if there is no attempt or it is open already. -/
  | reveal (n : ℕ) (w1 : Vec 6 (ZMod 16))
/-- The answer to each ask. -/
abbrev Ask.Reply : Ask → Type
  | .nonce _ => Unit
  | .attempt .. => Option (Vec 6 (ZMod 16))
  | .reveal .. => Option ((Vec 5 Fq × Vec 6 Fq) × Option (Vec 5 ℤ))
/-- The asks that start an attempt. -/
def Ask.isAttempt : Ask → Bool
  | .attempt .. => true
  | _ => false
/-- An attempt: its index among all attempts, its message and `μ`, what it shows at the true challenge with `m` if it passes,
its signature if it passes, and the high bits at which it was opened. -/
structure AttemptRec where
  (index : ℕ) (msg mu : Bytes) (shown : Shown) (sig : Option Sig) (opened : Option (Vec 6 (ZMod 16)))
/-- A nonce: its `D`, and its attempt if it has one. -/
structure NonceRec where (d : Vec 6 Fq) (att : Option AttemptRec)
/-- The state of a run: nonces in order of creation, the count of attempts, and the messages that attempts took. -/
structure State where (nonces : List NonceRec) (count : ℕ) (log : List Bytes)
/-- The empty state. -/
def State.empty : State := ⟨[], 0, []⟩
/-- Attempt `τ` was opened at false high bits. -/
def State.Lied (st : State) (τ : ℕ) : Prop :=
  ∃ r ∈ st.nonces, ∃ t w, r.att = some t ∧ t.index = τ ∧ t.opened = some w ∧ w ≠ t.shown.1.1

section Host
variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y)) (H : Bytes → Out) (pk : PK)
  (answer : ℕ → Vec 6 Fq → Bytes → Prog Q R (Shown × Option Sig))
  (lie : ℕ → View → (Fin 256 → ℤ) → (Fin 256 → ℤ) → Prog Q R (Vec 5 Fq × Vec 6 Fq))
/-- The parties, as one host. Calls to the oracles pass on by `up`. Attempt `j` is answered by `answer j D μ`. An opening at
high bits other than the attempt's own is answered by `lie j v c c*`, from the view `v` at the true challenge `c` and the
challenge `c*` of the named bits. -/
def parties : (x : Q₀ ⊕ Ask) → State → Prog Q R (Two R₀ Ask.Reply x × State)
  | .inl y, st => (·, st) <$> up y
  | .inr (.nonce d), st => pure ((), { st with nonces := st.nonces ++ [⟨d, none⟩] })
  | .inr (.attempt n msg), st =>
    match st.nonces[n]? with
    | some ⟨d, none⟩ => do
      let mu ← digest (fun x => (pure (H x) : Prog Q R Out)) pk msg
      let (x, σ) ← answer st.count d mu
      pure (some x.1.1, ⟨st.nonces.set n ⟨d, some ⟨st.count, msg, mu, x, σ, none⟩⟩, st.count + 1, msg :: st.log⟩)
    | _ => pure (none, st)
  | .inr (.reveal n w1), st =>
    match st.nonces[n]? with
    | some ⟨d, some t⟩ => if t.opened.isSome then pure (none, st) else do
      let st' := { st with nonces := st.nonces.set n ⟨d, some { t with opened := some w1 }⟩ }
      if w1 = t.shown.1.1 then pure (some (t.shown.1.2, t.shown.2), st')
      else do
        let o ← lie t.index t.shown.1 (Wrapped.chal H t.mu t.shown.1.1) (Wrapped.chal H t.mu w1)
        pure (some (o, none), st')
    | _ => pure (none, st)
end Host

section Game
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- The world of fixed functions `H` and ExpandA. -/
abbrev W : World := .plain H expandA
/-- A forger calls the oracles or asks the parties, with the seed, the matrix and all of `t`. -/
abbrev Forger := (Rho × Mat) × Vec 6 Fq → Prog ((W H expandA).Q ⊕ Ask) (Two (W H expandA).R Ask.Reply) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger H expandA) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- Runs a forger under the key `s`, and gives its result with the last state. -/
def run (B : Forger H expandA) (a : Rho × Mat) (s : Pair)
    (answer : ℕ → Vec 6 Fq → Bytes → Prog Empty (fun _ => Unit) (Shown × Option Sig))
    (lie : ℕ → View → (Fin 256 → ℤ) → (Fin 256 → ℤ) → Prog Empty (fun _ => Unit) (Vec 5 Fq × Vec 6 Fq)) :
    (W H expandA).Prog ((Bytes × Sig) × State) :=
  (B (a, image a.2 s)).serve (parties (fun y => call y) H (PK.of a (image a.2 s)) answer lie) State.empty
/-- The forger wins with a signature that the stock verifier accepts, on a message that no attempt took. -/
def Wins (a : Rho × Mat) (s : Pair) (r : (Bytes × Sig) × State) : (W H expandA).Prog Prop := do
  pure ((← accepts (W H expandA).hash 55 (PK.of a (image a.2 s)) r.1.1 r.1.2) ∧ r.1.1 ∉ r.2.log)
/-- The online game, under a key with the distribution of FIPS 204. An attempt draws its masks and values when its
message comes, and an opening at other high bits shows the true `ψ` and `ψ'` there. -/
def game (B : Forger H expandA) : (W H expandA).Prog Prop := do
  let a ← (W H expandA).matrix; let s ← sample Stock.key
  Wins H expandA a s (← run H expandA B a s (fun _ d mu => attempt (fixedHash H) a.2 s d mu)
    (fun _ v c c' => pure (atChallenge s c c' v)))
end Game

/-! ## The reductions -/

section Reductions
variable (H : Bytes → Out) (expandA : Rho → Mat)
/-- What `toWrapped` keeps for each nonce: the index of its wrapped attempt, `w₁`, and whether it is opened. -/
abbrev Kept := List (Option (ℕ × Vec 6 (ZMod 16) × Bool)) × ℕ
/-- How `toWrapped` answers one ask. -/
def relay : (x : (W H expandA).Q ⊕ Ask) → Kept →
    Prog ((W H expandA).Q ⊕ prep.Ask) (Two (W H expandA).R Wrapped.Prep.Ask.Reply) (Two (W H expandA).R Ask.Reply x × Kept)
  | .inl y, k => (·, k) <$> call (R := Two (W H expandA).R Wrapped.Prep.Ask.Reply) (Sum.inl y)
  | .inr (.nonce d), k => do
    let _ ← call (R := Two (W H expandA).R Wrapped.Prep.Ask.Reply) (Sum.inr (Wrapped.Prep.Ask.nonce (P := prep) d))
    pure ((), (k.1 ++ [none], k.2))
  | .inr (.attempt n msg), k =>
    match k.1[n]? with
    | some none => do
      let r ← call (R := Two (W H expandA).R Wrapped.Prep.Ask.Reply)
        (Sum.inr (Wrapped.Prep.Ask.attempt (P := prep) n () msg))
      match r with
      | some w1 => pure (some w1, (k.1.set n (some (k.2, w1, false)), k.2 + 1))
      | none => pure (none, k)
    | _ => pure (none, k)
  | .inr (.reveal n w1), k =>
    match k.1[n]? with
    | some (some (j, w, false)) =>
      let k' : Kept := (k.1.set n (some (j, w, true)), k.2)
      if w1 = w then do
        let r ← call (R := Two (W H expandA).R Wrapped.Prep.Ask.Reply) (Sum.inr (Wrapped.Prep.Ask.reveal (P := prep) j))
        pure (r, k')
      else do
        let o ← sample (unif (Vec 5 Fq × Vec 6 Fq))
        pure (some (o, none), k')
    | _ => pure (none, k)
/-- The forger of the wrapped game. It runs `B` once. Nonces, attempts and openings at an attempt's own high bits pass on to
the wrapped game, and an opening at other high bits is answered with uniform values. -/
def toWrapped (B : Forger H expandA) : prep.Forger H expandA := fun pk =>
  Prod.fst <$> (B pk).serve (relay H expandA) ([], 0)
/-- The distinguisher for the false openings of attempt `τ`. It makes its own key. Attempt `τ` reads the sample in place of
`A m - m'` and opens no mask. Other attempts are true. An opening at false high bits is answered uniformly for attempts below
`τ`, and truly above `τ`. At `τ` it is answered from the sample's view and the key if `fromView`, and uniformly otherwise.
It accepts if the forger wins and attempt `τ` was opened at false high bits. -/
def lieTest (fromView : Bool) (B : Forger H expandA) (τ : ℕ) : (W H expandA).Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key
  let r ← run H expandA B a s
    (fun j d mu => if j = τ then (fun v => ((v.1, none), none)) <$> view (fixedHash H) a.2 s b d mu
      else attempt (fixedHash H) a.2 s d mu)
    (fun j v c c' => if j < τ ∨ (j = τ ∧ fromView = false) then sample (unif (Vec 5 Fq × Vec 6 Fq))
      else pure (atChallenge s c c' v))
  pure ((← Wins H expandA a s r) ∧ r.2.Lied τ)
end Reductions

/-! ## The claims -/

/-- **False openings cost two MLWE terms an attempt.** A forger of the online game with false replies that starts `N`
attempts gives a forger of the wrapped game that starts as many, and wins as often but for two terms of decision MLWE at the
masks' distribution for each attempt, one of them subtracted. -/
def Lies : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger H expandA), Starts H expandA B N →
  let W : World := .plain H expandA
  W.Pr (game H expandA B) ≤ W.Pr (prep.game H expandA (toWrapped H expandA B)) +
    ∑ τ ∈ range N, (W.mlwe maskKey (lieTest H expandA true B τ) - W.mlwe maskKey (lieTest H expandA false B τ))
/-- The wrapped forger starts at most as many attempts. -/
def StartsFew : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) (B : Forger H expandA), Starts H expandA B N →
  prep.Starts H expandA (toWrapped H expandA B) N
/-- **Unforgeability of the online game with false replies.** For every function in place of the hash and of ExpandA, a
forger that starts `N` attempts gives a forger of the stock signer with `L ≥ 6` passes and `t` given. The loss is three
terms of decision MLWE, each with its sign, at the masks' distribution for each attempt, `N` times majority Gyre's statistical term and `N/2^299`. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger H expandA),
  Starts H expandA B N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toWrapped H expandA B
  W.Pr (game H expandA B) ≤ W.euf65 true L (prep.toStock H expandA L B') +
    ∑ τ ∈ range N, (W.mlwe maskKey (lieTest H expandA true B τ) - W.mlwe maskKey (lieTest H expandA false B τ) +
      W.mlwe maskKey (prep.test H expandA L B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
end GyreHelped.Online
