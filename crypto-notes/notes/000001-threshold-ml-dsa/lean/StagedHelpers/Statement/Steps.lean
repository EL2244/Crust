import StagedHelpers.Statement.Identity
/-! # Staged openings on three helpers: the ideal steps

This is Nunatak's online game (`Nunatak/Statement/Online`) with the openings that outside signers allow. No signer checks a tag, so the signers of
an attempt may hold different messages, or false high bits, and then they open values at other challenges. Such a sum is called *stray*.
The adversary names two of the three pieces of each nonce and attempt, and lacks the piece `J`.

* An attempt is *settled* when its last honest signer takes a message, and `w₁` shows. It is *common* if all took one message, which is then signed.
* The low part `ψ'` of an attempt shows at the true challenge, or once at a challenge that the adversary names. After that the masks stay shut.
* A nonce is opened once. The true opening of its newest attempt shows `ψ`, and the masks if the test passes. A stray opening shows `ψ` at a named challenge.
* In the *early* form `V` shows with `w₁`, and the nonce serves this attempt alone.

One named challenge stands for the challenges of all honest signers, since the adversary may be given the key shares of all of them but one.

The reduction `toOnline` turns a forger of these steps into a forger of the online game, and `detachTest` gives two distinguishers for decision MLWE at each
settled attempt, common or not. No theorem gives a bound on forgery over these steps, or counts the calls of the reduction. -/
noncomputable section
namespace StagedHelpers.Steps
open Classical Finset Function Common Common.Regularity Nunatak
open scoped BigOperators

/-- What the adversary asks. Nonces and attempts are counted from 0. -/
inductive Ask
  /-- A new nonce, with the two known pieces. It shows the rounding `g`. -/
  | nonce (J : Piece) (X : Piece → NoncePiece)
  /-- A new attempt on nonce `n` is settled, on a common message or on none. It shows `w₁`, and `V` if it is early. -/
  | attempt (n : ℕ) (P : Piece → AttemptPiece) (msg : Option Bytes) (early : Bool)
  /-- The low part of attempt `a`, at the true challenge (`none`) or at a named one. -/
  | low (a : ℕ) (c : Option Chal)
  /-- The true opening of attempt `a`. -/
  | reveal (a : ℕ)
  /-- A stray opening of nonce `n`. -/
  | stray (n : ℕ) (c : Chal)
abbrev Ask.Reply : Ask → Type
  | .nonce .. => Vec 5 (ZMod 8) | .attempt .. => Option (High × Vec 6 Fq) | .low .. => Option (Vec 6 Fq)
  | .reveal _ => Option (Vec 5 Fq × Option Rel) | .stray .. => Option (Vec 5 Fq)
def Ask.isAttempt : Ask → Bool | .attempt .. => true | _ => false
def Ask.isEarly : Ask → Bool | .attempt _ _ _ early => early | _ => false

/-- The marks of a nonce: it was opened, it serves an early attempt, and its newest attempt. -/
structure Marks where (spent sealed : Bool := false) (last : Option ℕ := none)
/-- The marks of an attempt. `shown` says whether a low part has shown, and whether it was the true one. -/
structure Stand where (nonce : ℕ) (msg : Option Bytes) (early : Bool) (shown : Option Bool := none)
/-- The nonce takes a new attempt. -/
def Marks.Takes (r : Marks) (early : Bool) : Prop := r.spent = false ∧ r.sealed = false ∧ (early → r.last = none)
/-- The low part may show: the true one of a common attempt with no stray one, and a stray one if none has shown. -/
def Stand.Shows (t : Stand) (c : Option Chal) : Prop :=
  t.early = false ∧ if c = none then t.msg ≠ none ∧ t.shown ≠ some false else t.shown = none
/-- Attempt `a` may open truly. -/
def Stand.Opens (t : Stand) (a : ℕ) (r : Marks) : Prop := t.msg ≠ none ∧ t.shown ≠ some false ∧ r.spent = false ∧ r.last = some a

structure NonceRec extends Marks where (J : Piece) (X : Piece → NoncePiece)
/-- An attempt holds `ξ'`, and if it is common what it shows at the true challenge, with its signature if the test passes. -/
structure AttemptRec extends Stand where (low : Vec 6 Fq) (out : Shown × Option Sig)
structure State where
  (nonces : List NonceRec := []) (attempts : List AttemptRec := []) (log : Log := []) (stopped : Bool := false)

section Host
variable (W : World) (a : Rho × Mat) (s : Pair) (d : ℕ) (probe : Option (ℕ × Vec 6 Fq))
/-- The ideal steps. The game is the case `d = 0` with no probe. In the other cases, which only reductions run, the first `d` attempts are *detached*: what follows
such an attempt on its nonce reads a new point with the same rounding, and what it shows beside true values is uniform. A probe `(τ, b)` puts `b` in place
of the hidden `A m - m'` of attempt `τ`, whose true opening stops the run. -/
def parties : (x : W.Q ⊕ Ask) → State → W.Prog (Two W.R Ask.Reply x × State)
  | .inl y, st => (·, st) <$> call y
  | .inr (.nonce J X), st => do
    let X := update X J (← sample (unif NoncePiece))
    pure (gOf X, { st with nonces := st.nonces ++ [{ J, X }] })
  | .inr (.attempt n P msg early), st => match st.nonces[n]? with
    | some r => if r.Takes early then do
        let j := st.attempts.length
        let X ← refresh d r.J r.X r.last
        let P := update P r.J (← sample (unif AttemptPiece))
        let b (K : Piece) := maskImage a.2 (P K); let u (K : Piece) := dither'Of (P K)
        let planted := probe.filter (·.1 = j)
        let b := planted.elim b fun y => update b r.J y.2
        let x' := x's a.2 X b u
        let out : Shown × Option Sig ← match msg with
          | none => pure ((0, none), none)
          | some m => do
            let mu ← digest W.hash (.of a (image a.2 s)) m
            if planted.isSome then (fun o => ((o.1, none), none)) <$> outcome W.hash a.2 s X b u mu else settle W.hash a.2 s r.J X P mu
        let y ← if msg = none ∧ j < d then sample (unif (High × Vec 6 Fq)) else pure (w1Of x', storedSum a.2 X x')
        pure (some (y.1, if early then y.2 else 0), { st with
          nonces := st.nonces.set n { r with X, sealed := early, last := some j }
          attempts := st.attempts ++ [{ nonce := n, msg, early, low := lowSum x', out }]
          log := (msg.map (·, none)).toList ++ st.log })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.low j c), st => match st.attempts[j]? with
    | some t => if t.Shows c then do
        let v ← c.elim (pure t.out.1.1.2.1) fun c => if j < d then sample (unif _) else pure (t.low - 16 • scale c (modq s.2))
        pure (some v, { st with attempts := st.attempts.set j { t with shown := some c.isNone } })
      else pure (none, st)
    | none => pure (none, st)
  | .inr (.reveal j), st => pure <| match st.attempts[j]?.bind fun t => st.nonces[t.nonce]?.map (t, ·) with
    | some (t, r) => if t.Opens j r.toMarks then (some (t.out.1.1.2.2, t.out.1.2), {
          nonces := st.nonces.set t.nonce { r with spent := true }
          attempts := st.attempts.set j { t with shown := some true }
          log := (t.msg.bind fun m => t.out.2.map fun σ => (m, some σ)).toList ++ st.log
          stopped := st.stopped || probe.any (·.1 = j) })
      else (none, st)
    | none => (none, st)
  | .inr (.stray n c), st => match st.nonces[n]? with
    | some r => if r.spent = false then do
        let X ← refresh d r.J r.X r.last
        pure (some (psiOf X c s), { st with nonces := st.nonces.set n { r with spent := true } })
      else pure (none, st)
    | none => pure (none, st)
end Host

section Game
variable (W : World)
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R Ask.Reply) (Bytes × Sig)
/-- The forger asks for at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- The forger asks for no early attempt. -/
def NoEarly (B : Forger W) : Prop := ∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Ask.isEarly) 0
/-- A win is a signature that the stock verifier accepts, on a message of no common attempt (ordinary), or a pair that no true opening gave (strong). -/
def play (strong : Bool) (B : Forger W) (a : Rho × Mat) (s : Pair) (d : ℕ) (probe : Option (ℕ × Vec 6 Fq)) : W.Prog Prop := do
  let ((m, σ), st) ← (B (a, image a.2 s)).serve (parties W a s d probe) {}
  pure ((← accepts W.hash 55 (.of a (image a.2 s)) m σ) ∧ (if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst) ∧ st.stopped = false)
/-- The game, under a key with the distribution of FIPS 204. -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  play W strong B a s 0 none
/-- The two distinguishers that detach attempt `τ`. Each makes its own key and puts its sample at `τ`, before the step and after it (`after`). -/
def detachTest (strong after : Bool) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  play W strong B a (← sample Stock.key) (if after then τ + 1 else τ) (some (τ, b))

/-! ## The reduction to the online game -/
/-- What the reduction keeps: the marks, each rounding, and for a common attempt its number in the online game, `ψ'`, and the opening of an early one. -/
structure Notes where
  nonces : List (Marks × Vec 5 (ZMod 8)) := []
  attempts : List (Stand × ℕ × Vec 6 Fq × Option (Vec 5 Fq × Option Rel)) := []
  count : ℕ := 0
/-- It passes nonces, common attempts and true openings on, and answers all else uniformly. It opens an early attempt at once, and forms `V` by `Identity`. -/
def relay (pk : Key) : (x : W.Q ⊕ Ask) → Notes → Protocol.Online W (Two W.R Ask.Reply x × Notes)
  | .inl y, z => (·, z) <$> call (R := Two W.R Nunatak.Ask.Reply) (.inl y)
  | .inr (.nonce J X), z => (fun g => (g, { z with nonces := z.nonces ++ [({}, g)] })) <$> Protocol.askOnline W (.nonce J X)
  | .inr (.attempt n P msg early), z => match z.nonces[n]? with
    | some (r, g) => if r.Takes early then
        let nonces := z.nonces.set n ({ r with sealed := early, last := some z.attempts.length }, g)
        let t : Stand := { nonce := n, msg, early }
        match msg with
        | none => (fun y => (some (y.1, if early then y.2 else 0), { z with nonces, attempts := z.attempts ++ [(t, 0, 0, none)] })) <$>
            sample (unif (High × Vec 6 Fq))
        | some m => do
          let v := (← Protocol.askOnline W (.attempt n P m) : Option (High × Vec 6 Fq)).getD 0
          let o : Option (Vec 5 Fq × Option Rel) ← if early then Protocol.askOnline W (.reveal z.count) else pure none
          let (_, c) ← Protocol.lift W do challengeOf W.hash (← digest W.hash (.of pk.1 pk.2) m) v.1
          let V := o.elim 0 fun o => v.2 - 2 • pk.1.2.app o.1 + 16 • scale c pk.2 - offset pk.1.2 g
          pure (some (v.1, V), { nonces, attempts := z.attempts ++ [(t, z.count, v.2, o)], count := z.count + 1 })
      else pure (none, z)
    | none => pure (none, z)
  | .inr (.low j c), z => match z.attempts[j]? with
    | some t => if t.1.Shows c then
        (fun v => (some v, { z with attempts := z.attempts.set j ({ t.1 with shown := some c.isNone }, t.2) })) <$>
          c.elim (pure t.2.2.1) fun _ => sample (unif _)
      else pure (none, z)
    | none => pure (none, z)
  | .inr (.reveal j), z => match z.attempts[j]?.bind fun t => z.nonces[t.1.nonce]?.map (t, ·) with
    | some (t, r) => if t.1.Opens j r.1 then
        (·, { z with
          nonces := z.nonces.set t.1.nonce ({ r.1 with spent := true }, r.2)
          attempts := z.attempts.set j ({ t.1 with shown := some true }, t.2) }) <$>
          if t.1.early then pure t.2.2.2 else Protocol.askOnline W (.reveal t.2.1)
      else pure (none, z)
    | none => pure (none, z)
  | .inr (.stray n _), z => match z.nonces[n]? with
    | some r => if r.1.spent = false then
        (fun v => (some v, { z with nonces := z.nonces.set n ({ r.1 with spent := true }, r.2) })) <$> sample (unif _)
      else pure (none, z)
    | none => pure (none, z)
/-- The forger of the online game. It runs `B` once. -/
def toOnline (B : Forger W) : Nunatak.Forger W := fun pk => Prod.fst <$> (B pk).serve (relay W pk) {}

/-! ## The terms -/
/-- The terms for the matrix and for capped loops. -/
def small (expandA : Rho → Mat) (N : ℕ) : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- The ordinary bound, where `w` reads a distinguisher as an advantage. -/
def bound (w : W.Distinguisher (Vec 6 Fq) → ℝ) (N L : ℕ) (B : Forger W) : ℝ := let B' := toOnline W B
  W.euf65 true L (toStock W L B') + ∑ τ ∈ range N, (w (detachTest W false false B τ) - w (detachTest W false true B τ) + w (maskTest W L N B' τ))
/-- The strong bound, with Nunatak's fourth term and its two statistical terms. -/
def strongBound (w : W.Distinguisher (Vec 6 Fq) → ℝ) (N L : ℕ) (B : Forger W) : ℝ := let B' := toOnline W B
  W.suf65 true L (toStock W L B') + ∑ τ ∈ range N, (w (detachTest W true false B τ) - w (detachTest W true true B τ) + w (nearTest W N B' τ) +
    w (strongMaskTest W L N B' τ)) + N * count + N * L / 2 ^ 25600
/-- The advantage at the masks' own distribution (rung 3). -/
def atMasks (D : W.Distinguisher (Vec 6 Fq)) : ℝ := W.mlwe maskKey D
/-- The same number, as an advantage against ML-DSA-65's own instance (rung 2). -/
def atKey (D : W.Distinguisher (Vec 6 Fq)) : ℝ := W.mlwe65 (Ladder.widenM widening D)
end Game

end StagedHelpers.Steps
