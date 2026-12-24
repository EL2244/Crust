import Moulin.IdealSigner.Statement.Released
/-! # The strong form: a release excuses one signature

The caller chooses the other parties' parts of each nonce, so a release does not fix one string as the signature. It fixes the
commitment hash `c~`. The adversary here wins with a valid signature whose message and `c~` were not released together, or with two
different valid signatures on one message that share `c~`. A list of more signatures on a message than responses were released for
it holds such a signature or such a pair (`Count`).

An accepted attempt has 16 ranked points, and the simulator of `Statement/Released` writes `H` at all of them. The simulator here
tosses a coin that never shows. On heads it leaves the points after the pick alone, and on tails those before it. So in an attempt
with a pick, each point but the pick's stays unwritten with chance at least `1/2`. An attempt with no pick is never released, and
the hidden verdict leaves its points unwritten with chance at least 0.393. The factor 2.545 covers both cases.

Two signatures at one point solve ML-DSA-65's own instance of MSIS, and a valid signature at an unwritten point is a key-only
forgery. So no term in the adversary's calls enters for collisions on `c~`. Two signatures at two written points that share `c~`
win and serve no solver. Such collisions among the simulator's own values cost `2^-256` at `2^60` attempts, which lies inside
the term `2^-198` of `late`.

The model, its limits and `bound` are those of `Moulin.IdealSigner.Statement` and `Statement/Released`. Further limits:
* No call models approval, the verdict and the response come in one reply, and the cap on attempts counts all openings.
* The term for MSIS stands inside `late` and `bound`, so it pays the factor 2.545 and the power. In the setting of `Figure` an
  advantage of `2^-128`, a yardstick for the loss, counts as `2^-126.35`. Theorem 1 of `proofs/moulin-strong.md` adds this term outside, with no loss.
* A release excuses one signature also where the honest run gives none, since too many hints or a long `z` can follow `b = 1`.
  By the simulated rates of the specification, this is up to 4% of accepted attempts at 17 signers, 11% at 40 and 33% at 128. A
  signature under such a `c~` is a forgery in SUF-CMA, yet it loses here. So SUF-CMA of an honest committee does not follow
  without a further step, and it is not claimed.
* `Count` is a fact on lists. An adversary that turns a longer list into a win must recompute the released picks, at 34 calls of
  `H` for each attempt. That step is not stated.
* Signatures are decoded. `Fips204.Main.canonical` shows that a string that decodes is the only encoding of its signature, but
  the game on bytes is not stated.
* These are not stated for this game: the ending at the stock signer, the parties' sampler, ExpandA from SHAKE128, the three-round
  form, and the form in which the summed commitment is rounded once. -/
noncomputable section
namespace Moulin.IdealSigner.Strong
open Common Classical Function
open Released (Verdicts late lastUnwritten)

/-! ## The game -/
/-- A message, its `μ` and the commitment hash of the pick. -/
structure Entry where (msg mu ct : Bytes)
/-- The entry of each opened attempt, and the entries of those for which a response was released. -/
structure Book where (opened : BlockId × Fin 4 → Option Entry) (released : List Entry)
def Book.empty : Book := ⟨fun _ => none, []⟩
/-- The entry of an attempt that has just been opened, if it has a pick. -/
def entry (σ : State) : Call → Option Entry
  | .commit no j .. => match σ.log.head?, σ.attempt no j with
    | some (msg, mu), some { stage := .opened (some p), .. } => some ⟨msg, mu, p.ct⟩
    | _, _ => none
  | _ => none
/-- What a call and its reply add, where `e` is the entry of the call. -/
def Book.note (B : Book) (e : Option Entry) : (x : Call) → x.Reply → Book
  | .commit no j .., some _ => { B with opened := update B.opened (no, j) e }
  | .release no j, some (some _) => { B with released := (B.opened (no, j)).toList ++ B.released }
  | _, _ => B
/-- No response was released for this message, or this `μ`, under this commitment hash. -/
def New : Fresh → List Entry → Entry → Prop
  | .message, l, e => ∀ x ∈ l, ¬ (x.msg = e.msg ∧ x.ct = e.ct)
  | .mu, l, e => ∀ x ∈ l, ¬ (x.mu = e.mu ∧ x.ct = e.ct)
/-- The verdict on an output with a second signature `sig'`, for any way to call `H`. -/
def wins {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (new : Fresh) (o : Output × Sig) (key : Option (PK × Vec 6 Fq))
    (released : List Entry) : Prog Q R Bool := key.elim (pure false) fun (pk, t) => do
  let forged ← o.1.forgery.elim (pure False) fun (msg, sig) => do
    let ok ← accepts hash 55 pk msg sig; let ok' ← accepts hash 55 pk msg o.2; let mu ← digest hash pk msg
    pure (ok ∧ (New new released ⟨msg, mu, sig.ct⟩ ∨ ok' ∧ o.2.ct = sig.ct ∧ o.2 ≠ sig))
  pure (decide (forged ∨ ∃ g ∈ o.1.guesses, ValidKey pk.A t g))
variable (C : Caps)
/-- The game against the ideal signer. The state holds the key and the book beside the rest. -/
def game (new : Fresh) : Game Unit Call.Reply (Output × Sig) :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note (entry y.2 x) x y.1)) <$> answer C σ.1 x σ.2.1)
    fun o σ => wins (call <| Oracle.hash ·) new o σ.2.1.key σ.2.2.released
abbrev Adversary := Unit → Prog Call Call.Reply (Output × Sig)

/-! ## The reduction -/
/-- The values to write, from the coin, the drawn values `o` whose first passing challenge has rank `l`, and the rank `l'` of the first
passing challenge under `H` as it stands. On heads they are `o` up to rank `l`. On tails `o l` goes to rank `l'` alone, or, if there is
none, `o` is written from rank `l` on. If no drawn challenge passes, all of `o` is written, and the attempt is never released. -/
def writes (heads : Bool) (o : Fin 16 → Out) : (l l' : Option (Fin 16)) → Fin 16 → Option Out
  | none, _, j => some (o j)
  | some l, l', j => if heads then (if j ≤ l then some (o j) else none) else match l' with
    | some l' => if j = l' then some (o l) else none
    | none => if l ≤ j then some (o j) else none
/-- The rank of the pick after these writes. -/
def rank (heads : Bool) (l : Fin 16) (l' : Option (Fin 16)) : Fin 16 := if heads then l else l'.getD l
/-- The table after the writes `o` at the points `x`. -/
def put (T : Table) (x : Fin 16 → Bytes) (o : Fin 16 → Option Out) : Table :=
  (List.finRange 16).foldl (fun T j => (o j).elim T fun v => update T (x j) (some v)) T
/-- An attempt with `b = 1` forms `w` as in the first simulator, and then reads `H` at its points. All else is as in `Statement/Released`. -/
def simulate (i : Instance) (sd₀ : LateSeed) : (x : Call) → (State × Table) × Verdicts → Code (x.Reply × (State × Table) × Verdicts)
  | .commit no j msg rest pub, ((σ, T), D) => match σ.key, σ.attempt no j with
    | some (pk, t), some τ@{ stage := .made, .. } => if σ.log.length < C.attempts then do
        let v ← sample (unif Fp); let b ← sample (coin (publicChance no.2.row v)); let mu ← digest T.read pk msg
        let (w, y, p, T) ← if b then do
          let o ← sample (unif (Fin 16 → Out)); let c ← each 16 fun l => sampleInBall <$> T.read (take 48 (o l))
          let z ← sample (τ.around no.2)
          let w ← (firstPassing c).elim (sample (unif _)) fun l => pure (image pk.A z - scale (c l) t)
          let w' := rounded w rest pub; let x := hashPoint pk.A mu w'
          let o' ← each 16 fun l => T.read (x l); let c' ← each 16 fun l => sampleInBall <$> T.read (take 48 (o' l))
          let heads ← sample (unif Bool)
          pure (w, (modq z.1, modq z.2),
            (firstPassing c).map fun l => ⟨ranked pk.A w' (rank heads l (firstPassing c')), take 48 (o l), c l⟩,
            put T x (writes heads o (firstPassing c) (firstPassing c')))
        else do
          let w ← sample (unif (Vec 6 Fq)); pure (w, τ.y, ← pick T.read pk.A mu (rounded w rest pub), T)
        pure (some w, ({ σ.setAttempt no j { τ with y := y, stage := .opened p } with log := (msg, mu) :: σ.log }, T),
          update D (no, j) (v, b))
      else pure (none, (σ, T), D)
    | _, _ => pure (none, (σ, T), D)
  | x, u => Released.simulate C i sd₀ x u
/-- The output with the second signature in place of the first, unless the first is valid at an unwritten point. -/
def select (o : Output × Sig) (i : Instance) (u : State × Table) : Code Output := do
  pure (if ← lastUnwritten ⟨o.1.forgery, []⟩ i u then o.1 else ⟨o.1.forgery.map fun f => (f.1, o.2), o.1.guesses⟩)
/-- This simulator with a last step. -/
def reduction {β : Type} (last : Output × Sig → Instance → State × Table → Code β) :
    Layer Unit Call.Reply (Output × Sig) Instance (fun _ : Bytes => Out) β where
  σ := (Instance × LateSeed) × (State × Table) × Verdicts
  Z := Oracle
  V := Oracle.Answer
  ν := Oracle.law
  first i := (fun sd => ((), (i, sd), (State.empty, fun _ => none), fun _ => (0, false))) <$>
    sample (given (unif LateSeed) (·.rho = i.1.1))
  host x u := (fun y => (y.1, u.1, y.2)) <$> simulate C u.1.1 u.1.2 x u.2
  last o u := last o u.1.1 u.2.1
/-- A last step of the earlier reductions, on the selected output. -/
def selected {β : Type} (last : Output → Instance → State × Table → Code β) (o : Output × Sig) (i : Instance) (u : State × Table) :
    Code β := do last (← select o i u) i u
/-- The solver of MSIS hands on the difference of the two responses. -/
def lastPair (o : Output × Sig) (i : Instance) (_ : State × Table) : Code (Vec 5 Fq × Vec 6 Fq) :=
  let x := o.1.forgery.elim 0 (·.2.z) - o.2.z; pure (x, -i.1.2.app x)
abbrev forger := reduction C (selected lastForgery)
abbrev finder := reduction C (selected lastKey)
abbrev distinguisher := reduction C (selected lastUnwritten)
abbrev solver := reduction C (selected lastTarget)

/-! ## The claims -/
variable (A : Adversary)
/-- MSIS at the bounds of ML-DSA-65's strong unforgeability. The solver draws a key of its own. -/
def toMsis : ℝ := World.rom.msis65 fun a => do (reduction C lastPair).run A (a, image a.2 (← sample Stock.key))
/-- Key-only forgery with `t` in full, key recovery and MSIS. -/
def toForgery : ℝ := World.rom.nma65 true ((forger C).run A) + KeyOnly.recovery World.rom Stock.key ((finder C).run A) + toMsis C A
/-- MLWE, SelfTargetMSIS and MSIS, all at the parameters of ML-DSA-65's own proof. -/
def toLattices : ℝ := (World.rom.mlwe65 fun a t => (distinguisher C).run A (a, t)) +
  (World.rom.stmsis65 fun a t => (solver C).run A (a, t)) + toMsis C A
/-- The claims of `IdealSigner.Secure` for this game. -/
def Secure (α : ℝ) (v : Gains) (M : ℕ) : Prop :=
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (late (toForgery C A + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512))) ∧
  (game C .mu).chance A ≤ bound C.resharings C.attempts α (late (toLattices C A)) ∧
  (game C .message).chance A ≤ (game C .mu).chance A + v.collide 1 (64 * (M + 2)) (1 / 2 ^ 512)
/-- **Classical adversaries** with `n` oracle calls and `M` messages. -/
def Classical : Prop := ∀ C α A n M, Range C α → (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M →
  n + M ≤ 2 ^ 256 → Secure C A α (Gains.counted n) M
/-- **Quantum adversaries** with `n` calls in superposition in `d` layers and `h` classical calls. -/
def Quantum : Prop := ∀ C α (A : Quantum.Attacker Unit Call Call.Reply (Output × Sig)) n d h M, Range C α →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → n + h + M ≤ 2 ^ 256 →
  Secure C A.shadow α (Gains.quantum n d h) M
/-- The base of the power in the second bound is never negative. -/
def Positive : Prop := ∀ C A, 0 ≤ late (toLattices C A)
/-- **In numbers**, in the setting of `IdealSigner.Figure`. It is void wherever that figure is. -/
def Figure : Prop := ∀ C (A : Quantum.Attacker Unit Call Call.Reply (Output × Sig)) n d h M, Range C 4096 → C.resharings ≤ 2 ^ 22 →
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n → n + h + 64 * (M + 2) ≤ 2 ^ 180 →
  let win := (game C .mu).chance A.shadow
  win ≤ 2.6 * (toForgery C A.shadow + 1 / 2 ^ 148) ^ (0.9978 : ℝ) + 1 / 2 ^ 137 ∧
    win ≤ 2.6 * (toLattices C A.shadow + 1 / 2 ^ 199) ^ (0.9978 : ℝ) + 1 / 2 ^ 137
/-- The counts of `IdealSigner.Light`, for this simulator. -/
def Light {β : Type} (last : Output × Sig → Instance → State × Table → Code β) : Prop :=
  Hop.Reduction (reduction C last) Call.isOracle (fun _ => true) (reduction C last).run (fun u => (u.1, u.2.1.2))
    (fun d => {x | d.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ)) reading [Out, Mat, Weights] 1 64 1
/-- **The solvers make few calls.** Their last steps are written above and in `Statement/Reduction`. Running time is not counted. -/
def Cheap : Prop := ∀ C, Light C (selected lastForgery) ∧ Light C (selected lastKey) ∧ Light C (selected lastUnwritten) ∧
  Light C (selected lastTarget) ∧ Light C lastPair
/-- The game covers the one with late approval, whatever second signature the adversary names. -/
def Stronger : Prop := ∀ C new A, (Released.game C new).chance (fun i => Prod.fst <$> A i) ≤ (game C new).chance A
/-- **The count form, on lists.** Among more signatures than releases on a message, or on a `μ`, one has a new commitment hash or
two share one. -/
def Count : Prop := ∀ (new : Fresh) (l : List Entry) (msg mu : Bytes) (S : Finset Sig),
  l.countP (fun x => match new with | .message => x.msg = msg | .mu => x.mu = mu) < S.card →
  (∃ s ∈ S, New new l ⟨msg, mu, s.ct⟩) ∨ ∃ s ∈ S, ∃ s' ∈ S, s'.ct = s.ct ∧ s' ≠ s
/-- The claims of this file. -/
def Claim : Prop := Classical ∧ Quantum ∧ Positive ∧ Figure ∧ Cheap ∧ Stronger ∧ Count
end Moulin.IdealSigner.Strong
