import JointTest.Statement.Core

/-! # Robust Pingo: the game on attempts with turns and audits (Games 7 to 9)

This is the game on attempts of `JointTest/Statement/Core` with the two changes of proofs/pingo-robust.md that reach it.
* *Turns.* Each signer has an exponent `a`. The opened sum holds its cells turned by `X^a`, it scores at `X^(-a) c`, and a release sums the
  nonces times `X^a`. In the pick loop the simulator turns the image of the last signer back.
* *Audits.* A signer that has shown no image may open its whole nonce. It then never scores, so the attempt has no last score and no
  release. The simulator draws this nonce from a distribution that reads no key (Lemma A is the premise `audit`).

The adversary names all exponents with the team, before the toss. `Statement/Late` draws them at a later call and reduces that game to this one. The game enforces the rule on releases. The design's
data, the other calls and the end (`JointTest.Ends`) are those of lean/JointTest/Statement/Core.lean, the base below, and so is the bound: turns and audits add no term.

**Model.** That of the base: a random oracle, a uniform matrix apart from its seed, one dealt key, static corruption, a classical adversary,
and a win on a message on which no attempt was steered. Calls of the hash are counted and running time is not, so the claims have content
only for a design whose functions and draws are cheap. No claim here says that a released sum gives a valid signature. -/
noncomputable section
namespace Pingo.Robust
open Common Common.KeyOnly Function Classical JointTest JointTest.Test
open Finset hiding image
open scoped ENNReal

/-- `X^a y`, on both parts. -/
def turned (a : ZMod 512) (y : Pair) : Pair := (rot a y.1, rot a y.2)
/-- `X^(-a) c`, the challenge that a signer with the exponent `a` reads. -/
def back (a : ZMod 512) (c : Chal) : Chal := rot (n := 1) (-a) c
/-- The turn of cells. It moves places, and where the sign changes it maps `x` to `1023 - x`. -/
def turnCells (a : ZMod 512) (x : Pad 10) : Pad 10 := fun i => rot a x i + if rot a (1 : Vec 6 ℤ) i = -1 then 1023 else 0

variable (T : Test)
/-- The exponents of the members of each team. -/
abbrev Turn := T.Team → T.Member → ZMod 512
/-- A call on one attempt: one of the base, or the audit of a signer's nonce. -/
abbrev Act := T.Act ⊕ T.Member × T.Twist
abbrev Reply : Act T → Type := Two Act.Reply fun _ => Option Pair
variable {T} (a : Turn T)
def refuse : (x : Act T) → Reply T x | .inl x => x.refuse | .inr _ => none
def isRelease : Act T → Bool | .inl x => x.isRelease | .inr _ => false
/-- The rules on calls, where `out` holds the audited signers. A signer is audited or shows an image, never both, and only a signer with an
image can score. A release asks that each signer scored at the pick turned back. -/
def Allows (z : T.Seen) (out : Set T.Member) : Act T → Prop
  | .inl (.draw i tw) => z.Allows (.draw i tw) ∧ i ∉ out
  | .inl (.last i tw msg shift) => z.Allows (.last i tw msg shift) ∧ i ∉ out
  | .inl (.release π) => ¬ z.released ∧ ∃ e ω c v, z.tossed = some (e, ω) ∧ z.closed = some (some c, True) ∧
      (∀ i ∈ T.crew z.team, z.scored i = some (back (a z.team i) c)) ∧ z.shown = some v ∧ T.passes z.team e ω c v π
  | .inl x => z.Allows x
  | .inr (i, _) => i ∈ T.crew z.team ∧ z.images i = none ∧ i ∉ out

/-! ## The game -/
/-- One allowed call on a started attempt. -/
def act (κ : T.Known) (k : Key) : (x : Act T) → T.Slot → Prog (Ask (T.Latent × Pair)) Ask.Ans (Reply T x × T.Slot)
  | .inl (.last i tw msg shift), z => do
    let sum (d : T.Latent × Pair) := turnCells (a z.team i) (cells (image k.1.2 d.2)) + shift
    match ← call (R := Ask.Ans) (Ask.attempt msg ((T.draw κ k z.team i tw).map fun d => (List.ofFn (T.rules.high k.pub (sum d)), d))) with
    | none => pure (none, z)
    | some (o, d) => do
      let c ← challenges (fun ct => call (R := Ask.Ans) (Ask.ball ct)) fun j => (o[j.val]?.map (·.2)).getD 0
      pure (some (image k.1.2 d.2), { z.opened k.1.2 i tw d with
        closed := some ((T.rules.pick k.pub (sum d) c).map c, z.Others i (z.images · ≠ none)) })
  | .inl (.release _), z => pure (some (∑ j ∈ T.crew z.team, turned (a z.team j) ((z.drawn j).elim 0 (·.2.2)) +
      shifted ((z.closed.bind (·.1)).getD 0) k.2), { z with released := True })
  | .inl x, z => T.act κ k x z
  | .inr (i, tw), z => (fun d => (some d.2, z)) <$> sample (T.draw κ k z.team i tw)

/-! ## The simulator -/
variable (T) in
/-- The distribution of an audited nonce: the discrete Gaussian around zero, given that the image has no coefficient `q - 1`. -/
def audited (A : Mat) : PMF Pair := given (around T.dev 0) (Inside <| image A ·)
/-- One round of the pick loop. It draws the summed response, solves for the turned image of signer `i` and turns it back. -/
def round (o : T.Open) (k : Public) (z : T.Seen) (i : T.Member) (shift : Pad 10) (p : Seed × Chal) :
    OnBall (Option (Vec 6 Fq × (Fin 64 → Out) × Pair)) := do
  let h : ℝ := √(#(T.crew z.team))
  let j ← sample (Common.unif (Fin 64)); let s ← sample (around (h * T.dev.1, h * T.dev.2) (-shifted p.2 (T.off o z.team)))
  let w := rot (-a z.team i) (image k.1.2 s - scale p.2 k.2 - ∑ l ∈ T.crew z.team, rot (a z.team l) ((z.images l).getD 0))
  let y ← sample (Common.unif (Fin 64 → Out))
  let y := update y j fun i => if h : i.val < 48 then p.1 ⟨i, h⟩ else y j i
  let c ← challenges call y
  pure (if Inside w ∧ T.rules.pick k (turnCells (a z.team i) (cells w) + shift) c = some j then some (w, y, s) else none)
/-- One allowed call on a started attempt, with at most `L` rounds of the loop. It reads `t` and no secret. -/
def fake (o : T.Open) (L : ℕ) (k : Public) : (x : Act T) → T.Plan → OnBall ((Reply T x × Writes) × T.Plan)
  | .inl (.last i _ msg shift), z => do
    let p := z.ahead.bind (·.pick); let y := z.ahead.elim 0 (·.values)
    let kept ← p.elim (pure none) fun p => firstSome (round a o k z.toSeen i shift p) L
    let (w, y, s) ← kept.elim ((·, y, 0) <$> sample inside) pure
    pure ((some w, [(msg, List.ofFn fun j => (T.rules.high k (turnCells (a z.team i) (cells w) + shift) j, y j))]),
      { z with images := update z.images i (some w), closed := some (p.map (·.2), z.Others i (z.images · ≠ none)), sum := s })
  | .inl x, z => T.fake o L k x z
  | .inr _, z => (fun y => ((some y, []), z)) <$> sample (audited T k.1.2)

/-! ## Many attempts under one key -/
variable (T) in
/-- The adversary asks for the public key, or makes a call on an attempt. -/
abbrev Call := Unit ⊕ ℕ × Act T
variable (T) in
abbrev Answer : Call T → Type := Two (fun _ => Public) fun x => Reply T x.2
variable (T) in
/-- The started attempts with their audited signers, and the number of releases. -/
abbrev Slots (σ : Type) := (ℕ → Option (σ × Set T.Member)) × ℕ
/-- The audited signers after an allowed call. -/
def mark (out : Set T.Member) : Act T → Set T.Member | .inl _ => out | .inr x => insert x.1 out
/-- Runs a call on the attempt that it names, if the counts and rules allow it. -/
def route {σ Q : Type} {R : Q → Type} {F : Type → Type} (N : Counts) (seen : σ → T.Seen) (new : T.Team → σ)
    (no : (x : Act T) → F (Reply T x)) (run : (x : Act T) → σ → Prog Q R (F (Reply T x) × σ)) (n : ℕ) (x : Act T)
    (s : Slots T σ) : Prog Q R (F (Reply T x) × Slots T σ) :=
  match s.1 n, x with
  | none, .inl (.start A) => pure (no _, if n < N.a then update s.1 n (some (new A, ∅)) else s.1, s.2)
  | none, _ => pure (no _, s)
  | some z, x => if Allows a (seen z.1) z.2 x ∧ (isRelease x → s.2 < N.s) then
      (fun r => (r.1, update s.1 n (some (r.2, mark z.2 x)), s.2 + (isRelease x).toNat)) <$> run x z.1
    else pure (no _, s)
def simulator (o : T.Open) (N : Counts) (k : Public) : (x : Call T) → Slots T T.Plan → OnBall ((Answer T x × Writes) × Slots T T.Plan)
  | .inl _, s => pure ((k, []), s)
  | .inr x, s => route a (F := (· × Writes)) N (·.toSeen) (fun A => { team := A }) (fun x => (refuse x, [])) (fake a o N.L k) x.1 x.2 s
/-- The game for the dealer's data `κ` and a key drawn from `key`, beside the simulator for the open values `o`. -/
abbrev signer (κ : T.Known) (o : T.Open) (N : Counts) (key : PMF Key) : Signer where
  Call := Call T
  Reply := Answer T
  State := Slots T T.Slot
  Side := T.Latent × Pair
  Sim := Slots T T.Plan
  key := key
  start := (fun _ => none, 0)
  step k x s := match x with
    | .inl _ => pure (k.pub, s)
    | .inr x => route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) x.1 x.2 s
  valid _ := True
  simStart := (fun _ => none, 0)
  sim := simulator a o N
variable (T) in
/-- The adversary gets the open values, and calls the hash and the game. -/
abbrev Player := T.Open → Prog (Bytes ⊕ Call T) (Two (fun _ => Out) (Answer T)) (Bytes × Sig)
/-- The chance of a valid signature on a message on which no attempt was steered. -/
def forgery (N : Counts) (deal : PMF (T.Known × Pair)) (A : Player T) : ℝ := Pr do
  let u ← sample (Common.unif (Rho × Mat)); let d ← sample deal; let k : Key := (u, d.2)
  let ((msg, s), _, l) ← (A (T.seen d.1)).serve (hostAll (signer a d.1 (T.seen d.1) N (pure k)) ⟨N.a, 64, 0⟩ k) ((fun _ => none, 0), [])
  pure ((← accepts call 55 k.pub.pk msg s) ∧ msg ∉ l)
/-- The simulator alone, as a signer whose own steps refuse. -/
abbrev bare (o : T.Open) (N : Counts) : Signer where
  Call := Call T
  Reply := Answer T
  State := Unit
  Side := Unit
  Sim := Slots T T.Plan
  key := pure 0
  start := ()
  step k x s := match x with | .inl _ => pure (k.pub, s) | .inr x => pure (refuse x.2, s)
  valid _ := True
  simStart := (fun _ => none, 0)
  sim := simulator a o N
/-- The key-only forger. It runs the adversary once beside the simulator, and reads the open values alone. -/
def forger (N : Counts) (A : Player T) (o : T.Open) (k : Public) : P (Bytes × Sig) := toNma (bare a o N) (A o) k

/-! ## The premises and the claims -/
variable (T) in
/-- `𝒬` with a challenge for each signer. -/
def onCosets (κ : T.Known) (k : Key) (A : T.Team) (c : T.crew A → Chal) (w : T.crew A → Vec 6 Fq) : PMF (T.crew A → Pair) :=
  indep fun i => given (around T.dev (-shifted (c i) (T.rest κ k.2 A i))) (image k.1.2 · = w i)
variable (T) in
/-- The premises of the base, and two more. None names a turn. -/
structure Meets (good : T.Known → Key → Prop) (n : Figures) : Prop extends T.Meets good n where
  /-- The premise on releases, at a challenge for each signer. -/
  apart : ∀ κ k, good κ k → ∀ A tw c, (∀ i, Fit (c i)) → ∃ Ξ : (T.crew A → Pair) → ℤ → ℝ≥0∞,
    (∀ w v, mean (onCosets T κ k A c w) (Ξ · v ^ n.α) ≤ .ofReal n.M) ∧ ∀ y v, let w i := image k.1.2 (y i)
      T.joint κ k A tw c (y, v, true) ≤
        .ofReal n.k ^ #(T.crew A) * (∏ i, inside (w i)) * T.top A v * onCosets T κ k A c w y * Ξ y v
  /-- Lemma A: a nonce with no score has at most `k` times the masses of a distribution that reads no key. -/
  audit : ∀ κ k, good κ k → ∀ A, ∀ i ∈ T.crew A, ∀ tw, RatioLe (.ofReal n.k) ((T.draw κ k A i tw).map (·.2)) (audited T k.1.2)
/-- The adversary makes at most `q` calls of the hash and `m` calls of the game. -/
def Player.Calls (A : Player T) (q m : ℕ) : Prop := ∀ o, Law.Calls Sum.isLeft (A o) q ∧ Law.Calls Sum.isRight (A o) m
/-- The bound of `JointTest.Forges` apart from bad matrices and keys, for the chance `x` of key-only forgery. -/
def bound (n : Figures) (N : Counts) (q m : ℕ) (R x : ℝ) : ℝ := freshTerm n N q m + N.a * n.k ^ n.h * n.tail +
  (n.Z * n.k ^ n.h) ^ N.a * n.M ^ (N.s / n.α) *
    (loopFactor n N.L ^ N.a * R * (x + (q + 2 ^ 8 * (N.L + 2) * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)

/-- **A turn keeps what the proof reads.** It is a bijection on cells, a challenge that is turned back stays admissible and times `X^a` gives the
challenge, and the centre `8184 x + 4092` of a turned cell lies within one of the turned centre. -/
def Turns : Prop := ∀ a : ZMod 512, Bijective (turnCells a) ∧ (∀ c, Fit c → Fit (back a c)) ∧
  (∀ c (x : Pair), turned a (shifted (back a c) x) = shifted c x) ∧
  ∀ x i, rot a (summed 1 x) i - summed 1 (turnCells a x) i ∈ ({0, 1} : Set Fq)

/-- **Forgery reduces to key-only forgery, with the bound of `JointTest.Forges`.** The dealer deals until the key passes a check, which one deal does with
chance `1/R`. The key-only term is for one deal with no check. -/
def Forges : Prop := ∀ (T : Test) (a : Turn T) (good : T.Known → Key → Prop) (n : Figures) (N : Counts) (deal : PMF (T.Known × Pair))
  (pass : T.Known × Pair → Prop) (R : ℝ) (A : Player T) (q m : ℕ), Meets T good n → 0 < N.L →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → A.Calls q m →
  forgery a N (given deal pass) A ≤ spoilt (given deal pass) good +
    bound n N q m R (keyOnly (deal.map fun d => (T.seen d.1, d.2)) (forger a N A))

/-- **The forger's calls of the hash** are counted as in the base. -/
def ForgerCalls : Prop := ∀ (T : Test) (a : Turn T) (N : Counts) (A : Player T) (q m : ℕ), A.Calls q m →
  ∀ o k, Law.Calls (fun _ => true) (forger a N A o k) (q + (64 * (N.L + 1) + 2) * N.a)

end Pingo.Robust
