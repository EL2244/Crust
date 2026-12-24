import Common.Hops.Game
import Common.Laws
import MoulinMajority.Lines.Model.Functions
/-! # The ideal signer

It holds keys and attempts, and answers the calls that the simulators make: the moves of key generation and the steps
of signing. Its oracles are H, ExpandA and the rows of the conversion check.

A key keeps one parameter set for its life, where the specification lets each block name one; majority and helped
Moulin use the small set throughout, and `Moulin/IdealSigner/Statement` states the form with a set for each block. It
stands for one honest party, and rounding once for several parties is stated in `MoulinMajority/Model/IdealSigner`. Limits of
this form. A win is a forgery on a new μ, so no term for two messages with one μ stands here, and a commitment spends
its μ also if the attempt is never released. The caller names the other parties' shares of all four nonces when a
block starts. The dithers come from the table sampler. The wide masks are exact Gaussians, and the protocols pay for their sampler apart. H, ExpandA
and the hash of the weights are independent oracles, signatures are decoded, and SampleInBall reads at most 256 bytes. -/
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Common (Game)

/-- The random oracles: H, ExpandA and the hash for the tie weights. -/
inductive Ora | h (y : Bytes) | a (rho : Key) | tie (rid : Dig) (ω : Omega)
/-- The answers: 256 bytes of `H`, a matrix, or the rows of weights. -/
abbrev Ora.Ans : Ora → Type | h _ => Out | a _ => Mat | tie .. => Weights
/-- Each oracle answers uniformly. -/
def Ora.law : (z : Ora) → PMF z.Ans | h _ => unif _ | a _ => unif _ | tie .. => unif _
/-- Code on the three oracles. -/
abbrev X := Prog Ora Ora.Ans
/-- Caps on keys and, for each key, on resharings, blocks and attempts. -/
structure Caps where (keys resharings blocks opens : ℕ)

/-- The calls on attempts: a new block of four nonces, the commitment of an attempt, its test value and its release. -/
inductive Use
  | draw (no : ℕ) | block (no : ℕ) (a : Slot → Both Fp) | commit (no : ℕ) (i : Slot) (m : Bytes) (aw : Fin 768 → Fp) (sh : Digits)
  | test (no : ℕ) (i : Slot) (c : Chal) | release (no : ℕ) (i : Slot)
/-- What each call on attempts gives. -/
abbrev Use.Value : Use → Type
  | draw _ => Kit.Pub | block .. => Slot → Pair | commit .. => Vec 6 Fq | test .. => Fp | release .. => Option (Vec 5 Fq)
/-- How far an attempt has come. -/
inductive Stage
  | made | opened (mu : Bytes) (w : Vec 6 Fq) (pick : Option Pick)
  | gated (mu : Bytes) (w : Vec 6 Fq) (pick : Option Pick) (c : Chal) (gv : Fp) | done
/-- An attempt: nonce, noise, mask, offset, residue, rounded nonce and stage. -/
structure Attempt where (x : Pair) (gn : ℕ) (gr : Fp) (a : Both Fp) (e y : Pair) (stage : Stage)
/-- Blocks under their numbers, and the μ of each spent attempt. -/
structure Attempts where (blocks : List (ℕ × (Slot → Attempt))) (mus : List Bytes) (drawn : List (ℕ × Kit.Pub))
/-- Attempt `i` of the block with the number `no`. -/
def Attempts.get (t : Attempts) (no : ℕ) (i : Slot) : Option Attempt := (t.blocks.lookup no).map (· i)
/-- Replaces that attempt. -/
def Attempts.put (t : Attempts) (no : ℕ) (i : Slot) (τ : Attempt) : Attempts :=
  { t with blocks := t.blocks.map fun b => if b.1 = no then (no, update b.2 i τ) else b }
variable (C : Caps) {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The calls on attempts under a key s with the public key pk. -/
def use (r : Row) (s : Pair) (pk : PK) : (u : Use) → Attempts → Prog Q R (Option (u.Value × Attempts))
  | .draw no, t => if t.drawn.lookup no = none ∧ t.drawn.length < C.blocks then
      (fun p => some (p, { t with drawn := t.drawn ++ [(no, p)] })) <$> sample (unif Kit.Pub)
    else pure none
  | .block no a, t => match t.drawn.lookup no with
    | some p => if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then do
      let (b, u) ← sample (unif (Kit.Sec × (Slot → Coin × Fp))); let d ← sample (each Kit.m fun _ => dither r)
      let τ (i : Slot) : Attempt := let x := Kit.src.nonce p b i; let e := residue r (modP x - a i) (d i)
        ⟨x, (u i).1.gn, (u i).2, a i, e, d i + e, .made⟩
      pure (some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }))
      else pure none
    | none => pure none
  | .commit no i m aw sh, t => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let w := Common.image pk.A τ.y; let mu ← digest hash pk m; let p ← pickOffset r hash pk.A mu (digits w aw sh)
        pure (some (w, { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus }))
      else pure none
    | _ => pure none
  | .test no i c, t => pure <| match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } => let gv : Fp := logRatio r τ.x s c + τ.gn + τ.gr
      some (gv, t.put no i { τ with stage := .gated mu w p c gv })
    | _ => none
  | .release no i, t => pure <| match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c gv, .. } => if p.c = c then
        some (if Accepts r gv τ.gr then some (modq (τ.y.1 + scale c s.1)) else none, t.put no i { τ with stage := .done })
      else none
    | _ => none

inductive Step | mask (run : ℕ) (rid : Dig) | seed (run : ℕ) | sums (run : ℕ) | publish | use (u : Use)
abbrev Step.Value : Step → Type
  | mask .. => Vec 5 ℤ | seed _ => Omega | sums _ => Fin 21 → ℤ | publish => (Bool × Bool) × Vec 6 Fp | use u => u.Value
/-- What one share conversion has shown so far. -/
structure Run where (rid : Dig) (D : Vec 5 ℤ) (ω : Option Omega) (Xi : Option (Fin 21 → ℤ))
/-- A key with what has opened of it and its attempts. -/
structure KeyState where
  (cls : Class) (s : Pair) (runs : List (ℕ × Run)) (shown : Option (Quotient × Vec 6 Fp)) (live : Option (PK × Vec 6 Fq))
  (tries : Attempts)
/-- Replaces the record of the share conversion `j`. -/
def KeyState.put (k : KeyState) (j : ℕ) (x : Run) : KeyState := { k with runs := k.runs.map fun b => if b.1 = j then (j, x) else b }
def step : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .mask j rid, k => if k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome) then do
      let D := k.s.1 - (← sample (each _ fun _ => gauss sW))
      pure (some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] }))
    else pure none
  | .seed j, k => match k.runs.lookup j with
    | some x@{ ω := none, .. } => (fun ω => some (ω, k.put j { x with ω := ω })) <$> sample (unif Omega)
    | _ => pure none
  | .sums j, k => match k.runs.lookup j with
    | some x@{ ω := some ω, Xi := none, .. } => do
      let Xi := weigh (← call (Ora.tie x.rid ω)) k.s.1 + (← sample (each _ fun _ => gauss sW))
      pure (some (Xi, k.put j { x with Xi := Xi }))
    | _ => pure none
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, none => do
      let A ← call (Ora.a (rhoOf ω)); let qm ← sample (unif Quotient)
      let Tz := opened A k.s qm; let b := bits k.cls.row k.s
      pure (some ((b, Tz), { k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none }))
    | _, _ => pure none
  | .use u, k => match k.live with
    | some (pk, _) => Option.map (fun r => (r.1, { k with tries := r.2 })) <$>
        use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries
    | none => pure none

inductive Call | ora (z : Ora) | key (cls : Class) | under (κ : ℕ) (x : Step)
abbrev Call.Reply : Call → Type | ora z => z.Ans | key _ => Option ℕ | under _ x => Option x.Value
def Call.isOra : Call → Bool | ora _ => true | _ => false
def answer (code : (x : Step) → KeyState → X (Option (x.Value × KeyState))) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .ora z, l => (·, l) <$> call z
  | .key cls, l => if l.length < C.keys then
      (fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], [], []⟩⟩])) <$> sample keyLaw
    else pure (none, l)
  | .under κ x, l => match l[κ]? with
    | some k => (fun | some r => (some r.1, l.set κ r.2) | none => (none, l)) <$> code x k
    | none => pure (none, l)
/-- A message with a decoded signature under a key, and guesses of keys. -/
structure Output where (forgery : Option (ℕ × Bytes × Sig)) (guesses : List (ℕ × Pair))
/-- The ML-DSA verifier accepts, and no attempt was spent on this μ. -/
def forges (pk : PK) (mus : List Bytes) (m : Bytes) (σ : Sig) : Prog Q R Bool := do
  let ok ← verify hash pk m σ; let mu ← digest hash pk m; pure (decide (ok ∧ mu ∉ mus))
/-- s is in range and A s1 + s2 = t. -/
def Finds (A : Mat) (T : Vec 6 Fq) (s : Pair) : Prop := InRange s ∧ Common.image A s = T
/-- The caller wins by a forgery under a live key, or by finding such a key. -/
def verdict (o : Output) (l : List KeyState) : X Bool := do
  let forged ← match o.forgery with
    | some (κ, m, σ) => match l[κ]? with
      | some { live := some (pk, _), tries := t, .. } => forges (fun y => call (Ora.h y)) pk t.mus m σ
      | _ => pure false
    | none => pure false
  pure (forged || decide (∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2))
def signs : Game Unit Call.Reply Output := .on Ora.law (pure ((), [])) (answer C (step C)) verdict
abbrev Caller := Unit → Prog Call Call.Reply Output
end Moulin.Proof.Lines.Box
