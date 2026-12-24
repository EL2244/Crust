import Moulin.Model.IdealSigner
/-! # The ideal signer

The proof's ideal functionality holds the key s and draws nonces, noise, masks and exact Gaussian dithers. It stands
for the honest parties together. It reveals what key generation opens and the rounding residues, and it answers three
calls for each attempt: its part of w, the test value v on a challenge of the caller's choice, and, on the chosen
challenge alone, the accept bit with its part of z. The caller adds the rest of w and z. A call out of order or past a
cap is refused and changes nothing.

A key keeps one parameter set, the small one in each game that calls this signer. Limits of this form. A win is a
forgery on a new μ, so no term for two messages with one μ stands here, and a commitment spends its μ also if the
attempt is never released. The caller names the other parties' shares of all four nonces when a block starts. The wide
masks and dithers are exact Gaussians; the protocols pay for their samplers apart. H, ExpandA and the hash of the
weights are independent oracles, signatures are decoded, and SampleInBall reads at most 256 bytes. -/
open Common Moulin Moulin.Proof Moulin.Sampler
noncomputable section
namespace MoulinMajority.IdealSigner
open Classical Finset Function Shared.Games Common Moulin.Proof Moulin.Proof.Box
open Shared.Gauss (Chal Key)
open Common (Game)

/-- The calls on attempts. block makes four attempts, and the caller names the offset a of each nonce, so that the
functionality rounds the nonce less a. commit names the message and the caller's part W of w. -/
inductive Use
  | block (no : ℕ) (a : Fin 4 → Both Fp) | commit (no : ℕ) (i : Fin 4) (m : Bytes) (W : Vec 6 Fq)
  | test (no : ℕ) (i : Fin 4) (c : Chal) | release (no : ℕ) (i : Fin 4)
/-- The replies: the rounding residues, the functionality's part of w, the test value, and its part of z if the attempt is
accepted. -/
abbrev Use.Value : Use → Type
  | block .. => Fin 4 → Pair | commit .. => Vec 6 Fq | test .. => Fp | release .. => Option (Vec 5 Fq)
/-- The standard deviation of a sampler. -/
def dev (d : ℕ × ℕ) : ℝ := spread 13.2 (weights d.1 d.2)
/-- Exact discrete Gaussians of the deviations a and b for the two parts. -/
def normal (a b : ℝ) : PMF Pair := do pure (← each _ fun _ => gauss a, ← each _ fun _ => gauss b)
variable (C : Caps) {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The answers to calls on attempts, under a key s with the parameters r and the public key pk. -/
def use (r : Row) (s : Pair) (pk : PK) : (u : Use) → Attempts → Prog Q R (Option (u.Value × Attempts))
  | .block no a, t => if t.blocks.lookup no = none ∧ t.blocks.length < C.blocks then do
      let (b, u) ← sample (unif (Block × (Fin 4 → Coin × Fp))); let d ← sample (each 4 fun _ => normal (dev r.d1) (dev r.d2))
      let τ (i : Fin 4) : Attempt := let x := Proof.slice b.nonce i; let e := residue r (modP x - a i) (d i)
        ⟨x, (u i).1.gn, (u i).2, a i, e, d i + e, .made⟩
      pure (some (fun i => (τ i).e, { t with blocks := t.blocks ++ [(no, τ)] }))
    else pure none
  | .commit no i m W, t => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let w := Common.image pk.A τ.y; let mu ← digest hash pk m; let p ← pickOffset r hash pk.A mu (enc' 14 (w + W))
        pure (some (w, { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus }))
      else pure none
    | _ => pure none
  | .test no i c, t => pure <| match t.get no i with
    | some τ@{ stage := .opened mu w p, .. } => let testVal : Fp := logRatio r τ.x s c + τ.gn + τ.gr
      some (testVal, t.put no i { τ with stage := .gated mu w p c testVal })
    | _ => none
  | .release no i, t => pure <| match t.get no i with
    | some τ@{ stage := .gated _ _ (some p) c testVal, .. } => if p.c = c then
        some (if Accepts r testVal τ.gr then some (modq (τ.y.1 + scale c s.1)) else none, t.put no i { τ with stage := .done })
      else none
    | _ => none

/-- The calls under one key: s1 less wide masks, the value from which ρ comes, the masked tie sums, the public vector with
the bits of the key test, and a call on attempts. -/
inductive Step | mask (run : ℕ) (sid : Dig) | seed (run : ℕ) | sums (run : ℕ) | publish | use (u : Use)
/-- The replies under a key: the masked s1, the late seed, the masked sums, the two test bits with the masked image, or
the reply on an attempt. -/
abbrev Step.Value : Step → Type
  | mask .. => Vec 5 ℤ | seed _ => Omega | sums _ => Fin 21 → ℤ | publish => (Bool × Bool) × Vec 6 Fp | use u => u.Value
/-- The answers under one key. -/
def step : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .mask j sid, k => if k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome) then do
      let D := k.s.1 - (← sample (each _ fun _ => gauss sW))
      pure (some (D, { k with runs := k.runs ++ [(j, ⟨sid, D, none, none⟩)] }))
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
      let A ← call (Ora.a (rhoOf ω)); let qm ← sample (unif Proof.Quotient)
      let Tz := opened A k.s qm; let b := bits k.cls.row k.s
      pure (some ((b, Tz), { k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none }))
    | _, _ => pure none
  | .use u, k => match k.live with
    | some (pk, _) => Option.map (fun r => (r.1, { k with tries := r.2 })) <$>
        use C (fun y => call (Ora.h y)) k.cls.row k.s pk u k.tries
    | none => pure none

/-- The calls of the functionality: an oracle, a new key, or a step under the key of a given number. -/
inductive Call | ora (z : Ora) | key (cls : Proof.Class) | under (κ : ℕ) (x : Step)
/-- An oracle's answer, the number of a new key, or a reply under a key. A refused call gives none. -/
abbrev Call.Reply : Call → Type | ora z => z.Ans | key _ => Option ℕ | under _ x => Option x.Value
/-- The oracle calls. -/
def Call.isOra : Call → Bool | ora _ => true | _ => false
/-- The answers, for any code of a key's steps. A new key is drawn from the distribution of FIPS 204. -/
def answer (code : (x : Step) → KeyState → X (Option (x.Value × KeyState))) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .ora z, l => (·, l) <$> call z
  | .key cls, l => if l.length < C.keys then
      (fun s => (some l.length, l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩])) <$> sample keyLaw
    else pure (none, l)
  | .under κ x, l => match l[κ]? with
    | some k => (fun | some r => (some r.1, l.set κ r.2) | none => (none, l)) <$> code x k
    | none => pure (none, l)
/-- The game against the ideal signer. The caller wins with a valid signature on a μ that no attempt was spent on, or with
a key. -/
def idealGame : Game Unit Call.Reply Output := .on Ora.law (pure ((), [])) (answer C (step C)) verdict
/-- An adversary against the ideal signer. -/
abbrev Caller := Unit → Prog Call Call.Reply Output
end MoulinMajority.IdealSigner
