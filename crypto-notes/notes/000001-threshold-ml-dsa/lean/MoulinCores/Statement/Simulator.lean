import MoulinCores.Statement.Rules
import Common.Tools.GaussReject

/-! # Serac: what the steps show, and the simulator

The *blind* vault reads the key through `t` alone. It answers with uniform values, gives the verdict by a coin with the public chance
`p̄`, and draws a response on the coset that the opened values fix. It is the game after hop 7 of proofs/serac.md, with hop 4 put off until
after it. Nobody can draw on a coset
without a trapdoor, so the *simulator* draws the response first and reads `w₁` and `ψ'` off `A z - c t` (hop 8). It then sets the hash at
`μ ‖ w₁` when the attempt is settled. It draws at the rounding, where the proof there draws at the first call of Top. Both refuse each call
that the rules do not allow.

**What the reduction costs.** It runs the adversary once, with the code of the honest signers around it. Calls of the hash are
counted, and running time is not. The simulator draws exactly from uniform values, the table, discrete Gaussians, a coin with a real
chance and the profile's `coins`. So the claims have content only for a profile whose maps and `coins` are cheap. A call counts as long as
its lists: a request has `size` entries, which a signer tests in pairs, a nonce or kit has one piece for each seed, which each test sums, and a
move `δ` counts as long as its digits (the file on keys needs multiples of `2^-17` alone). -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The reply to a call that is not allowed. -/
def Ask.refuse : (x : Ask p) → x.Reply
  | key => none | nonce .. => 0 | kit .. | block .. | start .. | round .. => () | enter .. | low .. => 0 | spoilBlock _ => (0, default)
  | spoilDither _ => 0 | top .. | settle .. => 0 | mask .. => 0 | check .. => (False, none) | truth .. => False | verdict .. => none
/-- The known offset `o` of the summed centres, where `δ` sums the moves. -/
def Plan.offset (π : Plan p) (δ : Vec 5 ℝ) : Vec 5 ℝ := fun i => q * (∑ j ∈ π.honest, π.split.base j i).val / 2 ^ 17 + δ i
/-- `𝒬`: the table plus noise of covariance `h Σ` with no shift, around the offset. -/
def Plan.response (π : Plan p) (δ : Vec 5 ℝ) : PMF Pair := do
  let x ← table; let h := √(#π.honest : ℝ)
  indep₂ (fun i => gauss (h * p.dev.1) (stepSize p.k * x i + π.offset δ i)) fun _ => gauss (h * p.dev.2)
/-- The dither that `w₁`, `υ` and a low part in the window fix. -/
def ditherOf (w υ : High) (ψ : Vec 6 Fq) : Dither := fun i => w i - υ i + (ψ i).val

namespace Seen
variable (s : Seen p)
/-- The coin with the chance `p̄`. -/
def toss (a : Name) (v : View) : PMF Bool :=
  biased (.ofReal (passRate p.k ((s.covers (s.plan a).nonce).getD ⟨0, 0⟩) ((s.pools v.kit).getD 0) v.chal v.mask))
/-- The replies that read the record and the arcs `w₁` alone. Openings are uniform, and a verdict shows the response `z` on a pass. -/
def reply (k : Public) (arc : Name → High) (z : Name → View → PMF (Vec 5 Fq)) : (x : Ask p) → PMF x.Reply
  | .key => pure (some k)
  | .nonce .. => unif (Fin 256 → Short)
  | .kit .. | .block .. | .start .. | .round .. => pure ()
  | .enter .. => unif (Vec 6 Fq)
  | .spoilBlock b => do let ξ ← unif (Vec 6 Fq); pure (ξ, ← p.coins ((s.births b).getD default) ξ)
  | .spoilDither _ => unif Dither
  | .top a slots => pure (onSlots slots (arc a))
  | .settle a _ => pure (arc a)
  | .low _ slots _ => onSlots slots <$> unif (Vec 6 Fq)
  | .mask .. => unif Fp
  | .check a v => pure (v.Early (p := p) (arc a) (s.lows a),
      if ∀ i, p.Inside i (s.lows a i) then some (ditherOf (arc a) ((s.turn a).getD 0) (s.lows a)) else none)
  | .truth a v => pure (v.top = arc a ∧ v.low = s.lows a ∧ s.masks a = some (v.kit, v.chal, v.mask))
  | .verdict a v => do if ← s.toss a v then some <$> z a v else pure none
/-- The image `A z + z'` that a view fixes: `e + (ψ' - U')/16 + c t`. -/
def coset (t : Vec 6 Fq) (a : Name) (v : View) : Vec 6 Fq :=
  s.error a + (fun i => (v.low i - (ditherOf v.top ((s.turn a).getD 0) v.low).modq i) * 16⁻¹) + scale v.chal t
end Seen

variable (N : Counts)
/-- The true vault, with its record and the rules. -/
def ruled (key : Key) (x : Ask p) (s : Seen p × Vault p) : PMF (x.Reply × Seen p × Vault p) :=
  if s.1.Allows N x then (fun r => (r.1, s.1.note x r.1, r.2)) <$> Vault.answer key x s.2 else pure (x.refuse, s)
/-- The blind vault. It draws a uniform `w₁` at the rounding. -/
def blind (k : Public) (x : Ask p) (s : Seen p × (Name → High)) : PMF (x.Reply × Seen p × (Name → High)) :=
  if s.1.Allows N x then do
    let arc ← match x with | .round a .. => update s.2 a <$> unif High | _ => pure s.2
    let r ← s.1.reply k arc (fun a v => (modq ·.1) <$> given ((s.1.plan a).response (s.1.moves a)) (image k.1.2 · = s.1.coset k.2 a v)) x
    pure (r, s.1.note x r, arc)
  else pure (x.refuse, s)

/-- What the simulator fixes at the rounding of an attempt: the value of the hash, the challenge, `w₁`, `ψ'` and `z`. -/
structure Ahead where (value : Out := 0) (chal : Chal := 0) (arc : High := 0) (low : Vec 6 Fq := 0) (z : Vec 5 Fq := 0)
/-- The response first. Here `e` is the error of the attempt. -/
def ahead (k : Public) (π : Plan p) (δ : Vec 5 ℝ) (e : Vec 6 Fq) (υ : High) : Prog Seed (fun _ => Out) Ahead := do
  let o ← sample (unif Out); let c := sampleInBall (← call fun i => o (i.castLE (by norm_num)))
  let U ← sample (unif Dither); let Z ← sample (π.response δ)
  let ψ := 16 * (image k.1.2 Z - scale c k.2 - e) + Dither.modq U
  pure ⟨o, c, fun i => U i + υ i - (ψ i).val, ψ, modq Z.1⟩
/-- The simulator. An opening under the challenge that it drew shows `ψ'`, and a verdict is given under this challenge alone. -/
def simulate (k : Public) (x : Ask p) (s : Seen p × (Name → Ahead)) :
    Prog Seed (fun _ => Out) ((x.Reply × Writes) × Seen p × (Name → Ahead)) :=
  let plain := sample (s.1.reply k (fun a => (s.2 a).arc) (fun a _ => pure (s.2 a).z) x)
  let ends (w : Writes) (plans : Name → Ahead) (r : x.Reply) := ((r, w), s.1.note x r, plans)
  if s.1.Allows N x then match x, plain, ends with
    | .round a J υ _, _, ends => (fun h => ends [] (update s.2 a h) ()) <$> ahead k (s.1.plan a) (s.1.moves a) (s.1.error a - p.moved J) υ
    | .settle a msg, plain, ends => ends [(msg, [((s.2 a).arc, (s.2 a).value)])] s.2 <$> plain
    | .low a slots c, plain, ends => ends [] s.2 <$> if c = (s.2 a).chal then pure (onSlots slots (s.2 a).low) else plain
    | .verdict a v, plain, ends => if v.chal = (s.2 a).chal then ends [] s.2 <$> plain else pure ((none, []), s)
    | _, plain, ends => ends [] s.2 <$> plain
  else pure ((x.refuse, []), s)

variable (p) in
/-- The simulator alone, as a signer of `Common/KeyOnly` whose own steps refuse. -/
abbrev bare : Signer where
  Call := Ask p
  Reply := Ask.Reply
  State := Unit
  Side := Unit
  Sim := Seen p × (Name → Ahead)
  key := pure 0
  start := ()
  step _ x s := pure (x.refuse, s)
  valid _ := True
  simStart := ({}, fun _ => {})
  sim := simulate N
/-- The key-only forger. It runs the adversary once, with the honest signers around it, beside the simulator. -/
def forger (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) (k : Public) : P (Bytes × Sig) :=
  toNma (bare p N) (Prod.fst <$> around C N A) k

end MoulinCores
