import MoulinCores.Statement.Rate
import MoulinCores.Statement.Sampled

/-! # Serac: signing beside corrupt signers that follow the steps

The run of `coordinate` with a corrupt set `C` of at most `f` parties. The adversary plays the corrupt signers by the steps. Each has a noise and a
term, which enter through `R`, the cells of `J` and the response. Their points of the key and their parts of the openings are added by the ideal
steps. So the corrupt signers cooperate, and nothing is claimed for signers that deviate or stay away.

`SignsBeside` is `SignsWhen` for this run. `RateBeside` says that it signs at the rate of `Rate`, with exact noise and with noise from the chains. With
`C` empty this is the rate of the honest run under the sampler. Both claims are for one attempt on new items, with a dither of one part. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Function Classical
open Finset hiding image
variable {p : Profile}

/-- The steps of `coordinate` for the signers outside `C`, where `help` holds the noise and the term of each corrupt signer. -/
def drive (C : Finset p.Party) (v : Choices p) (help : List (Pair × Vec 6 Fq)) (msg : Bytes) : Adversary p (Option Sig) := do
  let ask := fun x : Call p => call (R := Two (fun _ => Out) Call.Reply) (.inr x)
  let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
  let S := (p.signers v.crew \ C).toList
  let all (n : ℕ) (x : p.Party → Act p) : Adversary p Unit := S.forM fun j => do let _ ← ask (.act n (x j))
  let batch (n : ℕ) (g : Program) : Adversary p Unit := do
    ask (.propose ⟨g, v.crew, 1, fun _ => (1, 0), fun _ _ => none⟩); all n .join
  let y := (help.map (·.1)).sum; let terms := help.map (·.2)
  let some k ← ask .key | pure none
  batch 0 .kits; let _ ← ask (.act 0 (.kit 0 v.pool)); all 0 (.pass · fun _ => v.points)
  batch 1 .nonces; let _ ← ask (.act 1 (.nonce 0 v.cover)); all 1 (.pass · fun _ => v.points)
  batch 2 .attempts
  (List.finRange p.slots).forM fun b => do let _ ← ask (.act 2 (.block 0 b v.named))
  let _ ← ask (.act 2 (.start 0))
  let d ← S.mapM fun j => (·.getD 0) <$> ask (.act 2 (.enter 0 j (image k.1.2 y - terms.sum) 0))
  let _ ← ask (.act 2 (.round 0 (p.total (terms ++ d)) 0 v.named)); all 2 (.pass · fun _ => v.points)
  let w := (← S.mapM fun j => (·.getD 0) <$> ask (.act 2 (.top 0 j msg))).getLastD 0
  all 2 (.hear 0 · w)
  (List.range (p.last + 1)).forM fun _ => do
    let r ← S.mapM fun j => (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0)))
    all 2 (.tell 0 · (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))
  all 2 (.release 0)
  let some (some z) ← ask (.act 2 (.ask 0)) | pure none
  let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
  let σ := signature k ct c w (z + modq y.1)
  pure (if ← accepts hash 55 k.pk msg σ then some σ else none)

/-- **Signing beside corrupt signers.** The claim `SignsWhen`, for all noises and terms of the corrupt signers. The tests read the sum `y` of all noises. -/
def SignsBeside : Prop := ∀ (p : Profile) (C : Finset p.Party) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p)
  (help : List (Pair × Vec 6 Fq)) (msg : Bytes), p.Ok → #C ≤ p.f → 1 ≤ N.tries → 1 ≤ N.tests → help.length = #(p.signers v.crew ∩ C) →
  ∑ j ∈ p.signers v.crew \ C, v.points.unit j = 1 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 → KeyTest key.2.1 → 5 ≤ p.r → p.r ≤ 13 →
  ∀ r ∈ (fixed H ((around C N (drive C v help msg)).serve (keeper key) {})).support, let t := r.2.tries (2, 0)
    let y := t.noise + (help.map (·.1)).sum
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (y.1 + scale c key.2.1))
    msg ∈ r.1.2.signed ∧ (Admitted c → (∀ i, p.Inside i (r.2.low key (2, 0) c i)) →
      (r.2.kits (0, 0)).Passes p.k (r.2.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - y.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1.1 = some σ ∧ Valid H key.pub.pk msg σ)

/-- Each corrupt signer draws its noise by `ν` at its point of the nonce, and its term is uniform, as under pads. -/
def follow (ν : Vec 5 Short → PMF Pair) (C : Finset p.Party) (v : Choices p) (msg : Bytes) : Adversary p (Option Sig) := do
  let help ← (p.signers v.crew ∩ C).toList.mapM fun j => do pure (← sample (ν (v.points.base j)), ← sample (unif (Vec 6 Fq)))
  drive C v help msg
/-- The run from key generation on gives a signature, where all signers draw their noise by `ν`. -/
def signsWith (ν : Vec 5 Short → PMF Pair) (C : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes) : P Prop := do
  let key ← sample (ideal Stock.key)
  let r ← (around C N (follow ν C v (msg key.pub))).serve
    (fun | .inl x, V => (·, V) <$> call x | .inr x, V => sample (Vault.sampled ν key x V)) {}
  pure (r.1.1 ≠ none)
/-- **The rate beside corrupt signers, and under the chains.** The points are those of a sharing among all signers, in which the points of `C` read
no secret. A sharing of degree `f` with named points at `C⁺` meets these premises at the signers (`Witness/JoinedPlay`). The scalars of parties
that do not sign are not read, and may be set to zero. -/
def RateBeside : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (v : Choices p) (msg : Public → Bytes) (ν : Vec 5 Short → PMF Pair),
  p.Ok → p.Priced → #C ≤ p.f → 1 ≤ N.tries → 1 ≤ N.tests → (∀ j ∈ C, v.points.unit j = 0) → ∑ j ∈ p.signers v.crew, v.points.unit j = 1 →
  ∑ j ∈ p.signers v.crew, v.points.base j = 0 → (ν = (p.noise · 0) ∨ ∃ d : Chains, d.Fit ∧ p.dev = d.dev ∧ ν = d.draw) →
  (p.T = 17 ∧ p.f = 8 ∧ p.k = 480 → 0.16 * keyShare * challengeShare - bits 20 ≤ Pr (signsWith ν C N v msg)) ∧
  (p.T = 13 ∧ p.f = 12 ∧ p.k = 320 → 0.1 * keyShare * challengeShare - bits 20 ≤ Pr (signsWith ν C N v msg))

end MoulinCores
