import MoulinCores.Statement.Signers

/-! # Serac: honest parties sign

A bound on forgers also holds for a protocol that never signs. This file states that this one does. With no corrupt party, an honest
coordinator makes a key, one kit, one nonce and one attempt on new blocks, and relays true replies (`coordinate`). The signers then refuse
no step. If the key test, the filter, the window, the verdict and the format all pass on the true values, the run gives a signature that the
stock verifier accepts (`SignsWhen`). These tests can pass together (`Witness/SixTests`). No guard blocks the run: some end of it holds a valid
signature (`MaySign`). One point shows this, also under noise or points that would never sign in practice, so that claim does not tell a working
signer from a broken one. `Rate` does, at two rows.

The claims are for each fixed function in place of the hash, and for one fresh attempt. The file `Again` has attempts on carried items, and `Beside` has corrupt
signers that follow the steps.

The dither has one part here, so `R`, `υ` and `δ` are zero. In each row of Table 1 of proofs/serac.md it has several parts (section 3 of proofs/cores.md), which
add a carry to the error. With a ring top
their mean is several cells, and section 1 of proofs/cores.md takes it off `J`. `Profile.total` does not, and no claim covers such a run. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- `J` in an honest run: the sum of the cells of all terms plus `2^(r - 5) + T/2`, rounded to the nearest multiple of `2^(r - r₂)`. The specification takes
`⌊T/2⌋` and shifts the first signer's term by half a cell if `T` is odd and `r₂ = r`, or `T` is even and `r₂ < r`. The runs on this sum have no such shift. -/
def Profile.total (p : Profile) (d : List (Vec 6 Fq)) : Vec 6 ℕ := fun i =>
  let g := 2 ^ (p.r - p.r₂); let cells := (d.map fun x => (x i).val / ((q - 1) / 2 ^ p.r)).sum
  (2 * cells + 2 ^ (p.r - 4) + p.T + g) / (2 * g) * g % 2 ^ p.r
/-- Twice the bound on the error that the cells leave in `w`. -/
def Profile.cellError (p : Profile) : ℕ := (q - 1) / 2 ^ p.r * (p.T + 2 ^ (p.r - p.r₂)) + 3 * p.T + 2
/-- The signature, with a hint where `HighBits(A z - c t₁ 2^d)` differs from `w₁`. -/
def signature (k : Public) (ct : Bytes) (c : Chal) (w : High) (z : Vec 5 Fq) : Sig :=
  ⟨ct, z, fun i => highBits (k.1.2.app z - scale c (scaleUp (high k.2))) i ≠ w i⟩

variable (p) in
/-- The values that the honest run leaves open. The claims hold for all of them in which the units of the signers' points sum to 1 (`Runs`). -/
structure Choices where
  (crew : p.Crew) (cover : Pieces (Fin 256 → Short)) (pool : Pieces Fp) (points : Split p) (named : p.Named)

/-- The honest coordinator. Batch 0 makes the kit, batch 1 the nonce and batch 2 the attempt. It outputs a signature if Verify accepts it. -/
def coordinate (v : Choices p) (msg : Bytes) : Adversary p (Option Sig) := do
  let ask := fun x : Call p => call (R := Two (fun _ => Out) Call.Reply) (.inr x)
  let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
  let S := (p.signers v.crew).toList
  let all (n : ℕ) (x : p.Party → Act p) : Adversary p Unit := S.forM fun j => do let _ ← ask (.act n (x j))
  let batch (n : ℕ) (g : Program) : Adversary p Unit := do
    ask (.propose ⟨g, v.crew, 1, fun _ => (1, 0), fun _ _ => none⟩); all n .join
  let some k ← ask .key | pure none
  batch 0 .kits; let _ ← ask (.act 0 (.kit 0 v.pool)); all 0 (.pass · fun _ => v.points)
  batch 1 .nonces; let _ ← ask (.act 1 (.nonce 0 v.cover)); all 1 (.pass · fun _ => v.points)
  batch 2 .attempts
  (List.finRange p.slots).forM fun b => do let _ ← ask (.act 2 (.block 0 b v.named))
  let _ ← ask (.act 2 (.start 0))
  let d ← S.mapM fun j => (·.getD 0) <$> ask (.act 2 (.enter 0 j 0 0))
  let _ ← ask (.act 2 (.round 0 (p.total d) 0 v.named)); all 2 (.pass · fun _ => v.points)
  -- The last call of Top shows all of `w₁`.
  let w := (← S.mapM fun j => (·.getD 0) <$> ask (.act 2 (.top 0 j msg))).getLastD 0
  all 2 (.hear 0 · w)
  -- Each block shows at one call of its stage, and `D` at the last call of the last stage.
  (List.range (p.last + 1)).forM fun _ => do
    let r ← S.mapM fun j => (·.getD (0, none)) <$> ask (.act 2 (.open 0 j (0, 0)))
    all 2 (.tell 0 · (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))
  all 2 (.release 0)
  let some (some z) ← ask (.act 2 (.ask 0)) | pure none
  let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
  let σ := signature k ct c w z
  pure (if ← accepts hash 55 k.pk msg σ then some σ else none)

variable (H : Bytes → Out)
/-- The honest run under a key, with the function `H` as the hash. It gives the output, the book and the vault. -/
def honestRun (key : Key) (N : Counts) (v : Choices p) (msg : Bytes) : PMF ((Option Sig × Book p) × Vault p) :=
  fixed H ((around ∅ N (coordinate v msg)).serve (keeper key) {})
/-- `c~` under `H`. -/
def commitment (pk : PK) (msg : Bytes) (w : High) : Bytes := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w))
/-- The stock verifier accepts under `H`. -/
def Valid (pk : PK) (msg : Bytes) (σ : Sig) : Prop := accepts (fun x => (pure (H x) : P Out)) 55 pk msg σ = pure True

/-- **The error of the cells.** With the honest `J`, the error `e = ∑ d_j - Γ J` is `-γ₂` plus a small value. -/
def Cells : Prop := ∀ (p : Profile) (d : List (Vec 6 Fq)), p.OnGrid (p.total d) ∧ (5 ≤ p.r → p.r ≤ 13 → d.length = p.T →
  2 * size (centred (d.sum - p.moved (p.total d) + 261888)) ≤ p.cellError)

/-- **The format.** Let `w₁` and `ψ'` be the arc and the residue of `16 (A y + y' - c s₂ - e) + U'`. If `z` is short, the error
`e + γ₂ - y' + c t₀` stays under `γ₂` and at most 55 hints are set, the stock verifier accepts. -/
def Completes : Prop := ∀ (H : Bytes → Out) (key : Key) (msg : Bytes) (w : High) (y : Pair) (U : Dither) (e ψ : Vec 6 Fq),
  let ct := commitment H key.pub.pk msg w; let c := sampleInBall (H ct)
  let σ := signature key.pub ct c w (modq (y.1 + scale c key.2.1))
  ψ = 16 * (image key.1.2 y - scale c (modq key.2.2) - e) + U.modq → (∀ i, w i = U i - (ψ i).val) → size (centred σ.z) < 524288 - 196 →
  size (centred (e + 261888) - y.2 + scale c (low key.pub.2)) < 261888 → weight σ.h ≤ 55 → Valid H key.pub.pk msg σ

/-- The premises of a run: a profile in bounds, room for one attempt and one test, points whose units sum to 1, and a short key that passes its test.
The bases of the points are free here. Those of a true sharing sum to 0, which `Rate` asks. -/
def Runs (key : Key) (N : Counts) (v : Choices p) : Prop :=
  p.Ok ∧ 1 ≤ N.tries ∧ 1 ≤ N.tests ∧ ∑ j ∈ p.signers v.crew, v.points.unit j = 1 ∧ size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 ∧ KeyTest key.2.1

/-- **Honest parties sign.** At each end of a run the message is signed. If the tests pass on the values in the vault, the output is the
signature of these values, and the stock verifier accepts it. The bound on the error can be met only with small cells, as at `r = 11`. -/
def SignsWhen : Prop := ∀ (p : Profile) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p) (msg : Bytes), Runs key N v →
  5 ≤ p.r → p.r ≤ 13 → ∀ r ∈ (honestRun H key N v msg).support, let t := r.2.tries (2, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg ∈ r.1.2.signed ∧ (Admitted c → (∀ i, p.Inside i (r.2.low key (2, 0) c i)) →
      (r.2.kits (0, 0)).Passes p.k (r.2.masked key (2, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1.1 = some σ ∧ Valid H key.pub.pk msg σ)

/-- **No guard blocks the run.** If no window is empty and the challenge of the message at `w₁ = 0` is admitted, some end of the run holds a signature that
the stock verifier accepts. -/
def MaySign : Prop := ∀ (p : Profile) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p) (msg : Bytes), Runs key N v →
  (∀ i, ∃ x, p.Inside i x) → Admitted (sampleInBall (H (commitment H key.pub.pk msg 0))) →
  ∃ r ∈ (honestRun H key N v msg).support, ∃ σ, r.1.1 = some σ ∧ Valid H key.pub.pk msg σ ∧ msg ∈ r.1.2.signed

end MoulinCores
