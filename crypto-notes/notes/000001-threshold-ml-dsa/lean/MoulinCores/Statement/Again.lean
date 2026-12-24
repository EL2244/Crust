import MoulinCores.Statement.Honest

/-! # Serac: a nonce and unspent blocks serve again

An attempt can end before Release in three ways: its challenge is not admitted, a stage misses its window, or the coordinator gives it up.
Its nonce and the blocks of the stages that did not open then pass on. Here an honest coordinator makes one attempt as in `coordinate`, has it
settled on a message `msg₀`, runs its first `opened` stages on true replies, and has all signers close it. A second batch names the same nonce,
the same blocks for the later stages and new blocks for the others. Its attempt runs on `msg` as in `coordinate`. The first attempt takes a
kit of its own, which is spent if its last stage opens.

The claim is for each fixed function in place of the hash, no corrupt party and a dither of one part. It carries no rate, and covers two
attempts. A third one, on blocks of several births, is not covered. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The honest coordinator with two attempts. Batches 0 and 3 make kits, batch 1 the nonce, and batches 2 and 4 the attempts. -/
def again (v : Choices p) (opened : ℕ) (msg₀ msg : Bytes) : Adversary p (Option Sig) := do
  let ask := fun x : Call p => call (R := Two (fun _ => Out) Call.Reply) (.inr x)
  let hash := fun x : Bytes => call (R := Two (fun _ => Out) (Call.Reply (p := p))) (.inl x)
  let S := (p.signers v.crew).toList
  let all (n : ℕ) (x : p.Party → Act p) : Adversary p Unit := S.forM fun j => do let _ ← ask (.act n (x j))
  let batch (n : ℕ) (g : Program) (carried : p.Slot → Option Name) : Adversary p Unit := do
    ask (.propose ⟨g, v.crew, 1, fun _ => (1, 0), fun _ => carried⟩); all n .join
  let kit (n : ℕ) : Adversary p Unit := do
    batch n .kits fun _ => none; let _ ← ask (.act n (.kit 0 v.pool)); all n (.pass · fun _ => v.points)
  let round (n : ℕ) (new : List p.Slot) : Adversary p Unit := do
    new.forM fun b => do let _ ← ask (.act n (.block 0 b v.named))
    let _ ← ask (.act n (.start 0))
    let d ← S.mapM fun j => (·.getD 0) <$> ask (.act n (.enter 0 j 0 0))
    let _ ← ask (.act n (.round 0 (p.total d) 0 v.named)); all n (.pass · fun _ => v.points)
  let stages (n : ℕ) (msg : Bytes) (count : ℕ) (κ : Name) : Adversary p High := do
    let w := (← S.mapM fun j => (·.getD 0) <$> ask (.act n (.top 0 j msg))).getLastD 0
    all n (.hear 0 · w)
    (List.range count).forM fun _ => do
      let r ← S.mapM fun j => (·.getD (0, none)) <$> ask (.act n (.open 0 j κ))
      all n (.tell 0 · (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))
    pure w
  let some k ← ask .key | pure none
  kit 0
  batch 1 .nonces fun _ => none; let _ ← ask (.act 1 (.nonce 0 v.cover)); all 1 (.pass · fun _ => v.points)
  batch 2 .attempts fun _ => none; round 2 (List.finRange p.slots)
  kit 3
  let _ ← stages 2 msg₀ opened (3, 0); all 2 (.close 0)
  batch 4 .attempts fun b => if opened ≤ p.stage b then some (2, 0) else none
  round 4 ((List.finRange p.slots).filter (p.stage · < opened))
  let w ← stages 4 msg (p.last + 1) (0, 0); all 4 (.release 0)
  let some (some z) ← ask (.act 4 (.ask 0)) | pure none
  let (ct, c) ← challengeOf hash (← digest hash k.pk msg) w
  let σ := signature k ct c w z
  pure (if ← accepts hash 55 k.pk msg σ then some σ else none)

/-- **Items serve again.** At each end of the run both messages are settled, and the second attempt names the nonce of the first and its blocks
of the later stages. If the tests of `SignsWhen` pass on the values of the second attempt, the output is their signature, and the stock verifier
accepts it. Under the premises of `MaySign` for both messages, some end holds a valid signature after a first attempt whose challenge was
admitted and whose low part missed the window at each place of its first `opened` stages. One point shows this. -/
def ServesAgain : Prop := ∀ (p : Profile) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p) (opened : ℕ) (msg₀ msg : Bytes),
  Runs key N v → 2 ≤ N.tries → let run := fixed H ((around ∅ N (again v opened msg₀ msg)).serve (keeper key) {})
  (∀ r ∈ run.support, let t₀ := r.2.tries (2, 0); let t := r.2.tries (4, 0)
    let ct := commitment H key.pub.pk msg t.arc; let c := sampleInBall (H ct)
    let σ := signature key.pub ct c t.arc (modq (t.noise.1 + scale c key.2.1))
    msg₀ ∈ r.1.2.signed ∧ msg ∈ r.1.2.signed ∧ t.plan.nonce = t₀.plan.nonce ∧ (∀ b, opened ≤ p.stage b → t.plan.born b = t₀.plan.born b) ∧
    (5 ≤ p.r → p.r ≤ 13 → Admitted c → (∀ i, p.Inside i (r.2.low key (4, 0) c i)) →
      (r.2.kits (0, 0)).Passes p.k (r.2.masked key (4, 0) { msg, chal := c, kit := (0, 0) }) → size (centred σ.z) < 524288 - 196 →
      2 * size (scale c (low key.pub.2) - t.noise.2) + p.cellError < 2 * 261888 → weight σ.h ≤ 55 →
      r.1.1 = some σ ∧ Valid H key.pub.pk msg σ)) ∧
  ((∀ i, ∃ x, p.Inside i x) → (∀ m ∈ [msg₀, msg], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) →
    ∃ r ∈ run.support, let c₀ := sampleInBall (H (commitment H key.pub.pk msg₀ (r.2.tries (2, 0)).arc))
      Admitted c₀ ∧ (∀ i, p.stage (p.slot i) < opened → ¬ p.Inside i (r.2.low key (2, 0) c₀ i)) ∧
      ∃ σ, r.1.1 = some σ ∧ Valid H key.pub.pk msg σ)

end MoulinCores
