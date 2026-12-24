import Graupel.Witness.RunSpec
open Graupel.Control
/-! # Graupel: an honest network gives a signature

An honest coordinator runs the signers through all steps and combines their last messages. The first claim says that it
gets a signature which ML-DSA-65's verifier accepts with at least the chance that some attempt is lucky, less
ε + 2 ^ (-193), if all builds form the same ciphertexts, with the specification's products. An attempt is lucky if the
rejection test in the clear accepts on some streams that give its block, the
signers' noise adds up to less than the margins of decoding, and the response in the clear meets the verifier's bounds
on z and the hint and a bound of 228,000 on y2 + c s2 - c t0.

The claims here give no rate of signing. The first has content only if luck exceeds ε + 2 ^ (-193).
`Graupel/Statement/Delivery/Claim` bounds the rate from below, under a second hypothesis on how seldom the evaluator
refuses a block, for which no figure is known for the circuit. Here luck is positive in one example, whose blocks pass only if ρ = 0. These keys have chance
2 ^ (-256), which is the example's ε, so luck is at most 2 ^ (-256) and the first claim is trivial (Witness.Rare). One
part of luck, the rejection test on uniform residues, has a bound from below in this file.
Common.Threshold asks for a claim of the form Model.Reaches beside a claim of unforgeability, and none is stated. -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Common.Threshold Graupel.Control
variable {E : Evaluator} (F : Primitives E) (T N : ℕ)

/-! ## The coordinator -/
/-- The offsets of w in order of rank, the rounded w plus A times an offset, and its high part w1. -/
abbrev rankedOffset : Mat → Rounded → Fin 16 → Fin 8192 := bestOffset
abbrev highPart (A : Mat) (w : Rounded) (k : Fin 8192) : Vec 6 (ZMod 16) := roundedHigh (offsetPoint A w k)
/-- Offset k is X ^ (k mod 512) in the first component and X ^ (k / 512) in the second. -/
def offset (k : Fin 8192) : Vec 5 Fq := rot (k.val : ZMod 512) (Pi.single 0 1) + rot (k.val / 512 : ℕ) (Pi.single 256 1)
/-- The steps of pickChallenge, which also give the offset. -/
def pickOffset (A : Mat) (μ : Bytes) (w : Rounded) : Code E (Option (Fin 8192 × Pick)) := do
  let o ← each 16 fun j => shake (rankedPoints A μ w j)
  let c ← each 16 fun j => sampleInBall <$> shake (take 48 (o j))
  pure ((firstGood c).map fun j => (rankedOffset A w j, fun i => o j (i.castLE (by decide)), c j))
/-- What the coordinator holds after W2: for each live attempt the rounded w with its offset and challenge, and v'. -/
structure Record where (rid : Digest) (picks : ByAttempt (Rounded × Fin 8192 × Pick)) (values : ByAttempt (Fin P4))
/-- Preprocessing, W1 and W2. -/
def firstRounds (pk : PK) (t : Task) (I : Finset Attempt) (msg : Bytes) : Player F T N Record := do
  let run {β : Type} (p : Code E β) := asks F T N (p.via (primitives F fun _ => 0))
  let ((rid, x), r) ← requested F T N pk t I msg t.signers.toList
  let o ← run (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← run (digest shake pk msg)
  let c ← run (each 56 fun a => if a ∈ I then
    openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
        Option.map (w, ·) <$> pickOffset pk.A μ w
    else pure none)
  let r ← Control.round F T N 1 (.inr (.openers o)) t.signers.toList
  let sum (a : Attempt) : ValueShare := ∑ j, (sharesIn (r j) a).getD 0
  pure ⟨rid, c, fun a => (c a).map fun _ => Fin.ofNat P4 (((sum a).val + 2 ^ 7) / 2 ^ 8)⟩
/-- The bits of an unlock string that one place of the lock carries. -/
def symbolBits (signers : ℕ) : ℕ := if signers ≤ 8 then 4 else if signers ≤ 32 then 3 else 2
/-- Reads the unlock string of signer j from the sum of the lock shares. -/
def decodeString (S : Finset Party) (j : Party) (L : LockShare) : Key :=
  let v := symbolBits #S; let own := (255 + v) / v
  let symbol (i : ℕ) := ((L (.ofNat _ (#{k ∈ S | k < j} * own + i))).val + 2 ^ (10 - v)) % 2 ^ 11 / 2 ^ (11 - v)
  fun b => .ofNat _ ((∑ i ∈ range own, symbol i * 2 ^ (v * i)) / 256 ^ b.val)
/-- The hint for the response z: one bit where the high part of A z - c t1 2 ^ 13 differs from w1. -/
def hint (pk : PK) (c : Challenge) (w1 : Vec 6 (ZMod 16)) (z : Vec 5 Fq) : Vec 6 Bool := fun i =>
  useHint false ((pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i) ≠ w1 i
/-- Decodes the unlock strings, removes the masks from the sum of the shares of z, and makes the hint. -/
def combine (pk : PK) (S : Finset Party) (rid : Digest) (a : Attempt) (y : Rounded × Fin 8192 × Pick)
    (shares : Party → LockShare × ResponseShare) : Prog Oracle Oracle.Ans Sig := do
  let masks ← each 128 fun j => if j ∈ S then call (Oracle.zMask rid a j (decodeString S j (∑ i ∈ S, (shares i).1))) else pure 0
  let sum := ∑ j ∈ S, ((shares j).2 - masks j)
  let z : Vec 5 Fq := (fun i => ((((sum i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) + offset y.2.1
  pure ⟨List.ofFn y.2.2.1, z, hint pk y.2.2.2 (highPart pk.A y.1 y.2.1) z⟩
def responsesIn : Option Output → ByAttempt (LockShare × ResponseShare) | some (.responseShares y) => y | _ => fun _ => none
/-- W3, and one candidate signature for each live attempt. -/
def lastRound (pk : PK) (t : Task) (r : Record) : Player F T N (ByAttempt Sig) := do
  let y ← Control.round F T N 1 (.inr (.values r.values)) t.signers.toList
  asks F T N (each 56 fun a => (r.picks a).elim (pure none) fun c =>
    some <$> combine pk t.signers r.rid a c fun j => (responsesIn (y j) a).getD 0)
/-- Some candidate is a valid signature on the message. -/
def delivered (msg : Bytes) : Goal (scheme F T N) (ByAttempt Sig) := fun σ g =>
  (fun ok => ∃ a, ok a) <$> each 56 fun a => (σ a).elim (pure False) (accepts (fun x => call (Oracle.H x)) 55 g.log.pub.pk msg)
/-- The chance that the honest coordinator gets a valid signature, with the parties of C corrupt and silent. -/
def delivery (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ :=
  (model F T N).adv (.random Oracle.dist) C (delivered F T N msg) fun y =>
    firstRounds F T N y.1.pk t I msg >>= lastRound F T N y.1.pk t

/-! ## A lucky attempt -/
variable (E) in
/-- What smudge adds to the scaled share: the noise and the rounding. -/
def added (d : Noise) (m : ℕ) (x : ZQ) (u : NoiseBytes) : ℝ := smudge E d m x u - E.scaled d.bits m x / 2 ^ d.bits
/-- One attempt after W2: the keys, the signers with their secrets and kept values, the block's streams, the views of W2
and W3, the coordinator's values, and the lock's matrices. -/
structure Scene (E : Evaluator) where
  (κ : Keys) (S : Finset Party) (p : Party → Secrets) (kept : Party → Kept E) (α : Streams) (rid view view' : Digest)
  (a : Attempt) (w : Rounded) (k : Fin 8192) (c : Challenge) (v' : Fin P4) (B : Fin 5 → LockMatrix)
variable {F} (s : Scene E)
namespace Scene
def block : E.Block := E.eval s.κ.table s.α
variable (F)
def coins (j : Party) (u : Use) (view hash : Digest) : u.Coins :=
  F.prf ((s.p j).keys j) (.coins j (s.kept j).string u ⟨view, s.a, hash⟩)
/-- The rejection test in the clear accepts. -/
def Accepted : Prop :=
  let r := rejectionTest (generate (seedOf s.κ.sk) s.α) s.a.position s.c s.κ.s s.κ.Γ; r.2 (rangeOf r.1)
/-- The added values of all signers stay inside the margins for decoding v, the lock and z. hl is the digest LockHash of
step W3 (shareResponse in Protocol), on the common ciphertexts. A party with another build forms other values. -/
def Quiet : Prop :=
  let ctv := E.ctValue s.κ.table s.block s.a.position s.c; let ctz := s.κ.table.ctResponse s.c
  let ct (j : Fin 5) := s.κ.table.timesLockSecret j <|
    if j = 4 then E.ctReject s.κ.table s.block s.a.position (rangeOf s.v') else minusValue ctv s.v'
  let h := F.hash (.ciphertext ctv); let h' := F.hash (.ciphertext ctz)
  let hl := F.hash (.lock h fun j => F.hash (.half (ct j).2))
  |∑ j ∈ s.S, added E .flood (2 ^ 8 * P4) (coefficients (phaseShare (s.p j) s.S ctv) 0)
    (s.coins F j .valueNoise s.view h 0)| ≤ 2 ^ 7 - 1 ∧
  (∀ π : LockPlace, π.val < lockPlaces #s.S → |∑ j ∈ s.S, added E .lock (2 ^ 11) (lockValues (s.p j) s.S s.B ct π)
    (s.coins F j .lockNoise s.view' hl π)| ≤ 2 ^ (10 - symbolBits #s.S) - 1) ∧
  ∀ i : Fin (5 * 256), |∑ j ∈ s.S, added E .flood (2 ^ 8 * q) (coefficients (phaseShare (s.p j) s.S ctz) (i.castLE (by decide)))
    (s.coins F j .responseNoise s.view' h' i)| ≤ 2 ^ 7 - 1
/-- The second part of signer j's share of the nonce, as step B4 forms it. -/
def narrow (j : Party) : Vec 6 Fq := modq fun i => smudge E .narrow q
  (readNonce s.a.position (fun g => phaseShare (s.p j) s.S (E.ctNonce s.block g)) (i.natAdd _)) (s.coins F j .narrowNoise s.rid 0 i)
/-- For the nonce (y1, y2) that the signers share, z = y1 + c s1 + offset is short, y2 + c s2 - c t0 is short, and the
hint has at most 55 bits. -/
def Fits : Prop :=
  let pk := s.κ.table.pk; let z := ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) + offset s.k
  let t0 := s.κ.table.t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
  size (centred z) < 524288 - 196 ∧ size (centred (∑ j ∈ s.S, s.narrow F j + scale s.c (modq s.κ.s.2) - scale s.c t0)) ≤ 228000 ∧
    weight (hint pk s.c (highPart pk.A s.w s.k) z) ≤ 55
end Scene
variable (F)
/-- Attempt a is live at all signers after W2, and it is lucky for some streams that give its block. These need not be the
streams of the batch, unless blocks keep their streams (Delivery/Kept). -/
def lucky (κ : Keys) (t : Task) (r : Record) (g : Config (scheme F T N)) (a : Attempt) : Prog Oracle Oracle.Ans Prop :=
  match r.picks a, r.values a with
  | some (w, k, ctilde, c), some v' => do
    let B ← each 5 fun j => call (Oracle.lockMatrix r.rid a ctilde (lockTag j v'))
    pure (∃ kept α view, let state (j : Party) : State E := g.state j
      let s : Scene E := ⟨κ, t.signers, fun j => (state j).secrets, kept, α, r.rid, view, F.hash (.values view r.values), a, w, k, c, v', B⟩
      (∀ j ∈ t.signers, (kept j).block = s.block ∧
        ∃ live, (state j).run 1 = .told t r.rid view live ∧ live a = some (kept j, ctilde, c)) ∧
      s.Accepted ∧ s.Quiet F ∧ s.Fits F)
  | _, _ => pure False
/-- The chance that some attempt is lucky, in a run of the dealer and the coordinator up to W2. -/
def luck (C : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  let (r, g) ← (firstRounds F T N κ.table.pk t I msg).serve (model F T N).answer ⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩
  (fun ok => ∃ a, ok a) <$> each 56 (lucky F T N κ t r g)

/-! ## Claims -/
/-- A lucky run gives a valid signature, unless the evaluator is wrong for the key or the dealer's errors are long. The
claim is trivial whenever `luck` is at most ε + 2 ^ (-193), so by itself it gives no rate of signing.
`Graupel/Statement/Delivery/Claim` gives one. The claim asks that all builds form the same ciphertexts, with the
specification's products, since the pads on v and on the lock may not cancel between builds that differ. -/
def Delivers : Prop := Honestly fun E F T N C t I msg => ∀ ε, N ≤ 128 → 0 ≤ ε → E.Correct ε → E.Alike →
  luck F T N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ delivery F T N C t I msg
/-- For some evaluator that meets the hypothesis, and some hash and PRF, each honest run gives a valid signature with
positive chance. The example is degenerate: it runs on the key 0 and the matrix 0, with a constant hash and a PRF that
gives no pads and no noise, and its blocks pass only if ρ = 0. It shows that the steps fit together, and not that a
scheme which signs meets the hypothesis. -/
def Delivered : Prop := ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧
  ∀ T N C t I msg, #C < T → N ≤ 128 → T ≤ #t.signers → (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) → I.Nonempty → (∀ a ∈ I, t.Has a) →
    0 < luck F T N C t I msg ∧ 0 < delivery F T N C t I msg
/-- On uniform residues in place of the generator's, the rejection test accepts with chance 0.4 or more, for each key that
the dealer can draw and each good challenge. -/
def AcceptRate : Prop := ∀ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ c k, GoodChallenge c →
  ((unif Residues).map fun φ => let r := rejectionTest (fun j t π => stepMaps π (φ j t π)) k c s Γ; r.2 (rangeOf r.1)) false ≤
    .ofReal 0.6
/-- Control: if no block passes, no attempt is lucky, so the first claim then promises nothing. -/
def Idle : Prop := Honestly fun E F T N C t I msg => (∀ b, ¬ E.passes b) → luck F T N C t I msg = 0
def Claims : Prop := Delivers ∧ Delivered ∧ AcceptRate ∧ Idle
end Graupel.Live
