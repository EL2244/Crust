import Graupel.Proof.Top.LivePlan
open Common
/-! # Graupel: the parts of the bounds on delivery

This file holds one hypothesis on the evaluator, the reduction to the PRF, and one attempt computed in the clear. -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
open Common (Game Layer Nothing)

/-! ## The hypothesis on the evaluator -/
/-- Uniform streams meet the test P with chance at least p. Over the dealer's keys and uniform streams, the chance is at
most η that the streams meet P and the evaluator refuses the block. -/
structure Passing (E : Evaluator) (P : Streams → Prop) (p η : ℝ) : Prop where
  (rate_nonneg : 0 ≤ p) (refusal_nonneg : 0 ≤ η)
  often : ENNReal.ofReal p ≤ (unif Streams).toOuterMeasure {α | P α}
  seldom : (keyGenDist.bind fun κ => (unif Streams).map (κ, ·)).toOuterMeasure
    {x | P x.2 ∧ ¬ E.passes (E.eval x.1.table x.2)} ≤ ENNReal.ofReal η

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The reduction to the PRF -/
/-- The PRF's answers for the coins that decide whether an attempt is lucky: the noise of the second part of the nonce
(step B4), of v (step W2), and of the lock and of z (step W3). -/
structure Got where
  (narrow : Use.Coins .narrowNoise) (value : Use.Coins .valueNoise) (lock : Use.Coins .lockNoise)
  (response : Use.Coins .responseNoise)
instance : Inhabited Got := ⟨⟨0, 0, 0, 0⟩⟩
/-- The primitives with these answers in place of the PRF's coins of the same uses. -/
def withCoins (got : Party → Got) : Primitives E where
  hash := F.hash
  prf k x := match x with
    | .coins j _ .narrowNoise _ => (got j).narrow
    | .coins j _ .valueNoise _ => (got j).value
    | .coins j _ .lockNoise _ => (got j).lock
    | .coins j _ .responseNoise _ => (got j).response
    | x => F.prf k x
/-- The digest LockHash that names the lock's coins in step W3 (shareResponse in Protocol), at attempt a, for the
challenge c and the reported value v'. -/
def lockHash (tb : Table) (b : E.Block) (a : Attempt) (c : Challenge) (v' : Fin P4) : Digest :=
  let ctv := E.ctValue tb b a.position c
  let ct (j : Fin 5) := tb.timesLockSecret j <|
    if j = 4 then E.ctReject tb b a.position (rangeOf v') else minusValue ctv v'
  F.hash (.lock (F.hash (.ciphertext ctv)) fun j => F.hash (.half (ct j).2))
abbrev Calls := PrfCall ⊕ Oracle
abbrev Calls.Ans : Calls → Type := Two PrfCall.Ans Oracle.Ans
/-- Asks the PRF, under the key of j with itself, for the four coins of attempt a at signer j, and then decides whether
attempt a is lucky, with these coins. -/
def probe (κ : Keys) (t : Task) (r : Record) (g : Config (scheme F T N)) (a : Attempt) : Prog Calls Calls.Ans Bool :=
  let ora (z : Oracle) : Prog Calls Calls.Ans z.Ans := call (Sum.inr z)
  match r.picks a with
  | some (_, _, _, c) => do
    let got ← each 128 fun j => match (g.state j).run 1 with
      | .told _ _ view live => match live a with
        | some (kept, _) => do
          let h := F.hash (.ciphertext (E.ctValue κ.table kept.block a.position c))
          let hl := lockHash F κ.table kept.block a c ((r.values a).getD 0)
          let h' := F.hash (.ciphertext (κ.table.ctResponse c))
          let view' := F.hash (.values view r.values)
          let ask (u : Use) (x : Context) : Prog Calls Calls.Ans u.Coins := call (Sum.inl (((j, j), PrfInput.coins j kept.string u x) : PrfCall))
          pure (some ⟨← ask .narrowNoise ⟨r.rid, a, 0⟩, ← ask .valueNoise ⟨view, a, h⟩, ← ask .lockNoise ⟨view', a, hl⟩,
            ← ask .responseNoise ⟨view', a, h'⟩⟩)
        | none => pure none
      | _ => pure none
    (fun ok => decide ok) <$>
      (lucky (withCoins F fun j => (got j).getD default) T N κ t r ⟨⟨g.log.pub, []⟩, g.state, g.shared⟩ a).via ora
  | none => pure false
/-- The state of party i that the dealer makes. -/
def seated (κ : Keys) (co : Fin (T - 1) → RQ) (K : Party × Party → Key) (i : Party) : State E :=
  ⟨dealt F T N κ co K i, fun _ => .idle, fun _ => none⟩
/-- The reduction deals the key itself and keeps the dealer's keys. It answers the calls of the PRF by honest parties
through the PRF's game, keeps the random oracles as its own, and ends with the probe of attempt a. The probe quantifies
over the streams of the attempt's block, so the claims run the reduction on an evaluator whose blocks keep them. As written, the
probe ends in a search over the kept values, the view and the streams. The parties' state fixes them, so a program can
read them there, and no claim writes that program out. -/
def toPrf (t : Task) (a : Attempt) : Layer (Given E) (Moves F T N) Record Unit PrfCall.Ans Bool :=
  let ora (z : Oracle) : Prog Calls Calls.Ans z.Ans := call (Sum.inr z)
  { σ := (Config (scheme F T N) × Unit) × Keys, Z := Oracle, V := Oracle.Ans, ν := Oracle.dist
    first _ := do
      let κ ← keyGen.via ora
      let co ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
      let state := seated F T N κ co K
      pure ((κ.table, fun i => if i ∈ C then some (state i) else none), (⟨⟨κ.table, C.toList.map .corrupt⟩, state, ()⟩, ()), κ)
    host x s := (fun y => (y.1, y.2, s.2)) <$> hosting F T N ora (fun p x u => (·, u) <$> match x with
      | .oracle z => ora z
      | .hash x => pure (F.hash x)
      | .prf j x => keyed F C (fun c => call (Sum.inl c)) p j x) x s.1
    last r s := probe F T N s.2 t r s.1.1 a }
/-- The advantage of the reduction to the PRF, which runs the honest coordinator once. -/
def advPrf (t : Task) (I : Finset Attempt) (msg : Bytes) (a : Attempt) : ℝ :=
  advantage (prf F) ((toPrf F T N C t a).run (fun y => firstRounds F T N y.1.pk t I msg) ())

/-! ## One attempt in the clear -/
/-- The first good challenge among 16, with its rank, drawn by SampleInBall from fresh hash values, as step W2 draws them. -/
def challengeDraw : PMF (Option (Fin 16 × Challenge)) :=
  (each 16 fun _ => (unif Out).map sampleInBall).map fun c => (firstGood c).map fun j => (j, c j)
/-- The signers' shares of the nonce after step B4, in the clear: the least signer holds the scaled nonce and the others
hold 0, and each rounds its share with its noise as smudge does. -/
def sharesClear (S : Finset Party) (x : Pair) (u : Party → Use.Coins .wideNoise) (u' : Party → Use.Coins .narrowNoise)
    (j : Party) : Pair :=
  let lead := IsLeast (S : Set Party) j
  (fun i => roundGrid Noise.wide.bits (if lead then _root_.round (2 ^ Noise.wide.bits * (scaledNonce x).1 i) else 0)
      (Noise.wide.value (u j i)),
    fun i => roundGrid Noise.narrow.bits (if lead then _root_.round (2 ^ Noise.narrow.bits * (scaledNonce x).2 i) else 0)
      (Noise.narrow.value (u' j i)))
/-- The rounded w that the coordinator recovers, for pads that add up to 0: the least signer's pad is minus the sum of
the others' pads. -/
def wClear (S : Finset Party) (A : Mat) (y : Party → Pair) (P : Party → Vec 6 Fq) : Rounded :=
  ∑ j ∈ S, round14 (_root_.Common.image A (y j) + if IsLeast (S : Set Party) j then -∑ i ∈ S.erase j, P i else P j)
/-- Some table. It fills the fields of a public key or a table that a test does not read. -/
def anyTable : Table := Classical.choice ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩
/-- The response z, the value y2 + c s2 - c t0, and the hint. -/
structure Response where (z : Vec 5 Fq) (narrow : Vec 6 Fq) (h : Vec 6 Bool)
/-- These values for the key s under A and the challenge c of rank j, as Live.Scene.Fits forms them. -/
def responseClear (S : Finset Party) (A : Mat) (s : Pair) (y : Party → Pair) (P : Party → Vec 6 Fq) (j : Fin 16)
    (c : Challenge) : Response :=
  let t := _root_.Common.image A s; let pk : PK := ⟨anyTable.ρ, A, high t⟩; let w := wClear S A y P; let k := rankedOffset A w j
  let z := ∑ i ∈ S, modq (y i).1 + scale c (modq s.1) + offset k
  let t0 := t - fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
  ⟨z, ∑ i ∈ S, modq (y i).2 + scale c (modq s.2) - scale c t0, hint pk c (highPart A w k) z⟩
/-- The three tests of Live.Scene.Fits. -/
def Response.Fits (r : Response) : Prop := size (centred r.z) < 524288 - 196 ∧ size (centred r.narrow) ≤ 228000 ∧ weight r.h ≤ 55
/-! ## The weight of the hint -/
/-- On uniform residues, with the key, the matrix, the challenge, the noise and the pads drawn apart, a good challenge
comes and the hint is heavier than 55. -/
def heavyLaw (S : Finset Party) (k : Fin 7) : PMF Prop := do
  let φ ← unif Residues; let b : PlainBlock := fun j t π => stepMaps π (φ j t π)
  let s ← testedKey; let A ← unif Mat; let pick ← challengeDraw
  let u ← unif (Party → Use.Coins .wideNoise); let u' ← unif (Party → Use.Coins .narrowNoise)
  let P ← unif (Party → Vec 6 Fq)
  pure (∃ jc ∈ pick, 55 < weight (responseClear S A s (sharesClear S (nonce b k) u u') P jc.1 jc.2).h)
/-- The chance of a heavy hint. No claim bounds it from above by a small number. A model of accepted responses as normal
vectors, with 2,400 trials at each size, gave hints that do not fit in 0.2%, 0.5%, 1.8% and 10.6% of trials at 3, 17, 67
and 128 signers. It is no simulation of this definition. -/
def heavy (S : Finset Party) (k : Fin 7) : ℝ := (heavyLaw S k True).toReal
end Graupel.Luck
