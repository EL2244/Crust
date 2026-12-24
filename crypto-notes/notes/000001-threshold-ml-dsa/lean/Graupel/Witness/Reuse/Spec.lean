import Graupel.Statement.Liveness
/-! # Graupel: a control in which a party may open an attempt twice

In step W1 a party takes unused attempts of a batch, and marks them as used. The variant below cuts that one rule: the
party keeps its batches as they were, so a later request may open the same attempt again.

A coordinator that signs two messages on one attempt then gets two responses z = y + c s1 and z' = y + c' s1 with the
same nonce y. So z - z' = (c - c') s1, and if c - c' is a unit of Z_q[X]/(X^256 + 1), a division gives s1. With s1 the
coordinator signs a third message with the nonce 0, which the verifier of FIPS 204 accepts. The coordinator below does
exactly this. It corrupts nobody and makes no search.

Let all builds form the same ciphertexts, with the specification's products. In the variant it then recovers s1 whenever the lock opens in both
signing runs with all noise inside the margins of decoding and c - c' is a unit, unless the evaluator is wrong for the key or the dealer's errors are long. It
forges whenever it recovers s1. In one example it recovers a key
with positive chance. In the real game it never forges, since the parties refuse the second request. No claim bounds the
chance that the lock opens twice from below by a number. -/
noncomputable section
namespace Graupel.Reuse
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α β : Type}

/-! ## The variant -/
/-- Step W1 as in step, except that the party keeps its batches as they were, so the attempts that it opens stay
unused. Every other step is that of step. -/
def stepCut (s : State E) (r : ℕ) (x : Input) : Code E (Output × State E) :=
  match s.run r, x with
  | .idle, .sign .. => (fun y => (y.1, { y.2 with batch := s.batch })) <$> step s r x
  | _, _ => step s r x

/-! ## The game with a given step -/
variable (st : State E → ℕ → Input → Code E (Output × State E))
/-- The scheme of the game, with st as the parties' step. With step it is the scheme itself. -/
def schemeOf : Scheme types Oracle Oracle.Ans where
  In := Input
  Out := Output
  State := State E
  setup := (fun d => (d.1, d.2, ())) <$> deal F T N
  card _ i := i
  given pub h := h = ⟨pub.pk, committee T N⟩
  coins := pure ()
  step _ r x _ s := onOracles <| (input s.secrets x).elim (pure ((.refused, []), s)) fun x =>
    (fun y => ((y.1, notes y.1), y.2)) <$> (st s r x).via (primitives F s.secrets.keys)
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Oracle.H x)) 55 pk msg σ
/-- As blocks. -/
def countBlocks (w : Log (schemeOf F T N st)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.inl t))) .. => t.extra.val + 1 | _ => 0).sum
/-- As attempts. -/
def attemptSet (w : Log (schemeOf F T N st)) : Set (Digest × Attempt) :=
  {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}
/-- As model: static corruption of fewer than T parties, at most 2 ^ 64 blocks and at most 2 ^ 60 attempts. -/
def modelOf : Model (schemeOf F T N st) where
  tolerates c B := #B < c.T
  allows w i run x := let w' := w.add (.step i run x Output.refused [])
    countBlocks F T N st w' ≤ 2 ^ 64 ∧ (attemptSet F T N st w').ncard ≤ 2 ^ 60
/-- As forge, where a message counts as signed from step W1 on. -/
def forgeOf (C : Finset Party) (A : Threshold.Adversary (schemeOf F T N st) (Forgery types)) : ℝ :=
  (modelOf F T N st).adv (.random Oracle.dist) C ((modelOf F T N st).unreleased 4) A

/-! ## The coordinator's rounds -/
abbrev PlayerOf (α : Type) := Prog (Move (schemeOf F T N st)) Move.Reply α
/-- Calls of the random oracles, as moves. -/
def asksOf (p : Prog Oracle Oracle.Ans α) : PlayerOf F T N st α := p.via fun z => call (Move.oracle z)
/-- Gives the same input to each party of the list, and collects the replies. -/
def roundOf (run : ℕ) (x : Command types ⊕ Input) : List Party → PlayerOf F T N st (ByParty Output)
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Move.step (S := schemeOf F T N st) j run x); let r ← roundOf run x l
    pure (update r j (y.map (·.1)))
/-- Steps B1 to B4 in run 0, as prepare. The result is the batch's identifier with the bodies. -/
def prepareOf (t : Task) : PlayerOf F T N st (Digest × Bodies) := do
  let l := t.signers.toList
  let r ← roundOf F T N st 0 (.inl (.other (.inl t))) l
  let r ← roundOf F T N st 0 (.inr (.coinCommitments fun j => commitmentIn (r j))) l
  let r ← roundOf F T N st 0 (.inr (.coinOpeners fun j => openerIn (r j))) l
  let x : Bodies := fun a => (∑ j, (((batchIn (r j)).2 a).map (·.2)).getD 0, fun j => ((batchIn (r j)).2 a).map (·.1))
  let _ ← roundOf F T N st 0 (.inr (.bodies x)) l
  pure ((batchIn (l.head?.bind r)).1, x)
/-- Steps W1 and W2 in run number run, for the attempts I of the batch rid, as firstRounds. The request names the
signer set named. The result holds the replies to W1 and the coordinator's record. -/
def openRun (run : ℕ) (pk : PK) (t : Task) (named : Finset Party) (rid : Digest) (x : Bodies) (I : Finset Attempt) (msg : Bytes) :
    PlayerOf F T N st (ByParty Output × Record) := do
  let code {γ : Type} (p : Code E γ) := asksOf F T N st (p.via (primitives F fun _ => 0))
  let r ← roundOf F T N st run (.inl (.sign ⟨⟨pk, committee T N⟩, named, msg, .inr (rid, I)⟩)) t.signers.toList
  let o ← code (each 56 fun a => each 128 fun j => unmask r j a)
  let μ ← code (digest shake pk msg)
  let c ← code (each 56 fun a => if a ∈ I then
    openAll t.signers (fun j o => oracle (.wCommit rid a j o)) (x a).2 (o a) >>= fun
      | none => pure none
      | some streams => let w := (x a).1 - ∑ j ∈ t.signers, (streams j).getD 0
        Option.map (w, ·) <$> pickOffset pk.A μ w
    else pure none)
  let r' ← roundOf F T N st run (.inr (.openers o)) t.signers.toList
  let sum (a : Attempt) : ValueShare := ∑ j, (sharesIn (r' j) a).getD 0
  pure (r, ⟨rid, c, fun a => (c a).map fun _ => Fin.ofNat P4 (((sum a).val + 2 ^ 7) / 2 ^ 8)⟩)
/-- Step W3 in run number run, and one candidate signature for each live attempt, as lastRound. -/
def closeRun (run : ℕ) (pk : PK) (t : Task) (r : Record) : PlayerOf F T N st (ByAttempt Sig) := do
  let y ← roundOf F T N st run (.inr (.values r.values)) t.signers.toList
  asksOf F T N st (each 56 fun a => (r.picks a).elim (pure none) fun c =>
    some <$> combine pk t.signers r.rid a c fun j => (responsesIn (y j) a).getD 0)

/-! ## The forgery -/
/-- Root number e of X^256 + 1 in Z_q, and the value of a polynomial there. -/
def root (e : Fin 256) : Fq := 1753 ^ (2 * e.val + 1)
def valueAt (e : Fin 256) (a : Fin 256 → Fq) : Fq := ∑ k, a k * root e ^ k.val
/-- d is a unit of Z_q[X]/(X^256 + 1): it is not 0 at any root. -/
def UnitQ (d : Fin 256 → ℤ) : Prop := ∀ e, valueAt e (d ·) ≠ 0
/-- Divides each polynomial of u by d: it takes the values at the 256 roots (the NTT), divides them, and maps back (the
inverse NTT, where 8347681 is the inverse of 256). -/
def divide (d : Fin 256 → ℤ) (u : Vec 5 Fq) : Vec 5 Fq := fun i => 8347681 * ∑ e,
  valueAt e (fun k => u (finProdFinEquiv (i.divNat, k))) / valueAt e (d ·) * root e ^ (512 - i.modNat.val)
/-- The vector (z - z') / (c - c') of two candidate signatures on one attempt, after their offsets are removed. -/
def extract (p p' : Rounded × Fin 8192 × Pick) (σ σ' : Sig) : Vec 5 Fq :=
  divide (p.2.2.2 - p'.2.2.2) ((σ.z - offset p.2.1) - (σ'.z - offset p'.2.1))
/-- A signature on msg with the nonce 0 and the vector s: c~ hashes mu with w1 = 0, and z = c s. -/
def signZero (pk : PK) (msg : Bytes) (s : Vec 5 Fq) : Prog Oracle Oracle.Ans Sig := do
  let H (x : Bytes) : Prog Oracle Oracle.Ans Out := call (Oracle.H x)
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure ⟨ct, scale (sampleInBall (← H ct)) s, fun _ => false⟩
/-- A signature that no verifier accepts, since z is far too long. -/
def void : Sig := ⟨[], fun _ => ((4190208 : ℕ) : Fq), fun _ => false⟩
/-- Each signer answered step W1. -/
def Answered (S : Finset Party) (y : ByParty Output) : Prop := ∀ j ∈ S, ∃ view m k, y j = some (.openers view m k)
/-- Prepares one batch, and signs m1 in run 1 and m2 in run 2, both on the attempt a. If each signer answered the second
request and both runs give a candidate signature, the result is the vector that the two candidates give. -/
def steal (pk : PK) (t : Task) (a : Attempt) (m1 m2 : Bytes) : PlayerOf F T N st (Option (Vec 5 Fq)) := do
  let b ← prepareOf F T N st t
  let r1 ← openRun F T N st 1 pk t t.signers b.1 b.2 {a} m1
  let σ1 ← closeRun F T N st 1 pk t r1.2
  let r2 ← openRun F T N st 2 pk t t.signers b.1 b.2 {a} m2
  let σ2 ← closeRun F T N st 2 pk t r2.2
  pure (if Answered t.signers r2.1 then extract <$> r1.2.picks a <*> r2.2.picks a <*> σ1 a <*> σ2 a else none)
/-- The adversary of the control signs m3 with that vector, and gives up if it has none. -/
def reuse (pk : PK) (t : Task) (a : Attempt) (m1 m2 m3 : Bytes) : PlayerOf F T N st (Forgery types) := do
  let s ← steal F T N st pk t a m1 m2
  (⟨⟨pk, committee T N⟩, m3, ·⟩) <$> asksOf F T N st (s.elim (pure void) (signZero pk m3))

/-! ## Chances that read the dealer's keys -/
/-- The dealer, as deal, with its keys and the first state of the game. -/
def dealer (C : Finset Party) : Prog Oracle Oracle.Ans (Keys × Config (schemeOf F T N st)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure (κ, ⟨⟨κ.table, C.toList.map .corrupt⟩, fun i => ⟨⟨i, T, N, κ.table, F.hash (.sharing κ.table.toPublished T N),
    ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k, fun j => K (min i j, max i j)⟩,
    fun _ => .idle, fun _ => none⟩, ()⟩)
/-- The chance that steal gives s1, on keys that meet P. -/
def recovers (P : Keys → Prop) (C : Finset Party) (t : Task) (a : Attempt) (m1 m2 : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F T N st C
  let s ← (steal F T N st d.1.table.pk t a m1 m2).serve (modelOf F T N st).answer d.2
  pure (s.1 = some (modq d.1.s.1) ∧ P d.1)
/-- Attempt a is live at all signers after step W2 of run number run, the rejection test in the clear accepts, and the
noise stays inside the margins of decoding. This is lucky without the bounds on the response. -/
def opensIn (κ : Keys) (t : Task) (r : Record) (state : Party → State E) (run : ℕ) (a : Attempt) :
    Prog Oracle Oracle.Ans Prop :=
  match r.picks a, r.values a with
  | some (w, k, ctilde, c), some v' => do
    let B ← each 5 fun j => call (Oracle.lockMatrix r.rid a ctilde (lockTag j v'))
    pure (∃ kept α view, let s : Scene E := ⟨κ, t.signers, fun j => (state j).secrets, kept, α, r.rid, view,
        F.hash (.values view r.values), a, w, k, c, v', B⟩
      (∀ j ∈ t.signers, (kept j).block = s.block ∧
        ∃ live, (state j).run run = .told t r.rid view live ∧ live a = some (kept j, ctilde, c)) ∧ s.Accepted ∧ s.Quiet F)
  | _, _ => pure False
/-- The chance, in the variant, that attempt a opens in both runs of steal and the two challenges differ by a unit. -/
def twice (C : Finset Party) (t : Task) (a : Attempt) (m1 m2 : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F T N stepCut C
  let play {γ : Type} (p : PlayerOf F T N stepCut γ) := p.serve (modelOf F T N stepCut).answer
  let pk := d.1.table.pk
  let b ← play (prepareOf F T N stepCut t) d.2
  let r1 ← play (openRun F T N stepCut 1 pk t t.signers b.1.1 b.1.2 {a} m1) b.2
  let σ1 ← play (closeRun F T N stepCut 1 pk t r1.1.2) r1.2
  let r2 ← play (openRun F T N stepCut 2 pk t t.signers b.1.1 b.1.2 {a} m2) σ1.2
  let l1 ← opensIn F d.1 t r1.1.2 r1.2.state 1 a
  let l2 ← opensIn F d.1 t r2.1.2 r2.2.state 2 a
  pure (l1 ∧ l2 ∧ ∃ p ∈ r1.1.2.picks a, ∃ p' ∈ r2.1.2.picks a, UnitQ (p.2.2.2 - p'.2.2.2))

/-! ## Claims -/
/-- One statement for each set of at least T honest signers and each attempt of their batch. -/
def Signers (T N : ℕ) (C : Finset Party) (t : Task) (a : Attempt) : Prop :=
  #C < T ∧ T ≤ #t.signers ∧ (∀ j ∈ t.signers, j.val < N ∧ j ∉ C) ∧ t.Has a
/-- In the variant, with builds that meet Evaluator.Alike, two openings give s1, unless the evaluator is wrong for the key or the
dealer's errors are long. -/
def Recovers : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C t a m1 m2 ε, Signers T N C t a → N ≤ 128 → 0 ≤ ε →
  E.Correct ε → E.Alike → twice F T N C t a m1 m2 - (ε + 2 ^ (-193 : ℝ)) ≤ recovers F T N stepCut (fun _ => True) C t a m1 m2
/-- With any step, the adversary forges whenever it recovers s1. -/
def Forges : Prop := ∀ (E : Evaluator) (F : Primitives E) T N st C t a m1 m2 m3, #C < T → m3 ≠ m1 → m3 ≠ m2 →
  recovers F T N st (fun _ => True) C t a m1 m2 ≤ forgeOf F T N st C fun y => reuse F T N st y.1.pk t a m1 m2 m3
/-- For some evaluator that meets the hypothesis, and some hash and PRF, the attempt opens twice with positive chance, and
the adversary recovers s1 with positive chance on keys that the vector 0 does not open. The example's evaluator holds its
plaintexts in the clear, and passes one block on few tables. -/
def Reached : Prop := ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-256 : ℝ)) ∧ E.Alike ∧
  ∀ T N C t a m1 m2, Signers T N C t a → N ≤ 128 → m1 ≠ m2 → 0 < twice F T N C t a m1 m2 ∧
    0 < recovers F T N stepCut (fun κ => ¬ Opens κ.table.pk 0) C t a m1 m2
/-- The game with the real step is the real game, and there the same adversary never forges, at either moment. -/
def Refused : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C,
  (∀ A, forgeOf F T N step C A = forge F T N .opened C A) ∧ ∀ moment t a m1 m2 m3, Signers T N C t a →
    forge F T N moment C (fun y => reuse F T N step y.1.pk t a m1 m2 m3) = 0
/-- The adversary makes at most 2 ^ 16 oracle calls and sends at most 2 ^ 16 messages. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) T N t a m1 m2 m3,
  Bounded F T N (fun y => reuse F T N step y.1.pk t a m1 m2 m3) (2 ^ 16) (2 ^ 16)
def Claims : Prop := Recovers ∧ Forges ∧ Reached ∧ Refused ∧ Short
end Graupel.Reuse
