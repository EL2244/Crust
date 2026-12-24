import Graupel.Statement.Liveness
/-! # Graupel: a control on builds that form the lock's products differently

The premise on the evaluator lets two honest builds form different ciphertexts for the lock, as long as their phases
are near. The lock's pad reads a hash of the five halves c1, so such builds name different pads and their messages hide
the lock. The variant below cuts this one rule. It is the real game with a hash that gives one value on all halves, so
that the pad reads ct_v alone.

Two of three parties sign, at threshold 2, and the third is corrupt and silent. One signer adds 1 to one half. On an
attempt that passes, the pads cancel and the sum of the locks is off by a public matrix times that signer's weighted
share. With the corrupt share, this is a third of the matrix times the opening key ok, and the coordinator reads that
product modulo 3 at all 128 places.

This is a leak of 128 linear equations modulo 3 on 960 of the 15,360 ternary coefficients of ok, and no forgery. No claim here says what follows from it. In a
run on the specified ring (code/calc/security/attacks-graupel-switch.py), eight accepted attempts fixed these 960 values and seven did not. With builds that
round all outputs differently, all of ok and a forgery came from 126 accepted attempts at 2 of 3, and from 11 at 16 of 17, with all parties signing and 15
corrupt.

The claims separate the variant from the rule in one game, where the pads on the lock are uniform. In the example of
Often the coordinator is right with chance near 1 / 50,000 or more in the variant. With the rule it is right with chance
2 ^ (-201) at most, beside the chance of a collision of the hash. -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live
variable {E : Evaluator} (F : Primitives E)

/-! ## The builds and the hash -/
/-- Party 0 forms the specification's products, and party 1 adds 1 to the half c1 of the fifth. All parties form the same
encryptions of v and of 1 - b. -/
structure Apart (E : Evaluator) : Prop where
  zero : E.switch 0 = Table.timesLockSecret
  one : ∀ T j ct, E.switch 1 T j ct = T.timesLockSecret j ct + if j = 4 then (0, 1) else 0
  (value : ∀ i, E.valueAt i = E.ctValue) (reject : ∀ i, E.rejectAt i = E.ctReject)
/-- E, with this change at party 1. -/
def shifted (E : Evaluator) : Evaluator :=
  { E with switch := fun i T j ct => E.switch i T j ct + if i = 1 ∧ j = 4 then (0, 1) else 0 }
/-- The variant: the hash gives one value on all halves. -/
def Ignores : Prop := ∀ c c', F.hash (.half c) = F.hash (.half c')

/-! ## The coordinator -/
/-- Parties 0 and 1 sign, on a batch of one block. -/
def pair : Task := ⟨{0, 1}, 0⟩
/-- Place π of the product of B with the lock's 960 coefficients of ok, in integers. -/
def product (B : LockMatrix) (ok : Coefficients) (π : LockPlace) : ℤ :=
  lockDot (fun c i => (B π.divNat c i).valMinAbs) (lockColumns ok) π.modNat
/-- The nearest third of 128, for x modulo 128. The unlock strings lie on multiples of 128 and do not change it. -/
def third (x : ZMod (2 ^ 11)) : ZMod 3 := ((3 * x.val + 64) / 128 : ℕ)
/-- Removes from the sum L of the locks what the corrupt share gives, and reads the third. (Q + 2) / 3 is two thirds
modulo Q. -/
def reading (share : RQ) (B : LockMatrix) (L : LockShare) (π : LockPlace) : ZMod 3 :=
  let u : ZQ := ((Q + 2) / 3 : ℕ) * lockProduct B (lockColumns (coefficients share)) π
  third (L π + (2 ^ 11 * u.val / Q : ℕ))
/-- A matrix, and a guess at its product with ok modulo 3. -/
abbrev Guess := Option (LockMatrix × (LockPlace → ZMod 3))
/-- The fifth matrix of attempt 0 and the reading, if both signers answered step W3. -/
def guess (share : RQ) (r : Record) (y : ByParty Output) : Prog Oracle Oracle.Ans Guess :=
  match r.picks 0, responsesIn (y 0) 0, responsesIn (y 1) 0 with
  | some c, some a, some b => (fun B => some (B, reading share B (a.1 + b.1))) <$> call (Oracle.lockMatrix r.rid 0 c.2.2.1 none)
  | _, _, _ => pure none
/-- An honest run on attempt 0, and the guess. -/
def spy (pk : PK) (share : RQ) (msg : Bytes) : Player F 2 3 Guess := do
  let r ← firstRounds F 2 3 pk pair {0} msg
  asks F 2 3 (guess share r (← Control.round F 2 3 1 (.inr (.values r.values)) pair.signers.toList))

/-! ## Chances that read the dealer's keys -/
/-- The dealer, as deal, with its keys and the first state of the game, in which party 2 is corrupt. -/
def dealer : Prog Oracle Oracle.Ans (Keys × Config (scheme F 2 3)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (2 - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
  pure (κ, ⟨⟨κ.table, ({2} : Finset Party).toList.map .corrupt⟩, fun i => ⟨⟨i, 2, 3, κ.table,
    F.hash (.sharing κ.table.toPublished 2 3), ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k,
    fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩, ()⟩)
/-- The share of the corrupt party. -/
def stolen (w : Config (scheme F 2 3)) : RQ := State.secrets (E := E) (w.state (2 : Party)) |>.share
/-- The guess is right at all 128 places in use, and the product meets P. -/
def Right (P : (LockPlace → ℤ) → Prop) (κ : Keys) (x : Guess) : Prop :=
  ∃ y ∈ x, (∀ π : LockPlace, π.val < 128 → y.2 π = product y.1 κ.ok π) ∧ P (product y.1 κ.ok)
/-- The chance that the coordinator is right. -/
def reads (P : (LockPlace → ℤ) → Prop) (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F
  (fun x => Right P d.1 x.1) <$> (spy F d.1.table.pk (stolen F d.2) msg).serve (model F 2 3).answer d.2
/-- The signers' noise on v stays inside the margin of decoding, and on the lock it adds up to 20 or less at each place,
where its deviation is about 6. Each signer reads its own products and its own LockHash. -/
def Calm (s : Scene E) : Prop :=
  let ctv := E.ctValue s.κ.table s.block s.a.position s.c; let h := F.hash (.ciphertext ctv)
  let ct (i : Party) (j : Fin 5) := E.switch i s.κ.table j (E.lockInput i s.κ.table s.block s.a.position s.c s.v' j)
  |∑ i ∈ s.S, added E .flood (2 ^ 8 * P4) (coefficients (phaseShare (s.p i) s.S ctv) 0)
    (s.coins F i .valueNoise s.view h 0)| ≤ 2 ^ 7 - 1 ∧
  ∀ π : LockPlace, π.val < 128 → |∑ i ∈ s.S, added E .lock (2 ^ 11) (lockValues (s.p i) s.S s.B (ct i) π)
    (s.coins F i .lockNoise s.view' (F.hash (.lock (F.hash (.ciphertext (E.valueAt i s.κ.table s.block s.a.position s.c)))
      fun j => F.hash (.half (ct i j).2))) π)| ≤ 20
/-- Attempt 0 is live at both signers after W2, the rejection test in the clear accepts, and the noise is calm. -/
def opensIn (κ : Keys) (r : Record) (state : Party → State E) : Prog Oracle Oracle.Ans Prop :=
  match r.picks 0, r.values 0 with
  | some (w, k, ctilde, c), some v' => do
    let B ← each 5 fun j => call (Oracle.lockMatrix r.rid 0 ctilde (lockTag j v'))
    pure (∃ kept α view, let s : Scene E := ⟨κ, pair.signers, fun j => (state j).secrets, kept, α, r.rid, view,
        F.hash (.values view r.values), 0, w, k, c, v', B⟩
      (∀ j ∈ pair.signers, (kept j).block = s.block ∧
        ∃ live, (state j).run 1 = .told pair r.rid view live ∧ live 0 = some (kept j, ctilde, c)) ∧ s.Accepted ∧ Calm F s)
  | _, _ => pure False
/-- The chance of this event. -/
def opens (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F
  let r ← (firstRounds F 2 3 d.1.table.pk pair {0} msg).serve (model F 2 3).answer d.2
  opensIn F d.1 r.1 r.2.state
/-- F, with the table u in place of the PRF's pads on the lock. -/
def padded (u : Digest × Attempt × Digest → LockShare) : Primitives E := ⟨F.hash, fun k x => match x with
  | .pad _ _ .lock c => u (c.view, c.attempt, c.ciphertexts)
  | x => F.prf k x⟩
/-- The chance that the coordinator is right when the pads on the lock are uniform, as they are for an ideal PRF. The
run up to W2 is that of the real game, since no earlier step reads such a pad (Late). Then both signers run step W3. -/
def readsPadded (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F
  let r ← (firstRounds F 2 3 d.1.table.pk pair {0} msg).serve (model F 2 3).answer d.2
  let u ← sample (unif (Digest × Attempt × Digest → LockShare))
  let y ← each 128 fun j => let s : State E := r.2.state j
    if j ∈ pair.signers then (fun o => some o.1) <$>
      (step s 1 (.values r.1.values)).via (primitives (padded F u) s.secrets.keys) else pure none
  Right (fun _ => True) d.1 <$> guess (stolen F d.2) r.1 y
/-- LockHash on attempt 0, as a party in the state s forms it in step W3 for the value v'. -/
def lockHash (s : State E) (v' : Fin P4) : Option Digest := match s.run 1 with
  | .told _ _ _ live => (live 0).map fun (k, _, c) => let p := s.secrets; let a : Attempt := 0
      F.hash (.lock (F.hash (.ciphertext (E.valueAt p.id p.table k.block a.position c))) fun j =>
        F.hash (.half (E.switch p.id p.table j (E.lockInput p.id p.table k.block a.position c v' j)).2))
  | _ => none
/-- The chance that both signers form one LockHash. -/
def agree (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F
  let r ← (firstRounds F 2 3 d.1.table.pk pair {0} msg).serve (model F 2 3).answer d.2
  pure (∃ v' ∈ r.1.values 0, ∃ h ∈ lockHash F (r.2.state (0 : Party)) v', h ∈ lockHash F (r.2.state (1 : Party)) v')
/-- The inputs that a party hashes in step W3 for the fifth half and for LockHash. -/
def inputs (s : State E) (v' : Fin P4) : List (HashInput E) := match s.run 1 with
  | .told _ _ _ live => (live 0).elim [] fun (k, _, c) => let p := s.secrets; let a : Attempt := 0
      let ct (j : Fin 5) := E.switch p.id p.table j (E.lockInput p.id p.table k.block a.position c v' j)
      [.half (ct 4).2, .lock (F.hash (.ciphertext (E.valueAt p.id p.table k.block a.position c))) fun j => F.hash (.half (ct j).2)]
  | _ => []
/-- The chance that two different inputs among these have one hash. -/
def collides (msg : Bytes) : ℝ := (Env.random Oracle.dist).Pr do
  let d ← dealer F
  let r ← (firstRounds F 2 3 d.1.table.pk pair {0} msg).serve (model F 2 3).answer d.2
  pure (∃ v' ∈ r.1.values 0, ∃ x ∈ inputs F (r.2.state (0 : Party)) v', ∃ x' ∈ inputs F (r.2.state (1 : Party)) v',
    x ≠ x' ∧ F.hash x = F.hash x')

/-! ## Claims -/
/-- Builds can differ inside the premise: the change at party 1 keeps an evaluator correct, at the same ε. -/
def Differ : Prop := ∀ (E : Evaluator) ε, E.Alike → E.Correct ε → Apart (shifted E) ∧ (shifted E).Correct ε
/-- In the variant, the coordinator reads the product whenever the attempt opens, unless the evaluator is wrong for the
key or the dealer's errors are long. This holds in the real game and with uniform pads. -/
def Shows : Prop := ∀ (E : Evaluator) (F : Primitives E) msg ε, Apart E → Ignores F → 0 ≤ ε → E.Correct ε →
  opens F msg - (ε + 2 ^ (-193 : ℝ)) ≤ reads F (fun _ => True) msg ∧ opens F msg - (ε + 2 ^ (-193 : ℝ)) ≤ readsPadded F msg
/-- For some evaluator that passes all blocks and is no program, and for each hash and message, the attempt opens with
chance 1 / 50,000 or more under some PRF. That PRF is chosen by averaging, gives no noise on the lock and is not secure. -/
def Often : Prop := ∃ E : Evaluator, E.Correct (2 ^ (-990 : ℝ)) ∧ Apart E ∧
  ∀ hash msg, ∃ prf, 1 / 50000 ≤ opens (E := E) ⟨hash, prf⟩ msg
/-- For some evaluator that meets the premise, and some hash and PRF, the attempt opens with positive chance, and the
coordinator reads with positive chance a product that is not 0 modulo 3. The example's evaluator holds its plaintexts
in the clear and passes one block on few tables, so both chances lie under that of a blind guess. -/
def Reached : Prop := ∃ (E : Evaluator) (F : Primitives E), E.Correct (2 ^ (-256 : ℝ)) ∧ Apart E ∧ Ignores F ∧
  ∀ msg, 0 < opens F msg ∧ 0 < reads F (fun y => (y 0 : ZMod 3) ≠ 0) msg
/-- With uniform pads the same reading is a guess, unless both signers form one LockHash. -/
def Hidden : Prop := ∀ (E : Evaluator) (F : Primitives E) msg, readsPadded F msg ≤ 2 ^ (-201 : ℝ) + agree F msg
/-- For builds whose fifth halves differ, one LockHash means a collision of the hash. -/
def Collides : Prop := ∀ (E : Evaluator) (F : Primitives E) msg, Apart E → agree F msg ≤ collides F msg
/-- Step W3 alone reads pads on the lock. -/
def Late : Prop := ∀ (E : Evaluator) (F : Primitives E) u keys (s : State E) r x, (∀ v, x ≠ .values v) →
  (step s r x).via (primitives (padded F u) keys) = (step s r x).via (primitives F keys)
/-- Under some hash the signers never form one LockHash. It copies one coefficient of the fifth half. -/
def Met : Prop := ∀ E : Evaluator, Apart E → ∃ hash, ∀ prf msg, agree (E := E) ⟨hash, prf⟩ msg = 0
/-- The coordinator makes at most 2 ^ 15 moves, oracle calls and messages together. -/
def Short : Prop := ∀ (E : Evaluator) (F : Primitives E) pk share msg, Law.Calls (fun _ => true) (spy F pk share msg) (2 ^ 15)
def Claims : Prop := Differ ∧ Shows ∧ Often ∧ Reached ∧ Hidden ∧ Collides ∧ Late ∧ Met ∧ Short
end Graupel.Builds
