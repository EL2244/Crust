import Graupel.Keygen.Joins.Statement.Signing
import Graupel.Keygen.Joins.Witness.Spec
import Graupel.Witness.LastMessage.Spec
/-! # The count at a release after key generation is later than the count at answered attempts

The form is plain forgery. After the honest relay of Spec over ideal channels, honest signers run one signing run on what they stored, the
coordinator reports one value, and the forger with unbounded time signs the same message. The evaluators pass each block and give fixed
ciphertexts, so they lie outside the premise of the bounds. Separates shows on one path, with a positive chance and no rate, that the signers
answer and that the two counts differ. Decides gives lower bounds alone, which a run that sends nothing meets too. No claim gives a
signature of the parties or runs on real messages, but for the order of the two counts. -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold Whole
open Graupel.Control (stopped breaker Honestly)
open Graupel.Release (nearest)
open Whole.Control (rate)
open Whole.Joins.Control (winning)
open Links (Tools)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party) {D α : Type}

/-! ## The order of the counts -/
section
variable {T N C} {loads : Table → Prop} {Λ : Tools}
/-- The same adversary against a later game G, whose moves ι names. -/
def retold {P G : After D α} (ι : P.Q → G.Q) (m : ∀ x, G.R (ι x) → P.R x) (A : Whole.Joins.Adversary T N C loads P) :
    Whole.Joins.Adversary T N C loads G := fun i => (A i).via fun
  | .inl (.inl x) => .ask (.inl (.inl (ι x))) fun r => .ret (m x r) | .inl (.inr (.inl z)) => .ask (.inl (.inr (.inl z))) .ret
  | .inl (.inr (.inr y)) => .ask (.inl (.inr (.inr y))) .ret | .inr σ => .ask (.inr σ) .ret
def retoldWire {P G : After Λ.Hist α} (ι : P.Q → G.Q) (m : ∀ x, G.R (ι x) → P.R x) (A : Links.Joins.Adversary Λ T N C loads P) :
    Links.Joins.Adversary Λ T N C loads G := fun i => (A i).via fun
  | .inl (.inl x) => .ask (.inl (.inl (ι x))) fun r => .ret (m x r) | .inl (.inr (.inl z)) => .ask (.inl (.inr (.inl z))) .ret
  | .inl (.inr (.inr (.inl y))) => .ask (.inl (.inr (.inr (.inl y)))) .ret
  | .inl (.inr (.inr (.inr y))) => .ask (.inl (.inr (.inr (.inr y)))) .ret | .inr σ => .ask (.inr σ) .ret
end
/-- Plain forgery at the count c. -/
abbrev counted (c : Count) (D : Type) := (plain F T N C).later T N C c D
/-- **Each forgery at answered attempts is one at a release**, over ideal channels and on real messages. -/
def Ordered : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C loads,
  (∀ (D : Type) A, Whole.Joins.forge T N C loads (counted F T N C .answered D) A ≤
    Whole.Joins.forge T N C loads (counted F T N C .released D) (retold (P := counted F T N C .answered D) id (fun _ => id) A)) ∧
  ∀ (Λ : Tools) A, (Links.Joins.wire Λ T N C loads (counted F T N C .answered _)).chance N C A ≤
    (Links.Joins.wire Λ T N C loads (counted F T N C .released _)).chance N C
      (retoldWire (P := counted F T N C .answered _) id (fun _ => id) A)

/-! ## A signing run after key generation -/
/-- All builds form the ciphertexts x for v and y for 1 - b, and they form the same products. -/
def Steady (E : Evaluator) (x y : Ciphertext) : Prop := (∀ i table b k c, E.valueAt i table b k c = x) ∧
  (∀ i table b k g, E.rejectAt i table b k g = y) ∧ ∀ i j, E.switch i = E.switch j
/-- Under the engine's opening key, x holds v' and y holds a bit that accepts. -/
def Opening (x y : Ciphertext) (v' : Fin P4) (κ : Made) : Prop :=
  nearest P4 (coefficients (phase κ.ok x) 0) = v' ∧ nearest P (coefficients (phase κ.ok y) 0) = 0
/-- A move of the signing game, as a move of the later game or a call of an oracle. -/
def moved (c : Count) : (x : Move (scheme F T N)) → let G := counted F T N C c D; Prog (G.Q ⊕ Oracle) (Two G.R Oracle.Ans) x.Reply
  | .oracle z => .ask (.inr z) .ret | .step i run x => .ask (.inl (.inl (i, run, x))) .ret | .corrupt _ => pure none | .ideal _ x => x.elim
/-- The game G, which is won if the forgery does not count once an attempt had a good challenge. -/
abbrev spared (G : After D (Forgery types)) : After D (ByAttempt Pick × Forgery types) :=
  ⟨G.S, G.Q, G.R, G.isOracle, G.init, G.answer, G.store, fun a s => (fun won => (∃ k, (a.1 k).isSome) → ¬ won) <$> G.last a.2 s⟩
/-- At the rate of keys: if the ciphertexts do not hold the reported value with an accepting bit, the forgery counts at a release. If they do,
it does not count at a release once an attempt had a good challenge. At answered attempts it does not count then in both cases. -/
def Decides : Prop := Honestly fun E F T N C t I msg => N ≤ 128 → (∀ c ∈ C, c.val < N) → (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Steady E x y → ∀ (v' : Fin P4) (D : Type) (d : D), let run (pk : PK) := stopped F T N (fun _ => v') pk t I msg t.signers
  let signed (c : Count) := Whole.Joins.forge T N C (fun _ => True) (spared (counted F T N C c D)) <| winning C _ d fun table =>
    (do let p ← run table.pk; (p, ·) <$> breaker F T N table.pk msg).via (moved (D := D) F T N C c)
  rate T N C (fun κ => κ.bit = 1 ∧ ¬ Opening x y v' κ) ≤ (Whole.Joins.forge T N C (fun _ => True) (counted F T N C .released D) <|
    winning C _ d fun table => (do let _ ← run table.pk; breaker F T N table.pk msg).via (moved (D := D) F T N C .released)) ∧
  rate T N C (fun κ => κ.bit = 1 ∧ Opening x y v' κ) ≤ signed .released ∧ rate T N C (·.bit = 1) ≤ signed .answered
/-- The game at a release, with a second record at answered attempts. It is won if no two tables were stored, an attempt had a good
challenge, and p holds of the verdicts at a release and at answered attempts. -/
abbrev twoRecords (p : Prop → Prop → Prop) : After D (ByAttempt Pick × Forgery types) := let G := counted F T N C .released D
  { S := G.S × List Release.Entry, Q := G.Q, R := G.R, isOracle := G.isOracle, init := (G.init, []), store y s := (G.store y s.1, s.2)
    answer := fun
      | .inl (i, run, x), s => (fun r => (r.1, r.2, Tamper.Release.entries F T N (Count.answered.test T N C s.1.1.1.2.1) (carrying 0)
          s.1.1.2.1 (.step i run x) r.1 ++ s.2)) <$> G.answer (.inl (i, run, x)) s.1
      | .inr z, s => (fun r => (r.1, r.2, s.2)) <$> G.answer (.inr z) s.1
    last a s := do
      let w ← G.last a.2 s.1; let w' ← Release.goal F T N s.2 a.2 s.1.1.2.1
      pure (¬ s.1.1.1.2.2 ∧ (∃ k, (a.1 k).isSome) ∧ p w w') }
/-- **The counts differ.** With a positive chance an attempt has a good challenge and the forgery does not count at answered attempts, while
at a release it counts if the ciphertexts can fail to hold the reported value with an accepting bit, and it does not count if they can hold
it. An invalid signature would meet the second case too. Each case is a premise on the rate of keys, so the claim ties no outcome to the key. -/
def Separates : Prop := Honestly fun E F T N C t I msg => N ≤ 128 → (∀ c ∈ C, c.val < N) → (∀ table streams, E.passes (E.eval table streams)) →
  ∀ x y, Steady E x y → ∀ (v' : Fin P4) (D : Type) (d : D),
  let seen (p : Prop → Prop → Prop) := Whole.Joins.forge T N C (fun _ => True) (twoRecords (D := D) F T N C p) <| winning C _ d fun table =>
    (do let p ← stopped F T N (fun _ => v') table.pk t I msg t.signers; (p, ·) <$> breaker F T N table.pk msg).via (moved (D := D) F T N C .released)
  (0 < rate T N C (fun κ => κ.bit = 1 ∧ ¬ Opening x y v' κ) → 0 < seen fun w w' => w ∧ ¬ w') ∧
  (0 < rate T N C (fun κ => κ.bit = 1 ∧ Opening x y v' κ) → 0 < seen fun w w' => ¬ w ∧ ¬ w')
/-- **The premises can be met.** With halves c1 = 0, each case holds for all keys, so at the rate of 1/11 or more. For one evaluator the key
decides, and each case has a positive rate. -/
def Met : Prop := let Fits (x y : Ciphertext) := ∃ E : Evaluator, (∀ table streams, E.passes (E.eval table streams)) ∧ Steady E x y
  (∃ x y, Fits x y ∧ ∀ κ, Opening x y 0 κ) ∧ (∃ x y, Fits x y ∧ ∀ κ, ¬ Opening x y 0 κ) ∧ ∃ x y, Fits x y ∧ ∀ T N C,
    0 < rate T N C (fun κ => κ.bit = 1 ∧ Opening x y 0 κ) ∧ 0 < rate T N C fun κ => κ.bit = 1 ∧ ¬ Opening x y 0 κ
end Graupel.Keygen.Joins.Control
