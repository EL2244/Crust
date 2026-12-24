import Common.KeyOnly.Statement.Unguarded
/-! # Further random oracles

The signer, its simulator and the adversary may share other random oracles `Z`, which nobody writes. The premises are asked for
each function in their place, and the key-only forger passes their calls on. A design that needs such an oracle to be random,
as for a nonce hashed from a secret, removes that use first. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function
variable {Z Q α : Type} {V : Z → Type} {R : Q → Type}
/-- `Signer` with calls of the further oracles. -/
structure Shared (V : Z → Type) where
  (Call State Side Sim : Type) (Reply : Call → Type) (key : PMF Key) (start : State)
  step : Key → (x : Call) → State → Prog (Ask Side ⊕ Z) (Two Ask.Ans V) (Reply x × State)
  valid : State → Prop
  simStart : Sim
  sim : Public → (x : Call) → Sim → Prog (Seed ⊕ Z) (Two (fun _ => Out) V) ((Reply x × Writes) × Sim)
/-- The program with the function `g` in place of the further oracles. -/
def fix (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) : Prog Q R α := p.via fun | .inl x => call x | .inr z => pure (g z)
variable (F : Shared V) (C : Caps)
@[reducible] def Shared.at (g : (z : Z) → V z) : Signer :=
  { F with step := fun k x s => fix g (F.step k x s), sim := fun k x s => fix g (F.sim k x s) }
/-- A program on the hash and the further oracles. -/
abbrev PW (V : Z → Type) := Prog (Bytes ⊕ Z) (Two (fun _ => Out) V)
/-- A program on the hash alone, as such a program. -/
def onHash (p : P α) : PW V α := p.via fun x => call (R := Two (fun _ => Out) V) (.inl x)
abbrev Shared.Forger := Prog ((Bytes ⊕ Z) ⊕ F.Call) (Two (Two (fun _ => Out) V) F.Reply) (Bytes × Sig)
def Shared.answer (pk : PK) : (y : Ask F.Side ⊕ Z) → List Bytes → PW V (Two Ask.Ans V y × List Bytes)
  | .inl y, l => onHash (KeyOnly.answer C pk y l)
  | .inr z, l => (·, l) <$> call (R := Two (fun _ => Out) V) (.inr z)
def Shared.host (k : Key) : (x : (Bytes ⊕ Z) ⊕ F.Call) → F.State × List Bytes →
    PW V (Two (Two (fun _ => Out) V) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (F.answer C k.pub.pk) s.2
def Shared.game (A : F.Forger) : PW V Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (F.host C k) (F.start, [])
  pure ((← onHash (accepts call 55 k.pub.pk msg s)) ∧ F.valid st ∧ msg ∉ l)
/-- The same game with every attempt opened. -/
def Shared.answerAll (pk : PK) : (y : Ask F.Side ⊕ Z) → List Bytes → PW V (Two Ask.Ans V y × List Bytes)
  | .inl y, l => onHash (KeyOnly.answerAll C pk y l)
  | .inr z, l => (·, l) <$> call (R := Two (fun _ => Out) V) (.inr z)
def Shared.hostAll (k : Key) : (x : (Bytes ⊕ Z) ⊕ F.Call) → F.State × List Bytes →
    PW V (Two (Two (fun _ => Out) V) F.Reply x × F.State × List Bytes)
  | .inl x, s => (·, s) <$> call x
  | .inr c, s => (fun r => (r.1.1, r.1.2, r.2)) <$> (F.step k c s.1).serve (F.answerAll C k.pub.pk) s.2
def Shared.gameAll (A : F.Forger) : PW V Prop := do
  let k ← sample F.key
  let ((msg, s), st, l) ← A.serve (F.hostAll C k) (F.start, [])
  pure ((← onHash (accepts call 55 k.pub.pk msg s)) ∧ F.valid st ∧ msg ∉ l)
def Shared.simHost (k : Public) : (x : (Bytes ⊕ Z) ⊕ F.Call) → F.Sim × List Bytes × Table →
    PW V (Two (Two (fun _ => Out) V) F.Reply x × F.Sim × List Bytes × Table)
  | .inl (.inl x), s => (·, s) <$> onHash (read s.2.2 x)
  | .inl (.inr z), s => (·, s) <$> call (R := Two (fun _ => Out) V) (.inr z)
  | .inr c, s => do
      let r ← (F.sim k c s.1).via (R' := Two (fun _ => Out) V) fun
        | .inl ct => call (R := Two (fun _ => Out) V) (.inl (List.ofFn ct))
        | .inr z => call (R := Two (fun _ => Out) V) (.inr z)
      pure (r.1.1, r.2, ← onHash (record k.pk r.1.2 s.2))
def Shared.toNma (A : F.Forger) (k : Public) : PW V (Bytes × Sig) :=
  Prod.fst <$> A.serve (F.simHost k) (F.simStart, [], fun _ => none)
/-- `Ordinary` beside further oracles. The gains cover the adversary's calls of all oracles. -/
def OrdinaryShared : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (F : Shared V)
  (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ) (A : F.Forger) (v : Gains) (N w : ℕ), (∀ s ∈ stages, s.Ok) →
  (∀ g, Close (F.at g) C good (chain stages) ∧ Light (F.at g) w) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε →
  Sends Sum.isLeft (fun _ : Unit => A) N → v.Bounds Sum.isLeft (fun _ : Unit => A) → 0 < y →
  κ * ((World.romWith ν).nma true χ 55 (F.toNma A) + v.collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
  let n := ((C.m + 2) * w + 7) * (N + 2)
  0 ≤ v.freshX 1 n C.Q C.ε → 0 ≤ v.freshE 1 n C.Q C.ε →
  Near ((World.romWith ν).Pr (F.game C A)) (chain stages y + (F.key.toOuterMeasure {k | ¬ good k}).toReal)
    (v.freshX 1 n C.Q C.ε) (v.freshE 1 n C.Q C.ε)
/-- `Unguarded` beside further oracles. -/
def UnguardedShared : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (F : Shared V)
  (C : Caps) good (A : F.Forger), (∀ g, Fresh (F.at g) C good) → (World.romWith ν).Pr (F.gameAll C A) ≤
    (World.romWith ν).Pr (F.game C A) + (F.key.toOuterMeasure {k | ¬ good k}).toReal
end Common.KeyOnly
