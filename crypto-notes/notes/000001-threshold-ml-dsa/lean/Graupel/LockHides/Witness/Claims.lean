import Graupel.Statement.LockHides
/-! # The lock: witnesses and controls

One setting at real parameters meets the hypotheses. In it, runs reach an open lock, a shut lock under each leading
secret, and the refusals. Controls show that the games differ once the secrets are known or `g_4` is cut, that planting
fails if a matrix is not named by a digit, and that a symbol is not uniform without the fractional part. -/
noncomputable section
namespace Graupel.Lock.Witness
open Classical Finset Function Common Common.Hop

/-- An attempt is a batch with a position. A fresh value has 256 bytes, whose first 48 are the commitment hash. The choice
comes from a call of the hash, and the adversary's data give `v` and the verdicts, or no choice. -/
def base : Setting where
  Attempt := Dig × Fin 56
  Data := Option (Fin P4 × (Fin 32 → Bool))
  Value := Out
  Other := Bytes
  Ans _ := Out
  law _ := unif Out
  fresh := unif Out
  hash o i := o (i.castLE (by decide))
  select x w := (fun o : Out => x.map fun x => ⟨.ofNat 16 (o 0), x.1, x.2⟩) <$> call (take 48 (w 0))
  cap := 2 ^ 60
  bits := 400
def Met : Prop := base.Fits ∧ ∀ x w, Law.Calls (fun _ => true) (base.select x w) 1
def bottom : Fin P4 := ⟨0, by decide⟩
/-- A value `v` and verdicts under which `g_k` leads when 0 is reported. -/
def aimed : Option (Fin 5) → Fin P4 × (Fin 32 → Bool)
  | none => (bottom, fun _ => true)
  | some m => if m = 4 then (bottom, fun _ => false) else (.ofNat P4 (P ^ (3 - m.val)), fun _ => true)
def first : base.Attempt := (0, 0)
def second : base.Attempt := (0, 1)
/-- One place with the offset `u`, for the reported value 0. -/
def single (u : ℝ) : Request := ⟨bottom, 2, 1, fun _ => u, by norm_num, by norm_num⟩
/-- The adversary reads the five matrices, takes away the mask of its guess `g`, and tests the symbol. -/
def probe (k : Option (Fin 5)) (g : Fin 5 → LockSecret) (test : Symbol → Bool) : Caller (Call.Reply base) := fun _ =>
  .ask (.challenge first (some (aimed k))) fun
    | some (w, some a) => do
      let B ← each 5 fun j => call (Call.oracle (.inr ⟨(first, base.hash (w a.pick)), lockTag j 0⟩))
      .ask (.lock first (single (-mask B g (a.delta bottom) (a.rejected bottom) 0))) fun y =>
        pure (y.any fun y => test (y (0 : Fin 1)))
    | _ => pure false
/-- Each kind of attempt gets its answer in both games and under each reduction. -/
def Reaches : Prop := ∀ k g,
  (∀ j, let a : Picked := ⟨j, (aimed k).1, (aimed k).2⟩; lead (a.delta bottom) (a.rejected bottom) = k) ∧
  let A := probe k g fun _ => true
  Law.Calls Call.isOracle (A ()) 5 ∧ (real base).chance A = 1 ∧ (ideal base).chance A = 1 ∧
    (∀ m b, (problem base.N b).chance ((reduction base m).run A) = 1) ∧ advantages base A = 0
/-- A lock before the challenge, a second challenge, a second lock and a lock with no choice. -/
def rules : Caller (Call.Reply base) := fun _ =>
  .ask (.lock first (single 0)) fun y₀ => .ask (.challenge first (some (aimed none))) fun w₁ =>
  .ask (.challenge first none) fun w₂ => .ask (.lock first (single 0)) fun y₁ => .ask (.lock first (single 0)) fun y₂ =>
  .ask (.challenge second none) fun w₃ => .ask (.lock second (single 0)) fun y₃ =>
  pure (y₀.isNone && w₁.isSome && w₂.isNone && y₁.isSome && y₂.isNone && w₃.isSome && y₃.isNone)
def Refuses : Prop := (real base).chance rules = 1 ∧ (ideal base).chance rules = 1
/-- With a cap of one attempt, a second one is refused. -/
def Capped : Prop := let S : Setting := { base with cap := 1 }
  let A : Caller (Call.Reply S) := fun _ => .ask (.challenge first none) fun w₁ => .ask (.challenge second none) fun w₂ =>
    pure (w₁.isSome && w₂.isNone)
  S.Fits ∧ (real S).chance A = 1 ∧ (ideal S).chance A = 1
/-- A quantum adversary with one call at a matrix meets the hypothesis of `HidesQuantum`, and its lock is answered. -/
def Layered : Prop := ∀ k g, ∃ (A : Quantum.Attacker Unit (Call base) (Call.Reply base) Bool) (c : Cell base),
  A.Caps Call.isOracle 1 1 1 5 ∧ A.shadow () = (.ask (.oracle (.inr c)) fun _ => probe k g (fun _ => true) ()) ∧
    (real base).chance A.shadow = 1 ∧ (ideal base).chance A.shadow = 1
/-- An adversary that knows the secrets sees the symbol 1 far more often in the real game than on a shut lock of the ideal
game, and the gap passes the oracle term of the bound. With `g_4` cut, an adversary that knows nothing sees the same gap on
a rejected attempt. -/
def Tells : Prop := let one : Symbol → Bool := (· = 1)
  (∀ g k, 1 / 200 ≤ (real base (pure g)).chance (probe k g one)) ∧
  (∀ g k, (ideal base).chance (probe (some k) g one) = 1 / 2048) ∧ (∀ g, 1 / 200 ≤ (ideal base).chance (probe none g one)) ∧
  1 / 200 ≤ (real base (secrets.map (update · 4 0))).chance (probe (some 4) 0 one) ∧
  1 / 2048 + 2 * (((5 : ℕ) + base.cap) * base.cap * mass) < 1 / 200
/-- If no digit named a matrix, one matrix would have to serve all false digits. No matrix holds two samples, and one that
holds a sample adds it at one false digit and not at another. -/
def Unnamed : Prop :=
  (∀ u u' : ZP, ¬ ∃ f : LockMatrix → LockMatrix → LockMatrix, ∀ A A', u • f A A' = A ∧ u' • f A A' = A') ∧
  ∀ m : Fin 5, m ≠ 4 → ∃ (a : Picked) (v₁ v₂ : Fin P4) (B : Fin 5 → LockMatrix) (g : Fin 5 → LockSecret) (x : LockPlace),
    let adds (v' : Fin P4) := Whole (mask B g (a.delta v') (a.rejected v') x -
      mask B (update g m 0) (a.delta v') (a.rejected v') x - (lockDot (B m x.divNat) (fun k => (g m k : ZP)) x.modNat).val / P)
    lead (a.delta v₁) (a.rejected v₁) = some m ∧ lead (a.delta v₂) (a.rejected v₂) = some m ∧ adds v₁ ∧ ¬ adds v₂
/-- With the fractional part always 0, a uniform sample leaves the symbol uneven. -/
def Coarse : Prop := ((unif (Fin 1 × ZP)).bind fun w => noisyMod 1 (0 + (gridPoint w.1 + w.2.val) / P)) ≠ unif Symbol
def Ternary : Prop := ternary 0 = 1 / 2 ∧ ternary 1 = 1 / 4 ∧ ternary (-1) = 1 / 4
def All : Prop := Met ∧ Reaches ∧ Refuses ∧ Capped ∧ Layered ∧ Tells ∧ Unnamed ∧ Coarse ∧ Ternary
end Graupel.Lock.Witness
