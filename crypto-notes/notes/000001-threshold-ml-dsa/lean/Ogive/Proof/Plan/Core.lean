import Ogive.Statement
import Common.Hops.Main
import Common.Tools.Mean
/-! # The core: one attempt as two laws, what a form must give, the games and the steps -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop Real
open Finset hiding image
open scoped ENNReal
open Rime (Challenge Cells)
open Rime.Constants (wide Good ec onCoset)
open RimeCapped (coin sure)
variable {ρ : Row} {M : Model ρ} {β : Type}

/-! ## The table at 48 bytes -/
abbrev Table := Seed → Out
def base (g : Table) (y : Bytes) : P Out := if y.length = 48 then pure (g fun i => y.getD i 0) else call y
def Table.at (g : Table) (o : Out) : Challenge := sampleInBall (g fun i => o (i.castLE (by decide)))
/-- The pick from eight values under a table. -/
def pickAt (f : Form) (g : Table) (t : Vec 6 Fq) (C : Cells) (o : Fin 8 → Out) : Option Pick :=
  (ρ.choose f t C fun j => g.at (o j)).map fun j => ⟨take 48 (o j), g.at (o j)⟩
/-- A challenge that steering can pick. -/
def Picked (ρ : Row) (f : Form) (c : Challenge) : Prop :=
  ∃ (t : Vec 6 Fq) (C : Cells) (o : Fin 8 → Out) (j : Fin 8), ρ.choose f t C (fun j => sampleInBall (o j)) = some j ∧ c = sampleInBall (o j)

/-! ## One attempt -/
section
variable (Λ : Laws M) (A : Mat) (g : Table) (r : M.Rest) (s : Pair) (star : Vec 6 Fq) (k : M.Kind) (x : M.Known) (off : ρ.Wrap)
/-- The real attempt, with its tuple drawn at the completion. -/
def realPlan : PMF (Plan M) := do
  let y ← each 3 fun i => if i ∈ M.hidden k then Λ.nonce A else pure 0
  let v (i : Fin 3) : ρ.Value := if i ∈ M.hidden k then ρ.value (image A (y i)) else 0
  let w := M.sum A k x off v
  let u ← M.shift; let o ← unif (Fin 8 → Out)
  let p := u.bind fun u => pickAt (ρ := ρ) M.f g (vector A s r) (Sim.cellsAt (ρ := ρ) A w u) o
  let b ← p.elim (pure false) fun p => Λ.verdict A r s k x p.c y
  pure ⟨v, w, u, o, p, if b then p.map fun p => (∑ i, y i).1 + scale p.c s.1 else none⟩
/-- The ideal attempt: uniform values, a coin, and a response on its coset. -/
def idealPlan : PMF (Plan M) := do
  let v ← Sim.values (M.hidden k); let w := M.sum A k x off v
  let u ← M.shift; let o ← unif (Fin 8 → Out)
  let p := u.bind fun u => pickAt (ρ := ρ) M.f g (star + image A (M.rest r)) (Sim.cellsAt (ρ := ρ) A w u) o
  let z ← p.elim (pure none) fun p => do
    let b ← coin (M.rate A r k x p.c)
    let z ← onCoset A (wide #(M.hidden k) ρ.V (M.centre r k p.c)) (scale p.c star + ∑ i ∈ M.hidden k, ρ.point (v i))
    pure (if b then some z.1 else none)
  pure ⟨v, w, u, o, p, z⟩
/-- The chance that a uniform trial with the shift u passes. -/
def passes (u : Vec 5 ℤ) : ℝ≥0∞ := mean (Sim.values (M.hidden k)) fun v => mean (unif (Fin 8 → Out)) fun o =>
  (pickAt (ρ := ρ) M.f g (star + image A (M.rest r)) (Sim.cellsAt (ρ := ρ) A (M.sum A k x off v) u) o).elim 0 fun p => .ofReal (M.rate A r k x p.c)
end
/-- All of P but a mass of at most cut has a moment of order α of at most gain against Q. -/
def Stake (α : ℝ) (P Q : PMF β) (cut gain : ℝ≥0∞) : Prop :=
  ∃ w : β → ℝ≥0∞, (∀ b, w b ≤ P b) ∧ 1 ≤ ∑' b, w b + cut ∧ ∑' b, w b ^ α * Q b ^ (1 - α) ≤ gain

/-! ## What a form gives -/
/-- The premises on exact laws. Even is the condition on the table. -/
structure Sound (M : Model ρ) (Λ : Laws M) (Even : Table → Prop) (α εc G δ : ℝ) : Prop where
  row : 1183 ^ 2 < ρ.V ∧ ρ.Gridded
  shift : ∃ out, M.shift = unless' out (boxInt 5 (-4) 8)
  lead : ∀ k, M.lead k ∈ M.hidden k
  rate : ∀ A r k x c, 0 ≤ M.rate A r k x c ∧ M.rate A r k x c ≤ 1
  signs : 1 < α ∧ 0 ≤ εc ∧ 1 ≤ G ∧ 0 ≤ δ
  stake : ∀ A g r s k, Good A → Even g → M.check r s → ∃ (cut : M.Known → ℝ≥0∞) (gain : M.Known → ℝ), (∀ x, 1 ≤ gain x) ∧
    mean M.known cut ≤ .ofReal εc ∧ mean M.known (fun x => .ofReal (gain x)) ≤ .ofReal G ∧
    ∀ x off, Stake α (realPlan Λ A g r s k x off) (idealPlan A g r (image A s) k x off) (cut x) (.ofReal (gain x))
  ends : ∀ A g r s k, Good A → Even g → M.check r s → ∃ r₀ : M.Known → ℝ, (∀ x, 0 ≤ r₀ x ∧ r₀ x ≤ 1) ∧
    (∀ x off u, passes A g r (image A s) k x off u ≠ 0 → .ofReal (r₀ x) ≤ passes A g r (image A s) k x off u) ∧
    mean M.known (fun x => .ofReal ((1 - r₀ x / (8 * ec)) ^ M.trials)) ≤ .ofReal δ
/-- The laws Λ lie near the laws Λ', whose piece has the law χ. An attempt has at most h hidden groups. -/
structure Nearby (Λ Λ' : Laws M) (χ : PMF Pair) (h : ℕ) (δp δn δv : ℝ) : Prop where
  piece : (∃ x, some x ∈ Λ.piece.support) ∧ Λ'.piece = some <$> χ ∧ Close δp (sure Λ.piece) χ
  few : ∀ k, #(M.hidden k) ≤ h
  nonce : ∀ A, Good A → Close δn (Λ.nonce A) (Λ'.nonce A)
  verdict : 0 ≤ δv ∧ ∀ A r s k x c y, Good A → M.check r s → Picked ρ M.f c → (∀ i ∈ M.hidden k, y i ∈ (Λ.nonce A).support) →
    Close δv (Λ.verdict A r s k x c y) (Λ'.verdict A r s k x c y)

/-! ## The games -/
/-- The seed and matrix, the table and the hidden piece. -/
structure Start where (a : Rho × Mat) (g : Table) (s : Pair)
def start (χ : PMF Pair) : PMF Start := do pure ⟨← unif _, ← unif _, ← χ⟩
abbrev Play (M : Model ρ) := Game (Rho × Mat) (Call.Reply (M := M)) (Bytes × Sig)
/-- The reply of a game that is lost. -/
def Call.stuck : (c : Call M) → c.Reply | .hash _ => 0 | .deal _ | .toss _ | .complete .. | .place .. | .release _ => none
/-- The call is no first deal on a bad matrix, an uneven table or pieces that fail a check. -/
def Fair (Even : Table → Prop) (w : Start) (dealt : Bool) : Call M → Prop
  | .deal r => dealt ∨ Good w.a.2 ∧ Even w.g ∧ M.check r w.s
  | _ => True
/-- A game from a host on the table. If guard holds, it is lost from a call on that is not fair. -/
def onTable {σ : Type} (Even : Table → Prop) (χ : PMF Pair) (guard : Bool) (first : σ) (dealt : σ → Bool)
    (host : Start → (c : Call M) → σ → P (c.Reply × σ)) (last : Start → Bytes × Sig → σ → P Bool) : Play M :=
  .on (fun _ : Bytes => unif Out) ((fun w => (w.a, w, some first)) <$> sample (start χ))
    (fun c (w, o) => (o.filter fun s => guard → Fair Even w (dealt s) c).elim (pure (c.stuck, w, none)) fun s =>
      (fun y => (y.1, w, some y.2)) <$> host w c s)
    fun o (w, s) => s.elim (pure false) (last w o)
variable (Even : Table → Prop) (χ : PMF Pair)
/-- The core on the table. -/
def strict (Λ : Laws M) : Play M := onTable Even χ true (⟨none, [], []⟩ : State M) (·.key.isSome)
  (fun w c σ => (answer Λ w.a.2 w.s c σ).via (base w.g))
  fun w o σ => σ.key.elim (pure false) fun r => forged (base w.g) (.of w.a (vector w.a.2 w.s r)) σ.placed o
/-- The simulator's answers, where a completion takes its plan from pl. -/
def Sim.answerBy (A : Mat) (hash : Bytes → P Out) (img : M.Rest → Vec 6 Fq) (pl : M.Rest → M.Kind → M.Known → ρ.Wrap → P (Option (Plan M))) :
    (c : Call M) → Sim.State M → P (c.Reply × Sim.State M)
  | .complete j off, σ => match σ.key, σ.attempts[j]? with
    | some (r, _), some (k, x, .tossed) => (·.elim (none, { σ with attempts := σ.attempts.set j (k, x, .placed none), lost := true }) fun p =>
        (some p.v, { σ with attempts := σ.attempts.set j (k, x, .planned p) })) <$> pl r k x off
    | _, _ => pure (none, σ)
  | c, σ => Sim.answer A hash img c σ
def Sim.last (hash : Bytes → P Out) (a : Rho × Mat) (o : Bytes × Sig) (σ : Sim.State M) : P Bool := σ.key.elim (pure false) fun k =>
  (· && !σ.lost) <$> forged (Sim.read hash σ) (.of a (k.2 + image a.2 (M.rest k.1))) σ.placed o
/-- Plans are drawn from a law at the completion. -/
def planned (pl : Start → M.Rest → M.Kind → M.Known → ρ.Wrap → PMF (Plan M)) : Play M :=
  onTable Even χ true Sim.start (·.key.isSome)
    (fun w => Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s) fun r k x off => some <$> sample (pl w r k x off))
    fun w => Sim.last (base w.g) w.a
def tupled (Λ : Laws M) : Play M := planned Even χ fun w r => realPlan Λ w.a.2 w.g r w.s
def ideal (M : Model ρ) : Play M := planned Even χ fun w r => idealPlan w.a.2 w.g r (image w.a.2 w.s)
/-- The simulator on the true image. -/
def looped (M : Model ρ) : Play M := onTable (fun _ => True) χ false Sim.start (·.key.isSome)
  (fun w => Sim.answer w.a.2 (base w.g) fun _ => image w.a.2 w.s) fun w => Sim.last (base w.g) w.a
/-- The chance that the distinguisher accepts a uniform image. -/
def keyless (B : Caller M) : ℝ := World.rom.Pr do let a ← sample (unif (Rho × Mat)); toKey B a (← sample (unif _))

/-! ## The steps, with the games numbered as in section 2 of proofs/ogive.md -/
/-- The table is drawn whole, the piece is a draw that does not fail, and a bad matrix or table loses. -/
def Starts : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) (Even : Table → Prop) (dA dE : ℝ) B, (∃ x, some x ∈ Λ.piece.support) →
  chance (unif Mat) (¬ Good ·) ≤ dA → chance (unif Table) (¬ Even ·) ≤ dE →
  (game Λ).chance B ≤ dA + dE + (strict Even (sure Λ.piece) Λ).chance B
/-- Exact draws (Game 7). -/
def Exacts : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ Λ' : Laws M) Even χ h δp δn δv B, Nearby Λ Λ' χ h δp δn δv →
  (strict Even (sure Λ.piece) Λ).chance B ≤ exp (δp + M.cap * (h * δn + δv)) * (strict Even χ Λ').chance B ^ (1 - 1 / 2 ^ 14 : ℝ)
/-- The tuple is drawn at the completion (Game 8). -/
def Tuples : Prop := FreshInputs → ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) Even χ (B : Caller M) (n : ℕ),
  (∃ out, M.shift = unless' out (boxInt 5 (-4) 8)) → (∀ a, Law.Calls Call.isHash (B a) n) →
  (strict Even χ Λ).chance B ≤ M.cap * (n + 8 * M.cap) / 2 ^ 830 + (tupled Even χ Λ).chance B
/-- The cut and the ideal test (Games 9 and 10). -/
def Rejects : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) Even χ α εc G δ B, Sound M Λ Even α εc G δ →
  (tupled Even χ Λ).chance B ≤ M.cap * εc + G ^ (M.cap / α : ℝ) * (ideal Even χ M).chance B ^ (1 - 1 / α)
/-- The challenge comes first (Game 11). -/
def Loops : Prop := GridDraws → ∀ (ρ : Row) (M : Model ρ) (Λ : Laws M) Even χ α εc G δ B, Sound M Λ Even α εc G δ →
  (ideal Even χ M).chance B ≤ ec ^ (2 * M.cap) * ((looped χ M).chance B + M.cap * (δ + if ρ.L = 0 then 0 else (M.trials / 2 ^ 700 : ℝ)))
/-- MLWE (Game 12). -/
def Keys : Prop := ∀ (ρ : Row) (M : Model ρ) χ (B : Caller M), (looped χ M).chance B = keyless B + World.rom.mlwe χ (toKey B)
/-- SelfTargetMSIS. -/
def Solves : Prop := ∀ (ρ : Row) (M : Model ρ) (B : Caller M), keyless B ≤ World.rom.stmsis65 (toTarget B)
/-- All steps together. -/
def Bound : Prop := ∀ (ρ : Row) (M : Model ρ) (Λ Λ' : Laws M) Even χ (h n : ℕ) (α εc G δ δp δn δv dA dE ε₂ ε₃ : ℝ) (B : Caller M),
  Nearby Λ Λ' χ h δp δn δv → Sound M Λ' Even α εc G δ → chance (unif Mat) (¬ Good ·) ≤ dA → chance (unif Table) (¬ Even ·) ≤ dE →
  (∀ a, Law.Calls Call.isHash (B a) n) → M.cap * (n + 8 * M.cap) / 2 ^ 830 ≤ ε₂ →
  M.cap * (δ + if ρ.L = 0 then 0 else (M.trials / 2 ^ 700 : ℝ)) ≤ ε₃ → (game Λ).chance B ≤ dA + dE + exp (δp + M.cap * (h * δn + δv)) *
    (ε₂ + M.cap * εc + G ^ (M.cap / α : ℝ) * (ec ^ (2 * M.cap) * (World.rom.mlwe χ (toKey B) +
      World.rom.stmsis65 (toTarget B) + ε₃)) ^ (1 - 1 / α)) ^ (1 - 1 / 2 ^ 14 : ℝ)
end Ogive.Core
