import Glaze.Committees.Statement.Attempt
/-! # The core: Games 5 and 7 to 12 and the end

The *core* holds the hidden piece, the nonces, pads and dithers of the hidden groups, and the numbers E. It starts where Lemmas 2 and 3 end, with an ideal key, ideal pools and
attempts that wait for their completion. The caller stands for the adversary with all that the known values give. deal names the other pieces, toss starts an attempt and
shows the coins of the known groups, and complete names μ and what else the opened sum holds, *before* the images show. It shows the images of the hidden nonces, the pick and
the residue v, and release shows the summed response if v passes.

The reductions are those of Ogive's core (Ogive/Statement/Core) with the shift zero and the rate q. They run the caller through relay, which draws v once the
simulator has said whether the attempt passes. -/
noncomputable section
namespace Glaze.Committees
open Classical Finset Function Common Real Ogive
open Ogive.Three (Kind Known Sound hiddenSet knownCount triple Hidden Errors)
open Ogive.Core (State Stage vector forged)
open Rime (Challenge)
open Rime.Constants (ec Good)
open AllLive (Filter)
variable (Γ : Setting) (τ : Test)

/-- The coins of the nonce and the noise of each group, as a toss shows them. -/
def coins : PMF (Known Γ) := (Three.model Γ).known
/-- Ogive's model of three signers, with no shift and the rate q. The numbers T and team of the setting and the draws of pads and shifts are not read. -/
abbrev model : Core.Model Γ.ρ where
  f := .three
  Rest := Γ.Party → Pair
  Kind := Kind Γ
  Known := Known Γ
  cap := Γ.Qa
  trials := 2 ^ 20
  rest := (Three.model Γ).rest
  check := (Three.model Γ).check
  known := coins Γ
  hidden S := hiddenSet S.1
  lead S := Three.last S.1
  shift := pure (some 0)
  mix := (Three.model Γ).mix
  rate A r S x c := if Sound A S.1 x then rate Γ.ρ τ #(hiddenSet S.1) (knownCount A r S.1 x c) else 0
  centre := (Three.model Γ).centre
/-- The laws that read a secret: of the piece, of a nonce, and of the count of a group. -/
structure Laws where (piece : PMF (Option Pair)) (nonce : Mat → PMF Pair) (count : Pair → Challenge → Pair → PMF ℤ)
/-- The laws of the samplers, given that the draws of a hidden group do not fail. -/
def sampled : Laws := ⟨Γ.D.piece, Γ.D.nonceLaw, Γ.D.countLaw⟩

inductive Call (Γ : Setting)
  | hash (y : Bytes) | deal (r : Γ.Party → Pair) | toss (k : Kind Γ) | complete (j : ℕ) (off : Γ.ρ.Wrap) (mu : Bytes) | release (j : ℕ)
variable {Γ}
abbrev Call.Reply : Call Γ → Type
  | hash _ => Out | deal _ => Option (Vec 6 Fq) | toss _ => Option (Known Γ)
  | complete .. => Option ((Fin 3 → Γ.ρ.Value) × Option Pick × Option Γ.ρ.Circle) | release _ => Option (Vec 5 ℤ)
def Call.isHash : Call Γ → Bool | hash _ => true | _ => false
abbrev Caller (Γ : Setting) := Rho × Mat → Prog (Call Γ) Call.Reply (Bytes × Sig)

/-! ## The game -/
section
variable (Λ : Laws) (A : Mat) (s : Pair)
/-- The residue v = E - n, for the nonces y of the hidden groups. There is none if a draw of a known group failed. -/
def opens (r : Γ.Party → Pair) (k : Kind Γ) (x : Known Γ) (c : Challenge) (y : Fin 3 → Pair) : PMF (Option Γ.ρ.Circle) :=
  if Sound A k.1 x then do
    let n ← each 3 fun g => if Hidden k.1 g then Λ.count (y g) c (triple (update r Γ.u s) k.1 g) else pure 0
    let E ← Γ.D.kit
    pure (some ((E - (knownCount A r k.1 x c + ∑ g, n g) : ℤ) : Γ.ρ.Circle))
  else pure none
def answer : (c : Call Γ) → State (model Γ τ) → P (c.Reply × State (model Γ τ))
  | .hash y, σ => (·, σ) <$> call y
  | .deal r, σ => pure (if σ.key.isSome then (none, σ) else (some (image A s), { σ with key := some r }))
  | .toss k, σ => if σ.key.isSome ∧ σ.attempts.length < Γ.Qa then
      (fun x => (some x, { σ with attempts := σ.attempts ++ [(k, x, .tossed)] })) <$> sample (coins Γ) else pure (none, σ)
  | .complete j off mu, σ => match σ.key, σ.attempts[j]? with
    | some r, some (k, x, .tossed) => if mu.length = 64 then do
        let y ← sample (each 3 fun g => if g ∈ hiddenSet k.1 then Λ.nonce A else pure 0)
        let w (g : Fin 3) : Γ.ρ.Value := if g ∈ hiddenSet k.1 then Γ.ρ.value (image A (y g)) else 0
        let p ← Γ.ρ.steer .three call A (vector (M := model Γ τ) A s r) mu ((model Γ τ).sum A k x off w) 0
        let v ← sample (p.elim (pure none) fun p => opens Λ A s r k x p.c y)
        let next : Stage := if ∃ u ∈ v, τ.Passes u then p.elim .done fun p => .passed ((∑ g, y g).1 + scale p.c s.1) else .done
        pure (some (w, p, v), { σ with attempts := σ.attempts.set j (k, x, next), placed := mu :: σ.placed })
      else pure (none, σ)
    | _, _ => pure (none, σ)
  | .release j, σ => pure (match σ.attempts[j]? with | some (_, _, .passed z) => some z | _ => none, σ)
/-- The game. A win is a signature whose μ is that of no completed attempt. It needs a draw of the piece that does not fail, and the key checks on all shares. -/
def game : Game (Rho × Mat) (Call.Reply (Γ := Γ)) (Bytes × Sig) :=
  .on (fun _ : Bytes => unif Out)
    (do let a ← sample (unif (Rho × Mat)); let s ← sample Λ.piece; pure (a, a, s, (⟨none, [], []⟩ : State (model Γ τ))))
    (fun c (a, s, σ) => (fun r => (r.1, a, s, r.2)) <$> answer τ Λ a.2 (s.getD 0) c σ)
    fun o (a, s, σ) => match s, σ.key with
      | some s, some r => (· && decide ((model Γ τ).check r s)) <$> forged call (.of a (vector (M := model Γ τ) a.2 s r)) σ.placed o
      | _, _ => pure false
end

/-! ## The reductions -/
/-- The draw of v from 𝒬, given whether it passes. It gives none where 𝒬 aborts, and the run goes on. This draw and the rate q are sums over a normal law on under 1,000 values.
A table serves for both, and its precision has no term in the bound. The known counts come from the program of the setting, whatever it costs. -/
def redraw (A : Mat) (r : Γ.Party → Pair) (k : Kind Γ) (x : Known Γ) (c : Challenge) (b : Bool) : PMF (Option Γ.ρ.Circle) :=
  if Sound A k.1 x then Option.map (↑) <$> given (shownLaw Γ.ρ τ #(hiddenSet k.1) (knownCount A r k.1 x c)) fun v => (∃ u ∈ v, τ.Inside u) ↔ b
  else pure none
/-- The known pieces and the known coins of each attempt. -/
structure Memo (Γ : Setting) where (rest : Option (Γ.Party → Pair)) (seen : List (Kind Γ × Known Γ))
/-- Each call, through calls of Ogive's core. -/
def relay (A : Mat) : (c : Call Γ) → Memo Γ → Prog (Core.Call (model Γ τ)) Core.Call.Reply (c.Reply × Memo Γ)
  | .hash y, m => (·, m) <$> call (Core.Call.hash y)
  | .deal r, m => (·, { m with rest := m.rest.or (some r) }) <$> call (Core.Call.deal r)
  | .toss k, m => (fun x => (x, { m with seen := m.seen ++ x.toList.map (k, ·) })) <$> call (Core.Call.toss k)
  | .complete j off mu, m => match m.rest, m.seen[j]? with
    | some r, some (k, x) => if mu.length = 64 then do
        (← call (Core.Call.complete j off)).elim (pure (none, m)) fun w => do
          (← call (Core.Call.place j mu)).elim (pure (none, m)) fun (_, p, b) => do
            let v ← sample (p.elim (pure none) fun p => redraw τ A r k x p.c b)
            pure (some (w, p, v), m)
      else pure (none, m)
    | _, _ => pure (none, m)
  | .release j, m => (·, m) <$> call (Core.Call.release j)
def relayed (B : Caller Γ) : Core.Caller (model Γ τ) := fun a => (·.1) <$> (B a).serve (relay τ a.2) ⟨none, []⟩
/-- The advantages of the two reductions. On stock pieces both are instances of ML-DSA-65. -/
def keyTerm (B : Caller Γ) : ℝ := World.rom.mlwe Γ.ρ.dist.exact (Core.toKey (relayed τ B))
def targetTerm (B : Caller Γ) : ℝ := World.rom.stmsis65 (Core.toTarget (relayed τ B))

/-! ## The terms -/
section
variable (Γ) (δ : Errors) (Qh : ℕ)
/-- The premise on draws, at the divergences of a piece, a nonce and a count, and the excess ε_E. The last part serves the step from exact scores to the streams of known groups. -/
structure Near : Prop where
  draws : Γ.D.Near Γ.ρ δ.piece δ.nonce
  count : (∃ ξ, some ξ ∈ Γ.D.noise.support) ∧ ∀ A x y o X, Γ.D.nonce A x = some y → Filter (sampleInBall o) → Γ.ρ.Passes X →
    Close δ.count (Γ.D.countLaw y (sampleInBall o) X) (Γ.ρ.exactCount y (sampleInBall o) X)
  number : 0 ≤ δ.kit ∧ RatioLe (.ofReal (1 + δ.kit)) Γ.D.kit (ideal Γ.ρ τ)
  small : δ.nonce + δ.count ≤ 1 / 2 ^ 70
def ε₂ : ℝ := Γ.Qa * ec * (Qh + 8 * Γ.Qa) / 2 ^ 6000
def ε₃ : ℝ := Γ.Qa / 2 ^ 197
/-- ε_core, for the advantages key against MLWE and target against SelfTargetMSIS. Ω is taken on exact scores, and the factor 1.01 carries it to the streams. -/
def coreTerm (key target : ℝ) : ℝ := ε₂ Γ Qh + Three.εcut Γ + ((1 + δ.kit) * ec ^ 6) ^ Γ.Qa * (1 + 1.21 * (1.01 * Γ.ρ.omega τ.α τ.cut)) ^ (Γ.Qa / τ.α) *
  (ec ^ (2 * Γ.Qa) * (key + target + ε₃ Γ)) ^ (1 - 1 / τ.α)
/-- ε_A + e^Λs ε_core^(1 - 2^-14), where Λs is the divergence of the piece plus 3 Q_a times those of a nonce and a count. -/
def bound (key target : ℝ) : ℝ := Three.εA + exp (Three.Λs Γ δ) * coreTerm Γ τ δ Qh key target ^ (1 - 1 / 2 ^ 14 : ℝ)
end

/-! ## The claims -/
/-- **Game 8.** For exact hidden nonces on a good matrix, on cells with V above 1,183², given high bits are among the eight candidates of Steer with a chance of at most
e_s 2^-6000, whatever else the sum holds, if it is fixed before the images. -/
def FreshInputs : Prop := ∀ (Γ : Setting) τ A, Γ.ρ.L = 0 → 1183 ^ 2 < Γ.ρ.V → Good A → ∀ (k : Kind Γ) x off w1,
  chance (each 3 fun g => if g ∈ hiddenSet k.1 then Γ.ρ.exactNonce A else pure 0) (fun y => ∃ j, (Rime.cells A Γ.ρ.hid
    ((model Γ τ).sum A k x off fun g => if g ∈ hiddenSet k.1 then Γ.ρ.value (image A (y g)) else 0)).w1 j = w1) ≤ ec / 2 ^ 6000
/-- **Lemmas 4 to 7 as games:** Games 5 and 7 to 12 of Table 1, and the end. -/
def CoreStep : Prop := ∀ (Γ : Setting) τ δ, Fit Γ.ρ τ → Near Γ τ δ → ∀ (B : Caller Γ) Qh, (∀ a, Law.Calls Call.isHash (B a) Qh) →
  (game τ (sampled Γ)).chance B ≤ bound Γ τ δ Qh (keyTerm τ B) (targetTerm τ B)
/-- The calls of the hash by both reductions, up to 2^94 + 6 more than those of the caller at 2^70 attempts. Work is not counted, and the mean of about nine trials is not claimed. -/
def Hosts : Prop := ∀ (Γ : Setting) τ (B : Caller Γ) Qh, (∀ a, Law.Calls Call.isHash (B a) Qh) → ∀ a t,
  Law.Calls (fun _ => true) (Core.toKey (relayed τ B) a t) (Qh + 2 ^ 24 * Γ.Qa + 6) ∧
    Law.Calls (fun _ => true) (Core.toTarget (relayed τ B) a t) (Qh + 2 ^ 24 * Γ.Qa + 6)
/-- On stock pieces the advantage against MLWE is, by definition, that against the instance of ML-DSA-65. -/
def Stock : Prop := ∀ (Γ : Setting) τ (B : Caller Γ), Γ.ρ.dist = .uniform → keyTerm τ B = World.rom.mlwe65 (Core.toKey (relayed τ B))
end Glaze.Committees
