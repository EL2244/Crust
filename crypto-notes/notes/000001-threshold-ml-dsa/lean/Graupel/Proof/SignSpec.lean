import Graupel.Statement.Reductions.SignAttempts
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Layer Gains Nothing Closed Sends odds onBelow)
open Graupel (RealPair chance)
variable {Q S : Type} {R : Q → Type} (C : Caps) (E : Engine)

def asked (secret : PMF S) (answer : S → (x : Q) → PMF (R x)) : Game Unit R Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample secret)
    (fun x s => (·, s) <$> sample (answer s x)) fun b _ => pure b
def gap (Γ : Bool → Game Unit R Bool) (P : Prog Q R Bool) : ℝ := |(Γ true).chance (fun _ => P) - (Γ false).chance fun _ => P|
def blocks (real : Bool) : Game Unit (fun _ : Unit => Streams × E.Block) Bool :=
  asked (unif GeneratorSeed) fun K _ => (unif Streams).bind fun α => (if real then pure (E.generate K α) else E.dist).map (α, ·)

def completes (shot : E.Shot) : Game Unit Rejection.Call.Reply Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure ((), ([] : List E.Block), ([] : List (ℕ × Fin 7)))) (fun
    | .inl nb, s => if s.1.length + nb < C.blocks then
        (fun b => ((), s.1 ++ List.ofFn b, s.2)) <$> sample (each (nb + 1) fun _ => E.dist) else pure ((), s)
    | .inr x, s => match s.1[x.no]? with
      | some b => if (x.no, x.k) ∉ s.2 ∧ s.2.length < C.tries ∧ GoodChallenge x.c ∧ WideEnough x.dev then
          (fun v => (some v, s.1, (x.no, x.k) :: s.2)) <$> sample (shot b x.k x.c x.dev x.u)
        else pure (none, s)
      | none => pure (none, s)) fun b _ => pure b
def flags (law : PMF (Fin 128 → ℝ)) (N : ℕ) : Game Unit (fun _ : Challenge => Option (Fin P4 × Bool)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) ((fun r => ((), r, 0)) <$> sample law)
    (fun c s => if s.2 < N ∧ GoodChallenge c then (fun v => (some v, s.1, s.2 + 1)) <$> sample (E.flag s.1 c) else pure (none, s))
    fun b _ => pure b
structure Constants where (CG est eγ Fρ eK : ℝ)
def printed : Constants := ⟨2 ^ (0.115 : ℝ), 2 ^ (-130.7 : ℝ), 1 / 2 ^ 200, 2 ^ (0.0001 : ℝ), 2 ^ (-212.6 : ℝ)⟩
structure Premises (L : Constants) : Prop where
  (signs : 0 ≤ L.CG ∧ 0 ≤ L.est ∧ 0 ≤ L.eγ ∧ 0 ≤ L.Fρ ∧ 0 ≤ L.eK) (grid : 11 ≤ C.bits)
  theoremG : ∀ s ∈ testedKey.support, ∀ γ ∈ (roundedGamma (E.centre s)).support, ∀ B, (completes C E (E.shot s γ)).chance B ≤
    L.CG * (completes C E (E.mock (E.rounding s γ))).chance B ^ (1 - 1 / 450 : ℝ) + L.est
  gamma : ∀ a B, (flags E ((roundedGamma a).map fun γ k => γ k - a k) C.tries).chance B ≤
    L.eγ + L.Fρ * (flags E (gridGaussian C.bits) C.tries).chance B
  one : ∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + .ofReal L.eK

def own : ℕ := 36 * C.tries + C.blocks + 6
def eTau : ℝ := 1 / 2 ^ 512
def eName : ℝ := 1 / 2 ^ 384
def eCell : ℝ := 1 / 2 ^ 5359
def eSeed : ℝ := 1 / 2 ^ 256
def eSmooth : ℝ := 1 / 2 ^ 200
def eApart : ℝ := 1 / 2 ^ 4400
def phi : ℝ := (1 + 1 / 2 ^ 240) / (1 - 1 / 2 ^ 240)
def coring (k : Holder × GeneratorSeed) : Code Mid.Ans Mid.Ans E.Block Batch Dig Unit :=
  real C E (fun z => call (Sum.inl z)) (fun _ => call) (batch C E (fun z => call (Sum.inr z)) k.2) k.1
variable (L : Constants) (v : Gains)
def xb : ℝ := v.freshX 1 (own C) C.tries eCell + 2 * v.freshX 1 (own C) C.tries Lock.mass + v.hideX 1 (own C) eSeed +
  (2 * v.freshX 1 (own C) C.blocks eTau + v.freshX 1 (own C) C.blocks eName)
def eb : ℝ := v.freshE 1 (own C) C.tries eCell + 2 * v.freshE 1 (own C) C.tries Lock.mass + v.hideE 1 (own C) eSeed +
  (2 * v.freshE 1 (own C) C.blocks eTau + v.freshE 1 (own C) C.blocks eName) + (2 * eSmooth + eApart)

def Positive : Prop := ∀ k n m μ, 0 ≤ μ →
  0 ≤ v.freshX k n m μ ∧ 0 ≤ v.freshE k n m μ ∧ 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ
def Few {κ β : Type} (s : κ × Tries β × Marks) : Prop :=
  {z | s.2.2 z ≠ none}.encard ≤ (3 * s.2.1.blocks.length : ℕ) ∧ s.2.1.blocks.length ≤ C.blocks
def Small {κ β : Type} (s : κ × Tries β × Cover) : Prop :=
  {y | s.2.2 y ≠ none}.encard ≤ (16 * s.2.1.used.length : ℕ) ∧ s.2.1.used.length ≤ C.tries
def Shaped {I Q α I' Q' α' T : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool)
    (o' : Q' → Bool) (data : L.σ → T) (c : ℕ → ℕ) (Inv : L.σ → Prop) (w : ℕ) : Prop :=
  (∃ ans, L.Reads o o' data ans c) ∧ L.Steps o (Sum.elim o' fun _ => true) Inv w
end Graupel.Proof.Sign
