-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgPlan`.
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchSemDefs
open Common Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (V : Dealt)

def Kinds : Prop := (∀ n ∈ Icc 4 10, ∀ x ∈ claimsAt t n, x.mask = some false) ∧
  (claimsAt t 11).map (·.mask) = List.replicate (2 * attemptGroups t) none ++ List.replicate (242 * attemptGroups t) (some true)
def KindsAll : Prop := Each fun _ t => Kinds t

def aAt (e s : ℕ) : Fp := plainValue t e (atSlot t V s)
def betaAt (e s : ℕ) : Fp := given t false 3 e (atSlot t V s)
def deltaAt (e s : ℕ) : Fp := given t false 3 (roots t + e) (atSlot t V s)
def Rooted : Prop := ∀ e < roots t, ∀ s < t.slots, (aAt t V e s - betaAt t V e s) * (aAt t V e s + betaAt t V e s) = 0 ∧
  deltaAt t V e s * betaAt t V e s = 1
def truthAt (n j s : ℕ) : Fp := (claimsAt t n)[j]?.elim 0 (·.truth (atSlot t V s))
def leadAt (n p s : ℕ) : Fp := (leading t (γ 3) n)[p]?.elim 0 fun x => onPoints (read (atSlot t V s)) (x.pairs, x.l)
structure Masked : Prop where
  masked : ∀ n ∈ Icc 4 10, ∀ j < zeroed t n, ∀ s < t.slots, truthAt t V n j s = out t n j (atSlot t V s)
  mixed : ∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 5 p s =
    unmix (fun e => mixed t (p - p % polysPerUnit t + e % polysPerUnit t) (atSlot t V (e / polysPerUnit t))) (polysPerUnit t * s + p % polysPerUnit t)
  nx : ∀ p < polysPerVector t, ∀ s < t.slots, leadAt t γ V 6 p s = nonceSlot t (γ 3) p s (atSlot t V s)
  ties : ∀ j < 242 * attemptGroups t, ∀ s < t.slots, truthAt t V 11 (2 * attemptGroups t + j) s = (got t γ s (2 * attemptGroups t + j)).2 (atSlot t V s)
  u : MoulinHelped.Adaptive.Met V (spent t γ)
def Good : Prop := ∀ j < 2 * attemptGroups t, ∀ s < t.slots, truthAt t V 11 j s = (got t γ s j).1
def Splits : Prop := Each fun _ t => ∀ γ V, Shaped t γ →
  (Met t V (checked t γ) (spent t γ) ↔ Rooted t V ∧ Masked t γ V ∧ Good t γ V)
def Solvable : Prop := Each fun _ t => ∀ γ, Sized t → Shaped t γ → Kinds t → Kron → Test t γ 3 →
  ∃ (M : Finset (Bool × ℕ)) (fill : Dealt → Dealt), (∀ z ∈ M, Free t (γ 3) z.1 z.2 ∧ z.2 < 2 ^ 22) ∧
    (∀ e < roots t, ∀ s < t.slots, (false, t.slots * (rest t false + e) + s) ∉ M) ∧ (∀ n, t.slots * (count t false).1 ≤ n → (false, n) ∉ M) ∧
    (∀ j < 2816, (true, rest t true + j) ∉ M) ∧ (∀ n, top t true ≤ n → (true, n) ∉ M) ∧
    (∀ v v', (∀ b k, (b, k) ∉ M → v b k = v' b k) → fill v = fill v') ∧ (∀ v b k, (b, k) ∉ M → fill v b k = v b k) ∧
    (∀ v, Masked t γ (fill v)) ∧ ∀ v, Masked t γ v → fill v = v

def signAt (e s : ℕ) : Fp := aAt t V e s * deltaAt t V e s
def bitsAt (s g j : ℕ) : Bool := isOne (signAt t V (22 * polysPerVector t + 764 * g + j) s)
def Goods : Prop := ∀ s < t.slots, ∀ j < 2 * attemptGroups t, (got t γ s j).1 = if Prog.gateB (bitsAt t V s) j < Moulin.P then 1 else 0
def aOf (n : ℕ) : ℕ := if n < 61952 * t.attempts then
    inBlock t 22 (n % 247808 / 11264) (polysPerUnit t * (44 * (n / 247808) + n % 11264 / 256) + n % 256 % polysPerUnit t)
  else 22 * polysPerVector t + 764 * ((n - 61952 * t.attempts) / 764 / t.slots) + (n - 61952 * t.attempts) % 764
def sOf (n : ℕ) : ℕ := if n < 61952 * t.attempts then n % 256 / polysPerUnit t else (n - 61952 * t.attempts) / 764 % t.slots
def signsOf (n : ℕ) : Fp := signAt t V (aOf t n) (sOf t n)
def ysOf : List (List Fp) := List.replicate 6 [] ++
  [(List.range (2 * t.attempts)).map fun j => (got t γ (j / 2 % t.slots) (2 * (j / 2 / t.slots) + j % 2)).1]
def mAt (j : ℕ) : Fp := if j < 2816 then V true (rest t true + j) else 0
def Means : Prop := Each fun _ t => ∀ γ V, Sized t → Shaped t γ → Kinds t → Kron → Test t γ 3 → Test t γ 11 →
  Rooted t V → Masked t γ V → let K := t.attempts; let ys := ysOf t γ
  (∀ j < 2 * K, goodOf ys j = 0 ∨ goodOf ys j = 1) ∧ (∀ τ, ((outs t γ).revealed τ).isSome ↔ toldOf K ys τ) ∧
  (Good t γ V ↔ Goods t γ V) ∧
  (Good t γ V → ∀ x n, (outs t γ).shared x n V = withSpare t.macCount.1 (spareOf (mid t) t.macCount.1 V)
    (batchFirst t.row (toldOf K ys) (mAt t V) (zOf K ys (signsOf t V))) x n)
def Placed : Prop := Each fun _ t => Sized t → let N := 62716 * t.attempts
  (∀ n < N, aOf t n < roots t ∧ sOf t n < t.slots ∧ ¬ Spare t (aOf t n) (sOf t n)) ∧
  (∀ n < N, ∀ n' < N, aOf t n = aOf t n' → sOf t n = sOf t n' → n = n') ∧
  ∀ e < roots t, ∀ s < t.slots, ¬ Spare t e s → ∃ n < N, aOf t n = e ∧ sOf t n = s
def LawAt : Prop := ∀ (r : Row) (K : ℕ) (ys : List (List Fp)) (Fr : Bool → ℕ → Prop) (base : Dealt) (pos : ℕ → ℕ) (R : ℕ)
  (β δ : ℕ → Fp), 4 ≤ K → K ≤ 32 → 4 ∣ K → (∀ n < 62716 * K, pos n < 2 ^ 22 ∧ Fr false (pos n) ∧ δ n * β n = 1) →
  (∀ n < 62716 * K, ∀ n' < 62716 * K, pos n = pos n' → n = n') → R + 2816 ≤ 2 ^ 22 → (∀ j < 2816, Fr true (R + j)) →
  (∀ j < 2 * K, goodOf ys j = 0 ∨ goodOf ys j = 1) →
  let v := mergeWith Fr base; let E (x : Fresh) (n : ℕ) := v x false (pos n) * δ n
  let Φ (x : Fresh) := (∀ n < 62716 * K, (v x false (pos n) - β n) * (v x false (pos n) + β n) = 0) ∧
    ∀ j < 2 * K, goodOf ys j = if gateVal K (E x) j < Moulin.P then 1 else 0
  (∃ x, Φ x) → (Common.given (unif Fresh) Φ).map
    (fun x => batchFirst r (toldOf K ys) (fun j => if j < 2816 then v x true (R + j) else 0) (zOf K ys (E x))) =
  (do let m ← nth <$> unif (Fin 2816 → Fp); let z ← each 8 fun _ => unif (Block × (Fin 4 → Coin × Fp))
      pure (batchFirst r (toldOf K ys) m z))
def Programs : Prop := ∀ (G : Setup) (w : World G), G.Ok → ∀ c a κ, w.Fine Task.plan c a → a.result = some κ →
  w.Sound Task.plan a.transcript → a.transcript.task.slots ≠ 0 → w.redraw Task.plan a κ = w.ideal a κ
end MoulinHelped.Adaptive.Packed
