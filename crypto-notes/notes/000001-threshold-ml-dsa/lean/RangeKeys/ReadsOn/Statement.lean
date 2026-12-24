import RangeKeys.Statement.HashedPlain
import Fips204.ReadsOn.Statement
/-! # Range keys where SampleInBall reads on

The bounds hold for every run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace RangeKeys.ReadsOn
open Common Classical Finset Hashed Hashed.Plain _root_.ReadsOn

/-- The place of H among the game's oracles. -/
def hash {G : Setting} (B : Book G) (X : Full.Dealing G) : HashAt (Hashed.Point.law (B := B) (X := X)) :=
  ⟨(· matches .inl (.h _)), fun | .inl (.h _), o => o | _, _ => 0, fun
    | .inl (.h _), _ => PMF.map_id _
    | .inl (.g ..), e | .inl (.draw ..), e | .inl (.seed _), e | .inl (.coef _), e | .inl (.mask ..), e | .inr _, e => nomatch e⟩
/-- The step, for k calls of hashes, n other moves and m signatures. Each identity key, move and vouch of the card costs w calls, a move 2 more, and a signature 4. -/
def Step : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (w : ℕ), Sized G w →
  ∀ (𝒜 : Hashed.Adversary B X) (k n m : ℕ), Hashed.Asks 𝒜 n m → (∀ i, Law.Calls Hashed.Move.isHash (𝒜 i) k) →
  Within (hash B X) (Hashed.game 𝒜) (Hashed.chance 𝒜 + (k + (B.n + n + G.D) * w + 2 * n + 4 * m : ℕ) / 2 ^ 425)
/-- The two bounds of `Hashed.Plain.AtRows`. The count of the step is at most 12 t. -/
def Lead : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes), most ≤ 2 ^ 40 →
  let B := book G size most pre; let X := Sampler.dealing (setting G) row repeats
  ∀ (𝒜 : Hashed.Adversary B X) (k n m t : ℕ), Hashed.Asks 𝒜 n m → (∀ i, Law.Calls Hashed.Move.isHash (𝒜 i) k) → 2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 →
  Within (hash B X) (Hashed.game 𝒜) (Hashed.forged 𝒜 + s.msis 𝒜 m + 1.004 * s.each 𝒜 row.widths + (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511) +
    12 * t / 2 ^ 425) ∧
  Within (hash B X) (Hashed.game 𝒜) (Hashed.forged 𝒜 + s.msis 𝒜 m + (1 + 1 / 2 ^ 23) * s.once 𝒜 row.widths +
    (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511) + 12 * t / 2 ^ 425)
/-- `Hashed.game` in three parts, with the matrix and the identity keys in the state. -/
def parts {G : Setting} (B : Book G) (X : Full.Dealing G) :
    Game ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Hashed.Move.Reply (B := B) (X := X)) (Hashed.Forgery B) :=
  .on (σ := ((Rho × Mat) × (Fin B.n → G.Γ.PK × G.Γ.SK)) × Hashed.State B) Hashed.Point.law
    (do let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => Hashed.onH G.Γ.keygen; pure ((a, fun j => (k j).1), (a, k), .empty))
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (Hashed.host s.1.1 x s.2).via (Hashed.below fun j => (s.1.2 j).2))
    fun f s => do
      let d : Dig ← call (Sum.inr (Name.list (.inl f.L)))
      let ok ← Hashed.onH (Hashed.passes s.1.1 (fun j => (s.1.2 j).1) f d)
      pure (decide ((ok ∧ #(s.2.held s.1.1 f) < f.sigs.length) ∨ s.2.clash))
/-- The step for each adversary with gains v, and the two bounds of `Hashed.Plain.AtRowsQuantum`. -/
def Quantum : Prop :=
  (∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (w : ℕ), Sized G w → ∀ (𝒜 : Hashed.Adversary B X) (v : Gains) (n m : ℕ),
    Hashed.Asks 𝒜 n m → v.Bounds Hashed.Move.isHash 𝒜 → (parts B X).chance 𝒜 = Hashed.chance 𝒜 ∧
    WithinGames (parts B X) (hash B X) Hashed.Move.isHash 𝒜
      (Hashed.chance 𝒜 + max 0 (v.search 1 ((B.n + n + G.D) * w + 2 * n + 4 * m) (1 / 2 ^ 425)))) ∧
  ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes),
    most ≤ 2 ^ 40 → let B := book G size most pre; let X := Sampler.dealing (setting G) row repeats
    ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Hashed.Move B X) Hashed.Move.Reply (Hashed.Forgery B)) (k d h n m t : ℕ),
    𝒜.Caps Hashed.Move.isHash 1 k d h → Hashed.Asks 𝒜.shadow n m → d ≤ k → t ≤ 2 ^ 256 → let ℬ : Hashed.Adversary B X := 𝒜.shadow
    let g := max 0 ((Gains.quantum k d h).search 1 ((size + n + G.D) * w + 2 * n + 4 * m) (1 / 2 ^ 425))
    (k + h + B.more w n m ≤ t → WithinGames (parts B X) (hash B X) Hashed.Move.isHash ℬ
      (Hashed.forged ℬ + 1.001 * s.msis ℬ m + 1.007 * s.each ℬ row.widths +
        (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) + g)) ∧
    (k + h + B.more w n m + 30000 * (most + 1) ≤ t → WithinGames (parts B X) (hash B X) Hashed.Move.isHash ℬ
      (Hashed.forged ℬ + 1.001 * s.msis ℬ m + 1.003 * s.once ℬ row.widths +
        (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) + g))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) y o, o ∈ (hash B X).short (.inl (.h y)) ↔ o ∈ Fips204.LongBall.short
end RangeKeys.ReadsOn
