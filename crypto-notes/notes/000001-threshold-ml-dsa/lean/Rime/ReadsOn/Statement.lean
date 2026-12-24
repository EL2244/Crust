import Rime.Statement
import Fips204.ReadsOn.Proof.More
/-! # Rime where SampleInBall reads on

The bounds hold for every game that runs as the model's up to a short answer of SHAKE256 (`Fips204/ReadsOn`). -/
noncomputable section
namespace Rime.ReadsOn
open Common _root_.ReadsOn Finset
open Model (Counts Output setting code)
variable {ρ : Row} {W : World ρ.n}

/-- The calls of SHAKE256, whose answers have at least 256 bytes, with the first 256 of them. -/
def hash (w : Encoding.Wire (setting ρ W)) (h : 256 ≤ (code w).L) : HashAt (shakes w).ν :=
  ⟨fun | .inr (.o _) => true | _ => false, fun | .inr (.o _), o => fun i => o (i.castLE h) | _, _ => 0,
    fun | .inr (.o _), _ => unif_first h | .inr (.a _), e | .inl _, e => nomatch e⟩
/-- A wins each game that follows the forgery game with chance at most x. -/
def Wins (w : Encoding.Wire (setting ρ W)) (k : Counts) (fewest : Prop) (weak : Bool) (A : Adversary w) (x : ℝ) : Prop :=
  ∃ h, WithinGames (Model.game checks (shakes w) k fewest weak) (hash w h) Sum.isLeft (fun vk => (·, 0) <$> A vk) x
/-- The step, for classical and quantum adversaries. The game makes at most 2^19 calls for each move. -/
def Step : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) w k fewest weak (A : Adversary (W := W) w) (v : Gains) qM, v.Bounds Sum.isLeft A → Moves A qM →
  Wins w k fewest weak A (forgeChance w k fewest weak A + max 0 (v.search 1 (2 ^ 19 * (qM + 2)) (1 / 2 ^ 425)))
/-- The four bounds of `Rime.Claim`. -/
def Lead : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) U i w k, Premises (W := W) U i w k → ∀ weak,
  (∀ (A : Adversary w) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM; let s : ℝ := (qH + 2 ^ 19 * (qM + 2) : ℕ) / 2 ^ 425
    (∀ δ d, Capped W → GivesUp W δ →
      Wins w k True weak A (∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A) ε
        (identityTerms (W := Model.counting W h) δ d (inner h A) ε qM) + s) ∧
      Wins w k False weak A (partyTerms weak U i (direct A) ε (identityTerms δ d (direct A) ε qM) + s)) ∧
    (Capped W → Wins w k True weak A (∑ h ∈ univ \ W.C, partyTerms (W := Model.counting W h) weak U i (inner h A) ε
        (namedRndTerms (W := Model.counting W h) (inner h A)) + s) ∧
      Wins w k False weak A (partyTerms weak U i (direct A) ε (namedRndTerms (direct A)) + s)) ∧
    ∀ δ d, GivesUp W δ → ∀ y : Bound.Choice, y.Ok → Wins w k True weak A (exactBound δ d U i y weak A (Gains.counted qH) qM + s)) ∧
  ∀ δ d, GivesUp W δ → ∀ y : Bound.Choice, y.Ok → ∀ (F : Model.QuantumAdversary (shakes w)) q l c qM, F.Caps Sum.isLeft 1 q l c → Moves F.shadow qM →
    let v := Gains.quantum q l c
    Wins w k True weak F.shadow (exactBound δ d U i y weak F.shadow v qM + max 0 (v.search 1 (2 ^ 19 * (qM + 2)) (1 / 2 ^ 425)))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Encoding.Wire (setting ρ W)) (h : 256 ≤ (code w).L) y o, o ∈ (hash w h).short (.inr (.o y)) ↔ (fun i => o (i.castLE h)) ∈ Fips204.LongBall.short
end Rime.ReadsOn
