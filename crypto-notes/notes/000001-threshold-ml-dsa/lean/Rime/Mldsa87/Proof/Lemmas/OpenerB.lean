import Rime.Mldsa87.Proof.Commitments.RowB
import Rime.Mldsa87.Proof.Commitments.Try
import Rime.Mldsa87.Proof.Lemmas.OpenerA
open Common Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box.Wit
open Classical Finset Function Shared.Games
open scoped ENNReal
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF cellLaw)
open Rime.Lemmas.OneRound.Lat (late share le_share)
open Rime.Lemmas.OneRound.Tok (late_map unif)
open Rime.Constants (map_equiv_apply map_inj_apply)

def cellOf {ρ : Row} (gad : Mat → Cols ρ) (A : Mat) (o : Vec 8 Fq) (Z : Pair) (u : Digits ρ) : Bound 13 :=
  encode 13 (image A Z - o - mix u (gad A))
theorem D_pos (ρ : Row) : 0 < ρ.L := by
  unfold Row.L
  have key : ∀ (l : List ℕ) (a : ℕ), 0 < a → (∀ x ∈ l, 0 < x) → 0 < l.foldl Nat.lcm a := fun l => by
    induction l with
    | nil => intro a ha _; exact ha
    | cons x l ih =>
      intro a ha hl
      exact ih _ (Nat.lcm_pos ha (hl x (by simp))) fun y hy => hl y (by simp [hy])
  exact key _ 1 one_pos fun x hx => by
    simp only [List.mem_range'] at hx
    omega
theorem late_sum {ρ : Row} (gad : Mat → Cols ρ) (A : Mat) (h : ℕ) (c : Challenge) (e : Pair) (o : Vec 8 Fq)
    {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (d : Bound 13) (hV : 0 < ρ.V) (hh : 1 ≤ h) :
    let w := whole ρ c e
    late (sumLaw ρ h c e) (cellOf gad A o) φ d =
      (late (gaussAt √(h * (32 * ρ.V + ρ.vx1)) √(h * (ρ.V + ρ.vx2)) (part ρ (residues ρ (D_pos ρ) c e)))
        (cellOf gad A (o - image A w)) φ d).map (Prod.map id (Option.map (Equiv.addRight w))) := by
  intro w
  have hv : (0 : ℝ) < ρ.V := by exact_mod_cast hV
  have h1' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have s₁ : 0 < √(h * (32 * ρ.V + ρ.vx1)) := Real.sqrt_pos.2 (by positivity)
  have s₂ : 0 < √(h * (ρ.V + ρ.vx2)) := Real.sqrt_pos.2 (by positivity)
  rw [sumLaw_eq ρ (D_pos ρ) h c e hV hh]
  have hc : (cellOf gad A (o - image A w)) = fun r u => cellOf gad A o (Equiv.addRight w r) (Equiv.refl _ u) := by
    funext r u
    show encode 13 (image A r - (o - image A w) - mix u (gad A)) = encode 13 (image A (r + w) - o - mix u (gad A))
    rw [Constants.image_add]
    exact congrArg (encode 13) (by abel)
  rw [hc]
  refine (late_map (Equiv.refl _) (Equiv.addRight w) _ _ h0 h1 d fun u hz => ?_).symm
  obtain ⟨x, hx⟩ := Lemmas.OneRound.Tok.encode_surjective d
  obtain ⟨Z, hZ⟩ := Constants.image_surjective A (x + o + mix u (gad A))
  have hpos : (gaussAt √(h * (32 * ρ.V + ρ.vx1)) √(h * (ρ.V + ρ.vx2))
      (part ρ (residues ρ (D_pos ρ) c e))).map (Equiv.addRight w) Z ≠ 0 := by
    rw [map_equiv_apply]; exact gaussAt_ne_zero s₁ s₂ _ _
  have hE : cellOf gad A o Z u = d := by
    simp only [cellOf, hZ]
    rw [← hx]
    exact congrArg (encode 13) (by abel)
  have hz' := (le_share _ (fun r => cellOf gad A o r u = d) Z).trans_eq hz
  rw [if_pos hE] at hz'
  exact hpos (le_zero_iff.1 hz')
end Rime.Mldsa87.Box.Wit
