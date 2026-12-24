import ExactSeeds.Joined.Witness.SetupMet
import ExactSeeds.Joined.Proof.SignsRate
/-! # A signature comes out among nine holders -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Setup
open ExactSeeds.Proof (muOf digest_fixedHash)
open Further (Regular)
open Prep.Witness

/-- Some matrix meets the premise on its terms. -/
theorem exists_regular : ∃ A, Regular ((4 + 1) * 1023) A := by
  by_contra n
  have := usual 4 (by norm_num)
  rw [expect_congr rfl fun A _ => if_neg fun k => n ⟨A, k⟩, expect_const univ_nonempty] at this
  norm_num at this
/-- At such a matrix and a key with `s₁ = 0`, the chance of a stock pass less all terms is at least 0.176. -/
theorem rate_ge {A : Mat} (r : Regular ((4 + 1) * 1023) A) (H : Bytes → Out) (mu : Bytes) {s₂ : Vec 6 ℤ} (k : size s₂ ≤ 4)
    {x y : ℝ} (hx : x ≤ 1 / 2 ^ 30) (hy : y ≤ 1 / 2 ^ 30) :
    0.176 ≤ Further.chance H A (0, s₂) mu - (0.195356 * design.delta + wide ((4 + 1) * 1023 : ℕ) A) - x - y := by
  have p := (often H A (0, s₂) mu (by simp [size]) k).2
  rw [ExactSeeds.Witness.calm_no_first H A _ k] at p
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e : (0.176 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80 + 1 / 2 ^ 30 + 1 / 2 ^ 30) : ℝ) ≤ 0.177 := by norm_num
  rw [Regular] at r
  linarith
theorem often_of {Γ : Profile} {G : Shares.Engine Γ} {J : Setup Γ G} {C : Finset G.H} {A : Mat} {x : J.Session} {n : Counts} {m k' : ℕ}
    (slots : Γ.σ = design) (four : Γ.f = 4) (r : Regular ((4 + 1) * 1023) A) (f : J.Fits A C k') (g : G.Fits C k') (X : x.Fits C m)
    (keeps : ∀ H pk, Keeps (x.sign H pk) n) (h₁ : short x.y m ≤ 7 / 2 ^ 70) (h₂ : x.loss n m k' < 1 / 2 ^ 119)
    (H : Bytes → Out) (rho : Rho) (s : Pair) (zero : s.1 = 0) (k : size s.2 ≤ 4) : 0.176 ≤ x.delivers H C (rho, A) s := by
  obtain ⟨_, s₂⟩ := s
  obtain rfl := zero
  have rate := Proof.releases H Γ G J C (rho, A) (0, s₂) x m k' n _ f g X (by simp [size]) k (keeps _ _) (digest_fixedHash ..)
  rw [slots, show Γ.setting.B = (4 + 1) * 1023 by rw [← four]; rfl] at rate
  exact (rate_ge r H _ k (h₁.trans (by norm_num)) (h₂.le.trans (by norm_num))).trans rate
theorem canSign : CanSign := by
  obtain ⟨A, r⟩ := exists_regular
  let plus : SeedEngine.Sets (Fin 9) 4 := ⟨{0, 1, 2, 3}, by decide⟩
  refine ⟨nine true, runs true ∅ plus (empty_subset _), A, setup true ∅ plus (empty_subset _) A, rfl, (by decide : 1 ≤ 4),
    runs_fits true ∅ plus _, setup_fits true ∅ plus _ A, Full.places_le _, fun msg =>
    ⟨session true ∅ plus (empty_subset _) A msg, rfl, session_fits true plus A msg, ?_⟩⟩
  have l := loss_lt true ∅ plus (empty_subset _) A msg (capped_flat (calls_le true ∅ plus (empty_subset _) A msg))
  exact often_of rfl rfl r (setup_fits true ∅ plus _ A) (runs_fits true ∅ plus _) (session_fits true plus A msg)
    (fun H pk => sign_keeps H pk _ (levels_le true ∅ plus _)) (short_le true ∅ plus _ A msg) l
end ExactSeeds.Joined.Witness
