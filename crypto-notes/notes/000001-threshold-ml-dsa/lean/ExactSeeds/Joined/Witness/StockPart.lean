import ExactSeeds.Joined.Statement.StockPart
import ExactSeeds.Joined.Witness.OnWritten
import ExactSeeds.Joined.Witness.PartCap
import ExactSeeds.Joined.Witness.PartCounts
import ExactSeeds.Joined.Proof.Part
import ExactSeeds.Proof.Gated
/-! # A signature under a stock key on the written programs, at the cap of 16 on runs -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Written
open Classical Finset Function Common Setup
open Prep Prep.Design Prep.Witness
open Shares (Engine)
open Completes (onePass fails)
open ExactSeeds.Proof (digest_fixedHash)
open ExactSeeds.Proof.Gated (fails_le_one)

theorem fails_le {m g : ℕ} (hg : 1 ≤ g) (gm : g ≤ m) : fails 0.0185 0.196 m g ≤ 0.9815 := by
  have range (m g) : fails 0.0185 0.196 m g ≤ 1 := fails_le_one (by norm_num) (by norm_num) (by norm_num) m g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hg.trans gm)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [fails]
  linarith [range m g, range m (g + 1)]
/-- A run on a part with small losses gives a signature at the rate of a stock pass. -/
theorem gets_often {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {A : Mat} {x : J.Session} {n : Counts} {k m g k' : ℕ}
    (slots : Γ.σ = design) (f : J.Fits A ∅ k') (e : G.Fits ∅ k') (X : x.Takes ∅ k m g) (gm : g ≤ m)
    (keeps : ∀ H pk, Keeps (x.signPart H pk m g) n) (h₁ : short x.y m ≤ 7 / 2 ^ 70) (h₂ : x.loss n m k' < 1 / 2 ^ 119) (rho : Rho) (s : Pair)
    (r : Further.Regular Γ.setting.B A) (k₁ : size s.1 ≤ 4) (k₂ : size s.2 ≤ 4) (u : ¬ LowBits.Unusual (rho, A) s) :
    LowBits.Mean.tables {H | x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018} ≤ 1 / 2 ^ 256 := by
  refine (MeasureTheory.measure_mono fun H (slow : x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018) => ?_).trans
    (ExactSeeds.Proof.usualRate (rho, A) s x.msg k₁ k₂ u)
  refine ⟨_, digest_fixedHash .., lt_of_not_ge fun fast => ?_⟩
  have d := design_delta.2
  have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
  have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
  have e₁ : (0.0185 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80) : ℝ) ≤ 0.019 := by norm_num
  have e₂ : (0.195356 + 1 / 2 ^ 80 : ℝ) ≤ 0.196 := by norm_num
  have e₃ : (0.018 + 7 / 2 ^ 70 + 1 / 2 ^ 119 : ℝ) ≤ 0.0185 := by norm_num
  rw [Further.Regular] at r
  have rate := Proof.releasesPart H Γ G J ∅ (rho, A) s x k m g k' n _ 0.0185 0.196 f e X k₁ k₂ (keeps _ _) (digest_fixedHash ..)
    (by norm_num) (by rw [onePass, slots]; dsimp only at fast ⊢; linarith) (by dsimp only; linarith) (by norm_num)
  have := fails_le X.sizes.2.1.1 gm
  dsimp only at rate
  linarith
/-- At counts up to `2⁶⁴`, the loss of the session is under `2⁻¹¹⁹`. -/
theorem loss_lt (X : Choice) (plus within A msg) {c : ℕ} (few : c ≤ 2 ^ 64) :
    (session X ∅ plus within A msg).loss (flat c) 32 (q ^ 11) < 1 / 2 ^ 119 := by
  let x := session X ∅ plus within A msg
  have cap := capped_flat few
  have h₁ := Proof.size _ _ (setup X ∅ plus within A) 256 (flat c) (Row.paired _) (Row.rings _) Subset.rfl (runs_sized ..)
    (Row.capped _ _ (few.trans (by norm_num)) (few.trans (by norm_num)) (few.trans (by norm_num)) (few.trans (by norm_num)) few)
    cap.runs.1 cap.runs.2.1 cap.runs.2.2
  have h₂ := bound_nonneg (runs X ∅ plus within) (flat c).runs (q ^ 11)
  have h₃ : (program x.y).nodeChance.toReal ≤ 1 / 2 ^ 240 :=
    (ENNReal.toReal_mono (by finiteness) (Tight.node_le (Row.fit _) (Row.plain _ ⟨32, 32, []⟩) (Row.base_three (key X ∅ plus within A)) rfl
      fun c => Row.least _ c (mem_univ _))).trans_eq (by simp)
  have h₄ := mul_le_mul_of_nonneg_left (runs_node X ∅ plus within) (Nat.cast_nonneg (α := ℝ) 32)
  have h₅ : (1 : ℝ) / 2 ^ 120 + 1 / 2 ^ 240 + (32 : ℕ) * (1 / 2 ^ 240) < 1 / 2 ^ 119 := by norm_num
  exact (add_le_add (add_le_add ((le_add_of_nonneg_right h₂).trans h₁.le) h₃) h₄).trans_lt h₅

theorem signsStockPart : SignsStockPart := onCodes fun X => by
  obtain ⟨plus, within⟩ := X.above (C := ∅) (Nat.zero_le _)
  refine ⟨X.all, X.R.plan, Cap.engine (runs X ∅ plus within) 16, fun A => Cap.setup 16 (setup X ∅ plus within A), X.among, rfl,
    Cap.engine_fits 16 (runs_fits ..), Cap.engine_sized 16 (runs_sized ..) (by norm_num), fun A =>
    let v := serves X ∅ plus within A
    ⟨written X ∅ plus within A, ⟨⟨v.fits.1, Cap.setup_fits 16 v.fits.2⟩, v.rings, v.size, v.few⟩, fun msg =>
      ⟨Cap.session 16 (session X ∅ plus within A msg), rfl, ⟨rfl, rfl, rfl⟩, fun m g hg gm hm => ?_⟩⟩⟩
  have takes := Cap.session_takes 16 (session_fits X ∅ plus within A msg) hg gm hm (by decide)
  have few : ((program (session X ∅ plus within A msg).y).last + 16 + m * (4 + 7)) * (X.all.N + 1) ≤ 2 ^ 64 :=
    (Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add_right (Row.last_le ..) _) (Nat.mul_le_mul_right _ hm))
      (Nat.succ_le_succ X.R.few)).trans (by decide : (153 + 16 + 16 * (4 + 7)) * 26 ≤ 2 ^ 64)
  exact ⟨takes, gets_often rfl (Cap.setup_fits 16 (setup_fits ..)) (Cap.engine_fits 16 (runs_fits ..)) takes gm
    (fun H pk => signPart_keeps H pk _ m g (levels_le X ∅ plus within))
    ((Cap.session_short 16 _ (hm.trans (by decide : 16 ≤ 32))).trans (short_le ..))
    ((Cap.session_loss 16 _ _ (hm.trans (by decide : 16 ≤ 32)) _).trans_lt (loss_lt X plus within A msg few))⟩
end ExactSeeds.Joined.Witness.Written
