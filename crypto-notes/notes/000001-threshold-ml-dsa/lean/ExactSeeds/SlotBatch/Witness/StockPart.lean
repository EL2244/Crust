import ExactSeeds.SlotBatch.Statement.StockPart
import ExactSeeds.SlotBatch.Witness.OnWritten
import ExactSeeds.SlotBatch.Witness.PartSigns
/-! # A signature under a stock key among 25 holders at the cap of 16 on runs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.StockPart
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open Completes (onePass fails)
open ExactSeeds.Proof (digest_fixedHash)
open ExactSeeds.Proof.Gated (fails_le_one)
open SlotBatch.Witness SlotBatch.Witness.Join

theorem fails_le {m g : ℕ} (hg : 1 ≤ g) (gm : g ≤ m) : fails 0.0185 0.196 m g ≤ 0.9815 := by
  have range (m g) : fails 0.0185 0.196 m g ≤ 1 := fails_le_one (by norm_num) (by norm_num) (by norm_num) m g
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hg.trans gm)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  rw [fails]
  linarith [range m g, range m (g + 1)]
/-- A run on a part with small losses gives a signature at the rate of a stock pass. -/
theorem gets_often {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {A : Mat} {x : J.Session} {n : Counts} {k m g k' : ℕ}
    (slots : Γ.σ = design) (f : J.Fits A ∅ k') (e : G.Fits ∅ k') (X : x.Takes ∅ k m g) (gm : g ≤ m)
    (keeps : ∀ H pk, Keeps (x.signPart H pk m g) n) (h₁ : short x.y m ≤ 90 / 2 ^ 70) (h₂ : x.loss n m k' < 1 / 2 ^ 85) (rho : Rho) (s : Pair)
    (r : Further.Regular Γ.setting.B A) (k₁ : size s.1 ≤ 4) (k₂ : size s.2 ≤ 4) (u : ¬ LowBits.Unusual (rho, A) s) :
    LowBits.Mean.tables {H | x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018} ≤ 1 / 2 ^ 256 := by
  refine (MeasureTheory.measure_mono fun H (slow : x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g) < 0.018) => ?_).trans
    (ExactSeeds.Proof.usualRate (rho, A) s x.msg k₁ k₂ u)
  refine ⟨_, digest_fixedHash .., lt_of_not_ge fun fast => ?_⟩
  have rate := Proof.releasesPart H Γ G J ∅ (rho, A) s x k m g k' n _ 0.0185 0.196 f e X k₁ k₂ (keeps _ _) (digest_fixedHash ..)
    (by norm_num) (by
      have d := design_delta.2
      have f0 := ExactSeeds.Proof.Terms.fine_nonneg A
      have k0 := ExactSeeds.Proof.Terms.kept_nonneg A
      have e : (0.0185 + (0.195356 * (2 / 3 / 2 ^ 70) + 1 / 2 ^ 80) : ℝ) ≤ 0.019 := by norm_num
      rw [Further.Regular] at r
      rw [onePass, slots]
      dsimp only at fast ⊢
      linarith) (Part.gate_le r).1 (Part.gate_le r).2
  have := fails_le X.sizes.2.1.1 gm
  have e : (0.018 + 90 / 2 ^ 70 + 1 / 2 ^ 85 : ℝ) ≤ 0.0185 := by norm_num
  dsimp only at rate
  linarith

theorem signsStockPart : SignsStockPart := fun n lo hi lever brief => by
  letI := Written.given n lo hi
  refine ⟨Any.profile lever, Written.plan, _, Any.setup nobody lever brief, Any.wide lever,
    fun s => ((Written.facts nobody 0).2.2.2 s).2, fun A => ⟨Written.written _ A lever brief,
      Lowered.atCap (Any.runs_met ..) (Any.setup_met ..) fun _ _ h => ?_, fun msg =>
      ⟨Lowered.session 16 (Any.session nobody lever brief A msg), rfl, rfl, fun m g hg gm hm => ?_⟩⟩⟩
  · obtain ⟨b, rid, rfl⟩ := Any.order_eq nobody lever brief A h
    change (Full.request b).attempts.length ≤ 64 ∧ (Full.request b).kept ≤ 64 ∧ (Full.request b).fresh ≤ 64 ∧ (Full.request b).gates ≤ 64
    cases b <;> decide
  have takes : (Lowered.session 16 (Any.session nobody lever brief A msg)).Takes ∅ 36 m g :=
    Lowered.takes 16 (Any.session_fits ..) ⟨by omega, by omega, hm⟩ ⟨hg, gm⟩
  have few : ((Prep.Design.program (Any.session nobody lever brief A msg).y).last + 16 + m * (4 + 7)) * (25 + 1) ≤ 2 ^ 64 := by
    have := Given.Batches.last_eq nobody A lever false 0 0
    change ((Prep.Design.program (Given.Batches.order nobody A lever false 0 0)).last + 16 + m * (4 + 7)) * (25 + 1) ≤ _
    omega
  exact ⟨takes, gets_often rfl (Lowered.setup_fits 16 (Any.setup_fits ..)) (Lowered.engine_fits 16 (Any.engine_fits ..)) takes gm
    (fun H pk => keeps_flat (Part.sign_calls H pk _ m g (Any.levels_le nobody lever brief)))
    ((Lowered.short_le 16 (k := 36) (by omega)).trans (Any.short_le ..))
    (((Lowered.loss_le 16 (k := 36) (by omega) ..).trans_lt (Any.loss_lt nobody lever brief A msg few)).trans_le (Part.machinery_le brief))⟩
end ExactSeeds.SlotBatch.Joined.Witness.StockPart
