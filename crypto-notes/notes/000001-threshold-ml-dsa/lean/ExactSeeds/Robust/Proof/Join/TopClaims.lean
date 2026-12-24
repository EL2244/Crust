import ExactSeeds.Robust.Statement.JoinClaims
import ExactSeeds.Robust.MainPoints
/-! # From the game with ideal batches down to the stock signer and to FIPS 204 as written -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Top
open Classical Finset Function Common

/-- One set of counts serves the reduction at all matrices: those at a matrix with the most offers. -/
theorem counts (hc : Counted) {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} (h : ∀ A, (J A).D.Sound) (W : World) {B : Forger J}
    {n : Counts} {ε ε' : ℝ} (fits : Fits J B n ε ε') : ∃ m : Engine.Counts, (∀ pk, m.Bound (toPoints J h W B pk)) ∧ G.bound m ≤ ε' := by
  obtain ⟨A, most⟩ := Finite.exists_max fun A : Mat => (J A).offers n
  refine ⟨(J A).runs n, fun pk => ?_, (fits.term A).2⟩
  have k := hc W Γ G J h pk _ (B pk) n (fits.keeps pk)
  exact { k with offers := k.offers.mono (most _) }

theorem either_le (hr : Reduces) (hq : QuietReduces) (quiet : Bool) (H E) (Γ : Profile) (G : Engine Γ) (J : Mat → Setup Γ G) (h cap strong)
    (B : Forger J) (n ε ε') (fits : Fits J B n ε ε') : (World.plain H E).Pr (either quiet J H E cap strong B) ≤
      (World.plain H E).Pr (G.game (rule J h) _ cap strong (toPoints J h _ B)) + ε := by
  cases quiet
  exacts [hr H E Γ G J h cap strong B n ε ε' fits, hq H E Γ G J h cap strong B n ε ε' fits]

theorem unforgeable (hr : Reduces) (hq : QuietReduces) (hc : Counted) : Unforgeable := by
  intro quiet H E Γ G J h Q L B n ε ε' fits small W S B'
  obtain ⟨m, hm, le⟩ := counts hc h W fits
  have u := on_points H E Γ G (rule J h) Q L (toPoints J h W B) m fits.runs hm small
  have r (strong : Bool) := either_le hr hq quiet H E Γ G J h Q strong B n ε ε' fits
  refine ⟨((r false).trans (add_le_add (u.1.trans (add_le_add le le_rfl)) le_rfl)).trans_eq ?_,
    ((r true).trans (add_le_add (u.2.1.trans (add_le_add le le_rfl)) le_rfl)).trans_eq ?_, u.2.2⟩
  · exact (add_comm _ _).trans (add_assoc _ _ _).symm
  · exact (add_comm _ _).trans (add_assoc _ _ _).symm

theorem asWritten (hr : Reduces) (hq : QuietReduces) (hc : Counted) : AsWritten := by
  intro quiet X b Γ G J h strong Q L M B n ε ε' pre solver fits small tries ball W S F derived hidden
  obtain ⟨m, hm, le⟩ := counts hc h W fits
  have w := as_written X b Γ G (rule J h) strong Q L M (toPoints J h W B) m pre solver fits.runs hm small tries ball
  refine ⟨((either_le hr hq quiet _ _ Γ G J h Q strong B n ε ε' fits).trans (add_le_add (w.1.trans (add_le_add le le_rfl)) le_rfl)).trans_eq ?_, w.2⟩
  exact (add_comm _ _).trans (add_assoc _ _ _).symm

theorem atDesign (hr : Reduces) (hq : QuietReduces) (hc : Counted) : AtDesign := by
  intro quiet X Γ G J h strong Q B n ε ε' pre solver fits sized σ f cap usual W S F hard premises
  obtain ⟨A, most⟩ := Finite.exists_max fun A : Mat => (J A).offers n
  have hm : ∀ pk, ((J A).runs n).Bound (toPoints J h W B pk) := fun pk => by
    have k := hc W Γ G J h pk _ (B pk) n (fits.keeps pk)
    exact { k with offers := k.offers.mono (most _) }
  have w := at_design X Γ G (rule J h) strong Q (toPoints J h W B) _ pre solver fits.runs sized σ f cap hm (usual A)
  exact ((either_le hr hq quiet _ _ Γ G J h Q strong B n ε ε' fits).trans (add_le_add w le_rfl)).trans_eq (add_comm _ _)
end ExactSeeds.Robust.Join.Proof.Top
