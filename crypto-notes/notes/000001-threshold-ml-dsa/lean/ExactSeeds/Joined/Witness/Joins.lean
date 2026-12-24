import ExactSeeds.Joined.Witness.Deployed
import ExactSeeds.Joined.Proof.Size
/-! # The names of nine callers that count their own joins -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Common

/-- Counts of real size with `m` names. -/
def joining (m : ℕ) : Counts := ⟨⟨2 ^ 127, 2 ^ 100, 2 ^ 128, 2 ^ 80, m⟩, 2 ^ 127, 2 ^ 127, 2 ^ 80, 2 ^ 80⟩
/-- At `2⁷¹` names the term for the link alone passes `2⁻¹²⁰`. -/
theorem link_passes {E : SeedEngine.Setting} (P : E.Paired 256) (X : E.Profile) (N : SeedEngine.Setting.Counts) (k : ℕ)
    (names : N.names = 2 ^ 71) : 1 / 2 ^ 120 < SeedEngine.Setting.bound X N k 1 := by
  obtain ⟨m, m', ⟨h, -⟩, ⟨h', -⟩, two⟩ := P.odd
  have link : (1 : ℝ) / 2 ^ 120 < (1 : ℕ) * (N.names : ℝ) * E.perLink := by
    rw [(SeedEngine.linkTerm E m 9 h).2 m' 20 h' two, P.star, names]
    norm_num [SeedEngine.q]
  have call : 0 ≤ X.perCall := by unfold SeedEngine.Setting.Profile.perCall; positivity
  exact link.trans_le (le_add_of_nonneg_left (by positivity))
/-- **Nine callers with `2⁶²` joins each pass the cap of `Sized`,** and the figure holds up to `2⁶⁸` names. It fails at `2⁷¹`. -/
theorem joins_met (b : Bool) : let P := deployment b
    P.Ok (q ^ 11) ∧ Sized P.J 256 (joining (2 ^ 64)) ∧ ¬ Sized P.J 256 (joining (9 * 2 ^ 62)) ∧
    (∀ m ≤ 2 ^ 68, ∀ A, (P.J A).term (joining m) (q ^ 11) + P.G.bound (joining m).runs (q ^ 11) < 1 / 2 ^ 120) ∧
    ∀ A, 1 / 2 ^ 120 < (P.J A).term (joining (2 ^ 71)) (q ^ 11) := by
  intro P
  obtain ⟨ok, sized, -⟩ := deployed_met b
  have cap (m : ℕ) (hm : m ≤ 2 ^ 64) : Sized P.J 256 (joining m) := sized _ (by constructor <;> simp only [joining] <;> omega)
  have s := cap 0 (Nat.zero_le _)
  refine ⟨ok, cap _ le_rfl, fun h => absurd (h.batches 0).2.2.2.1 (by simp only [joining]; omega), fun m hm A => ?_, fun A => ?_⟩
  · exact Proof.sizeAtJoins _ _ _ 256 (joining m) (s.batches A).1 (s.batches A).2.1 (ok.2 A).rings.2.2.1 s.runs.1 (s.batches A).2.2 hm
      s.runs.2.1 s.runs.2.2.1 s.runs.2.2.2
  · exact (link_passes (s.batches A).1 _ _ _ rfl).trans_le
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
end ExactSeeds.Joined.Witness
