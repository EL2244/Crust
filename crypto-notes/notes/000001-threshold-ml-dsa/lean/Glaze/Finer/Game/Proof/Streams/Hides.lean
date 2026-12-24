import Glaze.Finer.Game.Proof.Streams.Defs
import Glaze.Finer.Game.Proof.Seeded.Hidden
-- A copy of `Glaze.Game.Proof.Streams.Hides` for cells of 11 bits and more signers.
/-! # The reads of a step lie at hidden points -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Classical Function
open scoped ENNReal
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} (N : Tapes P.draws)

def seedOf : Ora₅ Γ → B32 | .pool s .. | .salt s .. | .commit s _ | .score s _ | .start s .. | .block s _ => s
theorem rare_one {pt : B32 → Ora₅ Γ} (h : ∀ s, seedOf (pt s) = s) (z : Ora₅ Γ) :
    mean (Common.unif B32) (fun s => ind (z ∈ ({pt s} : Set _))) ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ :=
  (mean_mono _ fun s _ => ind_mono fun e => (h s).symm.trans (congrArg seedOf (Set.mem_singleton_iff.1 e).symm)).trans
    (Seeding.guess (seedOf z)).le
theorem hides_salt (id i) : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.salt id i)
    (sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.salt seed id i)) (Common.unif B32) :=
  .seeded (P := fun s => {Ora₅.salt s id i}) (fun s => Reads.call (ν := law N) (.salt s id i)) (fun _ _ e => e ▸ rfl) (rare_one fun _ => rfl)
theorem hides_commit (b) : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.commit b)
    (sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.commit seed b)) N.law :=
  .seeded (P := fun s => {Ora₅.commit s b}) (fun s => Reads.call (ν := law N) (.commit s b)) (fun _ _ e => e ▸ rfl) (rare_one fun _ => rfl)
theorem hides_score (b) : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.score b)
    (sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.score seed b)) (each _ fun _ => normalWord) :=
  .seeded (P := fun s => {Ora₅.score s b}) (fun s => Reads.call (ν := law N) (.score s b)) (fun _ _ e => e ▸ rfl) (rare_one fun _ => rfl)
theorem hides_start (b k) : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.start b)
    (sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.start seed b k)) (Common.unif (Fin (2 ^ 63))) :=
  .seeded (P := fun s => {Ora₅.start s b k}) (fun s => Reads.call (ν := law N) (.start s b k)) (fun _ _ e => e ▸ rfl) (rare_one fun _ => rfl)

/-- Words and indices, salts, secrets and the coins of the blocks. -/
def poolLaw (Γ : Setting) (B : ℕ) : PMF ((Fin (B * Γ.ρ.K) → Fixing) × (Fin (B * Γ.ρ.K) → B24) × (Fin 2 → B32) × (Fin B → Sealed)) := do
  pure (← each (B * Γ.ρ.K) fun _ => do pure (← each 257 fun _ => normalWord, ← Common.unif _), ← Common.unif (Fin (B * Γ.ρ.K) → B24),
    ← Common.unif (Fin 2 → B32), ← each B fun _ => sealing 0)
theorem hides_pool (id i B) : Hides (law N) key ((2 : ℝ≥0∞) ^ 256)⁻¹ (.pool id i)
    (sample (Common.unif B32) >>= fun seed => call (R := Ans N) (.pool seed id i B) >>= fun x =>
      each B (fun b => call (R := Ans N) (.block (along x.2.1 b) (id, i, b))) >>= fun y => pure (x.1, x.2.2.1, x.2.2.2, y))
    (poolLaw Γ B) := by
  let pt (v : Fin B → B32) (b : Fin B) : Ora₅ Γ := .block (along v b) (id, i, b)
  let Q (ω : B32 × (Fin B → B32)) : Set (Ora₅ Γ) := insert (.pool ω.1 id i B) (Set.range (pt ω.2))
  have inj (v) : Injective (pt v) := fun b b' e => Fin.ext (congrArg (·.2.2) (Ora₅.block.inj e).2)
  refine ⟨_, Common.unif _, Q, fun ω z m => ?_, fun z => ?_, fun T => ?_⟩
  · obtain rfl | ⟨b, rfl⟩ := m <;> rfl
  · rw [mean_unif_prod]
    by_cases h : ∃ (s : B32) (b : Fin B), z = .block s (id, i, b)
    · obtain ⟨s, b, rfl⟩ := h
      refine mean_le _ fun _ _ => (mean_mono _ fun v _ => ind_mono ?_).trans (Seeding.guess_at b s).le
      rintro (e | ⟨b', e⟩)
      · cases e
      · obtain rfl : b' = b := Fin.ext (congrArg (·.2.2) (Ora₅.block.inj e).2)
        exact (dif_pos b'.2).symm.trans (Ora₅.block.inj e).1
    · refine (mean_mono _ fun s _ => mean_le _ fun v _ => ind_mono ?_).trans (rare_one (pt := (.pool · id i B)) (fun _ => rfl) z)
      rintro (e | ⟨b, e⟩)
      · exact e
      · exact (h ⟨_, b, e.symm⟩).elim
  have (s : B32) (x : Ans N (.pool s id i B)) : ∃ w : (Fin B → Sealed) → Tab (Ans N), (∀ y, ∀ z ∉ Q (s, x.2.1), w y z = T z) ∧
      ((∀ z ∈ Q (s, x.2.1), T z = none) → ∀ k, val (law N) (each B (fun b => call (R := Ans N) (pt x.2.1 b)) >>= k)
        (update T (.pool s id i B) (some x)) = mean (each B fun _ => sealing 0) fun y => val (law N) (k y) (w y)) := by
    by_cases q : ∀ z ∈ Q (s, x.2.1), T z = none
    · obtain ⟨w, a, b⟩ := Reads.each (ν := law N) (l := sealing 0) (inj x.2.1) (fun b => Reads.call (ν := law N) (pt x.2.1 b))
        (update T (.pool s id i B) (some x)) fun z m => (update_of_ne (by obtain ⟨b, rfl⟩ := m; nofun) ..).trans (q z (.inr m))
      exact ⟨w, fun y z n => (a y z fun m => n (.inr m)).trans (update_of_ne (fun e => n (.inl e)) ..), fun _ => b⟩
    · exact ⟨fun _ => T, fun _ _ _ => rfl, fun h => (q h).elim⟩
  choose w same run using this
  refine ⟨fun ω a => w ω.1 (a.1, ω.2, a.2.1, a.2.2.1) a.2.2.2, fun ω a => same ω.1 (a.1, ω.2, a.2.1, a.2.2.1) a.2.2.2, fun k => ?_⟩
  rw [LawfulMonad.bind_assoc, val_sample, mean_unif_prod]
  refine mean_mono _ fun s _ => ?_
  by_cases q : T (.pool s id i B) = none
  swap
  · exact (val_le_one ..).trans (le_mean _ fun v _ => (ind_pos ⟨_, .inl rfl, q⟩).ge.trans le_add_self)
  rw [LawfulMonad.bind_assoc, val_call, ro_none _ q, mean_map]
  simp only [law, poolLaw, mean_bind', mean_pure']
  rw [mean_comm]
  refine mean_mono _ fun v _ => ?_
  by_cases f : ∃ z ∈ Q (s, v), T z ≠ none
  · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => val_le_one ..).trans ((ind_pos f).ge.trans le_add_self)
  refine le_trans (le_of_eq ?_) le_self_add
  refine congrArg _ (funext fun a => congrArg _ (funext fun c => congrArg _ (funext fun d => ?_)))
  rw [LawfulMonad.bind_assoc]
  exact run s (a, v, c, d) (fun z m => by_contra fun n => f ⟨z, m, n⟩) _

end Glaze.Game.Streams
