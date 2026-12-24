import LastingTransfers.Proof.Paths
import LastingTransfers.Proof.Figures
/-! # Names that tell a hit, and the joins of the figures with the game on paths -/
noncomputable section
namespace LastingTransfers.Proof
open Classical Common
open scoped ENNReal
variable {m : ℕ} {D : Fin m → Type}

/-- The two hosts give one chance to an event `W`, if a hit leaves the run in states `J` that the host keeps and on which `W` is
decided. -/
theorem tells_eq (d : Key D) (W : Log D → Prop) (J : Log D → Log D → Prop) (refl : ∀ s E, d ∈ E → J (note s E) (note s E))
    (keep : ∀ s x u, J s u → ∀ r ∈ (host d x u).support, J s r.2) (fixed : ∀ s u, J s u → (W u ↔ W s)) (A : Adversary D)
    (s : Log D) : chance (lawWith (tells d) A s) (fun r => W r.2) = chance (lawWith (host d) A s) fun r => W r.2 := by
  simp only [chance_eq]
  induction A generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [lawWith, mean_bind, ih]
  | ask x k ih =>
    cases x with
    | digit t I => simp only [lawWith, tells, mean_bind, ih]
    | check I h => simp only [lawWith, tells, mean_bind, ih]
    | name E =>
      have : lawWith (tells d) (.ask (.name E) k) s = lawWith (tells d) (k (decide (d ∈ E))) (note s E) := by
        show ((PMF.pure _).map _).bind _ = _
        rw [PMF.pure_map, PMF.pure_bind]; rfl
      rw [this, law_name]
      by_cases h : d ∈ E
      · rw [ih]
        have e : ∀ b, mean (lawWith (host d) (k b) (note s E)) (fun r => ind (W r.2)) = ind (W (note s E)) := fun b =>
          (mean_congr _ fun r hr => ind_congr (fixed _ _ (lawWith_inv (keep _) (k b) (refl s E h) r hr))).trans (mean_const _ _)
        rw [e, e]
      · rw [decide_eq_false h, ih]

theorem told : Told := fun m D A d => by
  have run_eq : ∀ W : Log D → Prop, chance (run A d) W = chance (lawWith (host d) A {}) fun r => W r.2 := fun W => by
    simp only [chance_eq, run, mean_map]
  rw [run_eq, run_eq]
  refine ⟨tells_eq d (d ∈ ·.named) (fun s u => d ∈ s.named ∧ d ∈ u.named) (fun s E h => ⟨.inr h, .inr h⟩)
      (fun s x u h r hr => ⟨h.1, ?_⟩) (fun s u h => iff_of_true h.2 h.1) A {},
    tells_eq d (d ∈ ·.early) (fun s u => d ∈ s.early ∧ d ∈ u.early ∨ false ∈ u.verdicts ∧ u.early = s.early)
      (fun s E h => ?_) (fun s x u h r hr => ?_) (fun s u h => ?_) A {}⟩
  · cases x <;> simp only [host, Log.test] at hr <;> rw [(PMF.mem_support_pure_iff _ _).1 hr] <;> (try split_ifs) <;>
      first | exact h.2 | exact .inl h.2
  · by_cases hs : false ∈ s.verdicts
    · exact .inr ⟨hs, rfl⟩
    · have : d ∈ (note s E).early := by simp [note, hs, h]
      exact .inl ⟨this, this⟩
  · obtain h | h := h
    · refine .inl ⟨h.1, ?_⟩
      cases x <;> simp only [host, Log.test] at hr <;> rw [(PMF.mem_support_pure_iff _ _).1 hr] <;> split_ifs <;>
        first | exact h.2 | exact .inl h.2
    · exact .inr ⟨((host_shut h.1 d x).2 r hr).1, ((host_shut h.1 d x).2 r hr).2.trans h.2⟩
  · obtain h | h := h
    · exact iff_of_true h.2 h.1
    · rw [h.2]

theorem heaviestOnce : HeaviestOnce := fun F K B _ _ _ _ m s S _ A h => by
  have root : ∀ a b : ℝ≥0∞, a ^ 2 ≤ b ↔ a ≤ b ^ (2 : ℝ)⁻¹ := fun a b => by
    rw [ENNReal.le_rpow_inv_iff (by norm_num), ENNReal.rpow_two]
  refine (root _ _).2 (early m _ A _ fun d l hl => ?_)
  obtain e | ⟨T, v₀, v, ω, τ, he, hw, hv, hb, hs⟩ := h d l hl
  · rw [e]; exact (chance_false _ fun _ h => h).le.trans zero_le
  · exact (share_mono hs).trans ((root _ _).1 (heaviest F K B m s T S v₀ v ω τ he hw hv hb))

theorem guessAfterTests : GuessAfterTests := fun E _ _ c b A hb => by
  have one : ∀ N : Set (Key (Digit c)), (∃ v, N ⊆ {k | joined b k = v}) → share N ≤ blind c := fun N ⟨v, h⟩ =>
    (share_mono h).trans ((guess.1 E c b hb).2 v)
  refine ⟨fun h => early _ _ A _ fun d s hs => one _ (h d s hs), fun n hn h => ?_⟩
  refine (named _ n _ A _ hn fun d s hs => one _ (h d s hs)).trans (le_of_eq ?_)
  push_cast; rw [mul_comm (c : ℝ≥0∞)]

end LastingTransfers.Proof
