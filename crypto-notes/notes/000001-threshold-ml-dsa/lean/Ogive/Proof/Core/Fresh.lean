import Ogive.Proof.Core.FreshStep
/-! # The values at the inputs of a placing are new, unless an input is old -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
namespace Fresh
variable {ρ : Row} {M : Model ρ} (Λ : Laws M) (Even : Table → Prop) (w : Start)

theorem forged_via (h : Bytes → P Out) (pk : PK) (l : List Bytes) (o : Bytes × Sig) : (forged call pk l o).via h = forged h pk l o := by
  simp only [forged, Common.via_bind, via_accepts', via_digest', Common.via_call, Common.via_pure]
abbrev oldRun := run Even true (fun σ : State M => σ.key.isSome) (fun w c σ => (answer Λ w.a.2 w.s c σ).via (base w.g))
  (fun w o σ => σ.key.elim (pure false) fun r => forged (base w.g) (.of w.a (vector w.a.2 w.s r)) σ.placed o) w
abbrev newRun := run Even true (fun s : State M × Cover => s.1.key.isSome) (freshAnswer Λ)
  (fun w o s => s.1.key.elim (pure false) fun r => forged (look w.g s.2) (.of w.a (vector w.a.2 w.s r)) s.1.placed o) w
theorem run_le {out : PMF Bool} {μ : ℝ≥0∞} (N : ℕ) (hs : M.shift = unless' out (boxInt 5 (-4) 8))
    (hμ : ∀ v w1, (boxInt 5 (-4) 8).toOuterMeasure {y | ∃ j, (Rime.cells w.a.2 ρ.hid (v + w.a.2.app (modq y))).w1 j = w1} ≤ μ)
    (p : Prog (Call M) Call.Reply (Bytes × Sig)) : ∀ (n : ℕ) (σ : State M) (C T : Cover) (D : Finset Bytes), Law.Calls Call.isHash p n →
      σ.attempts.length ≤ M.cap → Long C → Held D (atop C T) → D.card + n + 8 * (M.cap - spent σ) ≤ N →
      worth (oldRun Λ Even w p σ) (atop C T) ≤ worth (newRun Λ Even w p (σ, C)) T + (M.cap - spent σ : ℕ) * (N * μ) := by
  induction p with
  | ret o =>
    intro n σ C T D _ _ hC hD _
    simp only [run]
    cases σ.key with
    | none => exact le_self_add
    | some r => simp only [Option.elim]; rw [← forged_via (base w.g), ← forged_via (look w.g C)]; exact via_le hC _ hD
  | draw q k ih =>
    intro n σ C T D calls inv hC hD room
    refine (worth_sample q _ _).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (worth_sample q _ _).symm))
    rw [← mean_add_const]; exact mean_mono _ fun b hb => ih b n σ C T D (calls b hb) inv hC hD room
  | ask c k ih =>
    intro n σ C T D calls inv hC hD room
    simp only [run]
    split_ifs with fair
    swap
    · exact le_self_add
    have quiet (h₁ : c.isHash = false) (h₂ : ∀ j mu, c ≠ .place j mu)
        (e : freshAnswer Λ w c (σ, C) = (fun y => (y.1, y.2, C)) <$> (answer Λ w.a.2 w.s c σ).via (base w.g)) :
        worth ((answer Λ w.a.2 w.s c σ).via (base w.g) >>= fun y => oldRun Λ Even w (k y.1) y.2) (atop C T) ≤
          worth (freshAnswer Λ w c (σ, C) >>= fun y => newRun Λ Even w (k y.1) y.2) T + (M.cap - spent σ : ℕ) * (N * μ) := by
      rw [e, bind_map_left]
      refine quiet_le Λ w σ c h₁ h₂ inv fun y l s => (ih y.1 _ y.2 C T D (calls.2 y.1) l hC hD (by omega)).trans ?_
      gcongr
    cases c with
    | hash y =>
      simp only [answer, freshAnswer, Common.via_map, Common.via_call, bind_map_left]
      have one : 1 ≤ n := calls.1
      exact read_le hC hD y fun v T' h => ih v (n - 1) σ C T' _ (calls.2 v) inv hC h (by have := Finset.card_insert_le y D; omega)
    | place j mu =>
      refine place_le Λ w σ (e' := (M.cap - (spent σ + 1) : ℕ) * (N * μ)) hs hμ hC hD inv j mu
        (ih none n σ C T D (calls.2 _) inv hC hD room) (fun r σ' C' D' l s top hC' hD' card => ?_) fun lt => ?_
      · exact s ▸ ih r n σ' C' T D' (calls.2 _) l hC' hD' (by omega)
      · rw [show M.cap - spent σ = M.cap - (spent σ + 1) + 1 by omega, Nat.cast_add_one, add_mul, one_mul]
        gcongr; omega
    | deal r => exact quiet rfl (fun _ _ h => by cases h) rfl
    | toss x => exact quiet rfl (fun _ _ h => by cases h) rfl
    | complete j off => exact quiet rfl (fun _ _ h => by cases h) rfl
    | release j => exact quiet rfl (fun _ _ h => by cases h) rfl
theorem mean_start (χ : PMF Pair) (μ : Mat → ℝ≥0∞) : mean (start χ) (fun w => μ w.a.2) = mean (unif Mat) μ := by
  simp only [start, mean_bind', mean_pure', mean_const, mean_unif_prod]
end Fresh
open Fresh
set_option exponentiation.threshold 900 in
theorem freshens : Freshens := by
  rintro new ρ M Λ Even χ B n ⟨out, hs⟩ calls
  obtain ⟨μ, small, hμ⟩ := new ρ.hid
  have n0 := chance_nonneg (fresh Even χ Λ) B
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), add_comm, ENNReal.ofReal_add n0 (by positivity), strict, fresh, onTable_mean, onTable_mean,
    avg_eq_mean, avg_eq_mean]
  refine (mean_mono _ (g' := fun w => _ + M.cap * ((n + 8 * M.cap : ℕ) * μ w.a.2)) fun w _ =>
    run_le Λ Even w (n + 8 * M.cap) hs (hμ w.a.2) (B w.a) n ⟨none, [], []⟩ (fun _ => none) (fun _ => none) ∅ (calls _) (Nat.zero_le _)
      (fun _ _ => rfl) (fun _ h => absurd rfl h) (by simp [spent])).trans ?_
  rw [mean_add, mean_mul, mean_mul, mean_start]
  refine add_le_add_right (((mul_le_mul_right (mul_le_mul_right small _) _)).trans_eq ?_) _
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
    ← Nat.cast_ofNat (R := ℝ) (n := 8), ← Nat.cast_mul, ← Nat.cast_add, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, mul_one_div, mul_div_assoc]
end Ogive.Core
