import RobustTables.Proof.Rate.Plan
import RobustTables.Proof.Luck

/-! # From a bound on sound ends to a bound on means -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (bits)
open RobustTables.Luck (flat lazy_le_sum_of_fixed)
open scoped ENNReal
namespace Join
variable {Z α β : Type} {V : Z → Type}

theorem lazy_ro (ν : (z : Z) → PMF (V z)) (a : Prog Z V α) (T : Tab V) : lazy ν a T = (lawWith (ro ν) a T).map Prod.fst := lazy_eq_lawWith ν a T
theorem mean_lazy_seq (ν : (z : Z) → PMF (V z)) (a : Prog Z V α) (f : α → Prog Z V β) (T : Tab V) (φ : β → ℝ≥0∞) :
    mean (lazy ν (a >>= f) T) φ = mean (lawWith (ro ν) a T) fun r => mean (lazy ν (f r.1) r.2) φ := by
  simp only [lazy_ro, mean_map, mean_lawWith_seq]
theorem mean_lazy (ν : (z : Z) → PMF (V z)) (a : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lazy ν a T) φ = mean (lawWith (ro ν) a T) fun r => φ r.1 := by
  simp only [lazy_ro, mean_map]
theorem mean_lazy_map (ν : (z : Z) → PMF (V z)) (a : Prog Z V α) (f : α → β) (T : Tab V) (φ : β → ℝ≥0∞) :
    mean (lazy ν (f <$> a) T) φ = mean (lazy ν a T) fun r => φ (f r) := by
  simp only [lazy_ro, mean_map, mean_lawWith_map]
theorem mean_biased_true (a : ℝ≥0∞) : mean (biased a) (fun b => ind (b = true)) = min a 1 := by
  rw [mean_biased, ind_pos rfl, ind_neg (by simp), mul_one, mul_zero, add_zero]
theorem lazy_weighed (ν : (z : Z) → PMF (V z)) (Q : ℕ) (t : ℝ≥0∞) (T : Tab V) : mean (lazy ν (weighed Q t : Prog Z V Prop) T) ind = min (t / (2 * Q)) 1 := by
  rw [weighed, mean_lazy_map, mean_lazy, mean_lawWith_sample]; exact mean_biased_true _
theorem scale_le (Q : ℕ) (t : ℝ≥0∞) : 2 * Q * min (t / (2 * Q)) 1 ≤ t :=
  (mul_le_mul_right (min_le_left _ _) _).trans ENNReal.mul_div_le
theorem le_scale {Q : ℕ} {t x v : ℝ≥0∞} (a : x ≤ 2 * Q + v) (b : x ≤ t + v) : x ≤ v + 2 * Q * min (t / (2 * Q)) 1 := by
  rcases Nat.eq_zero_or_pos Q with rfl | h
  · simpa using a
  · have n : (2 * Q : ℝ≥0∞) ≠ 0 := by simp [h.ne']
    have f : (2 * Q : ℝ≥0∞) ≠ ⊤ := by simp [ENNReal.mul_eq_top]
    rcases le_total (t / (2 * Q)) 1 with e | e
    · rwa [min_eq_left e, ENNReal.mul_div_cancel n f, add_comm]
    · rwa [min_eq_right e, mul_one, add_comm]

variable {p : Profile} {X : Firm p} (C : Finset p.Party) (Z : X.Cheats) (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n : ℕ)
/-- The run, with the oracles beside the hash drawn. -/
abbrev run := closed ν (played C C' Q key (together C Z Q next n))
/-- The Commits of honest code that the end of a run adds change nothing else. -/
theorem mean_ends (H : Bytes → Out) (φ : (Books p × X.Net Z.σ) × X.State → ℝ≥0∞) :
    mean (fixed (V := fun _ => Out) H (run C Z C' Q ν key next n)) φ = mean (ends C Z C' Q H ν key next n) fun r => φ (r.1, r.2.1) := by
  rw [ends, run, flat, flat, mean_lazy_seq, mean_lazy]
  refine mean_congr _ fun ⟨⟨r, s⟩, T⟩ _ => ?_
  dsimp only
  rw [bind_pure_comp, mean_lazy_map]
  exact (mean_const _ _).symm
theorem ran_eq (φ : Books p → ℝ≥0∞) : mean (ran C Z C' Q ν key next n) φ =
    mean (lazy (fun _ => unif Out) (run C Z C' Q ν key next n) fun _ => none) fun r => φ r.1.1 := by
  rw [ran, law_eq_lazy, mean_lazy_map]
/-- What holds at each end under each function holds at each end under a random oracle. -/
theorem ran_support {t : Books p → Prop} (h : ∀ H, ∀ r ∈ (ends C Z C' Q H ν key next n).support, t r.1.1) : ∀ B ∈ (ran C Z C' Q ν key next n).support, t B := by
  have := lazy_le_sum_of_fixed (ν := fun _ : Bytes => unif Out) (ι := Empty) (β := Unit) ∅ (run C Z C' Q ν key next n) nofun (fun r => ind (¬ t r.1.1)) 0 fun H => by
    rw [mean_ends, sum_empty]
    exact mean_le _ fun r hr => (ind_neg (not_not.2 (h H r hr))).le
  rw [sum_empty, ← ran_eq C Z C' Q ν key next n fun B => ind (¬ t B)] at this
  exact fun B hB => not_not.1 ((mean_ind_eq_zero _ _).1 (le_antisymm this zero_le) B hB)
/-- The chance of the last test under a fixed function. -/
theorem fixed_test (G : Gauge p) (H : Bytes → Out) (K : Book p) (V : Vault p) : mean (fixed (V := fun _ => Out) H (G.test C Q K V)) ind =
    mean (fixed (V := fun _ => Out) H (Prod.fst <$> (G.total Q K.committed (complete C K.called)).serve reads V)) fun t => min (t / (2 * Q)) 1 := by
  simp only [Gauge.test, Gauge.last, serve_seq, fixed_map, fixed_bind, mean_map, mean_bind]
  refine mean_congr _ fun r _ => ?_
  simp only [weighed, serve_map, serve_sample, fixed_map, fixed_sample, mean_map]
  exact mean_biased_true _
end Join
open Join

theorem master_of (down : Down) (rules : Rules) (counted : Counted) (late : DrawLate) (bound : MeanBound) : Master := by
  intro p X C C' Z Q L ε ν key next n h h' m G u v c δ fine calls ok hc hδ ends'
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  obtain ⟨D, B, ⟨c₁, c₂⟩, d⟩ := down p X C C' Q ε ν key _ _ h h' m fine calls
  have cf : #C' ≤ p.f := fine.card.le
  have ru := rules p C C' Q _ B fine.ok.profile fine.sub cf
  have co := counted p C C' Q _ B _ _ c₁ c₂
  rw [show h + 1088 * m + 600 * (66 * m) = h + 40688 * m by ring] at co
  let x := run C Z C' Q ν key next n
  let y : P Prop := x >>= fun r => G.test C L r.2.2.1.desk.book r.2.2.2
  let z : P Prop := (baseCode C C' Q B).serve (keepBy key D) {} >>= fun r => G.test C L r.1.2.2 r.2
  have s₁ : mean (lazy (fun _ => unif Out) x fun _ => none) (fun r => u r.1.1 + c) ≤ ∑ i : Fin 3, mean (lazy (fun _ => unif Out)
      (![(fun r => v r.1.1) <$> x, (fun t => 2 * L * ind t) <$> y, pure (2 * L * .ofReal (X.slip ε h' m))] i) fun _ => none) id := by
    refine lazy_le_sum_of_fixed _ _ _ _ _ _ fun H => ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fixed_map, fixed_pure, mean_map, mean_pure, id, y, fixed_bind,
      mean_mul, mean_bind, x, mean_ends]
    have pr := progress p X C C' Z Q ε H ν key next n h h' m fine calls
    rw [← mean_ind] at pr
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right pr _) _)
    rw [← mean_mul, ← mean_mul, ← mean_add, ← mean_add]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨a, b⟩ := ends' H r hr
    by_cases s : Sound C next H key r.1.1 r.1.2 r.2.1 r.2.2
    · refine le_add_right ?_
      rw [fixed_test, ← mean_mul, add_comm (v _), ← mean_add_const]
      exact le_mean _ fun t ht => (le_scale a (b s t ht)).trans_eq (add_comm _ _)
    · rw [ind_pos s, mul_one]
      exact a.trans (by rw [add_comm]; exact add_le_add_left le_self_add _)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mean_lazy_map, id, mean_mul, mean_add_const] at s₁
  have s₂ : law y (fun _ => none) True ≤ law z (fun _ => none) True + .ofReal ((3 * h' + 34 * m) * ε) := by
    have := d fun S l V => Prod.fst <$> (G.total L S (complete C l) >>= weighed L).serve reads V
    rw [← ENNReal.ofReal_toReal (law_top y), ← ENNReal.ofReal_toReal (law_top z), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  have s₃ : 2 * L * law z (fun _ => none) True ≤ L * (G.a + G.b) + (h + 40688 * m : ℕ) * (18 * L * .ofReal (bits 340)) := by
    refine le_trans ?_ (bound p key D G L _ _ (baseCode C C' Q B) (fun r => r.2.2.committed) (fun r => complete C r.2.2.called) ok ru co)
    refine (mul_le_mul_right (late p key D _ (baseCode C C' Q B) _ (fun r => G.last C L r.2.2) ru) _).trans ?_
    rw [← mean_ind_true, mean_lazy_seq, mean_lazy_seq, ← mean_mul]
    refine mean_mono _ fun r _ => ?_
    rw [Gauge.last, via_bind, mean_lazy_seq, mean_lazy, ← mean_mul]
    refine mean_mono _ fun t _ => ?_
    rw [show (weighed L t.1 : Reader p Prop).via (fromCells key r.1.2) = weighed L t.1 from rfl, lazy_weighed]
    exact scale_le L _
  rw [mean_ind_true, ← law_eq_lazy y, ← ran_eq, ← ran_eq] at s₁
  have e : mean (lazy (fun _ : Bytes => unif Out) (pure (2 * L * .ofReal (X.slip ε h' m)) : P ℝ≥0∞) fun _ => none) id = 2 * L * .ofReal (X.slip ε h' m) :=
    mean_pure _ _
  have sl : 0 ≤ X.slip ε h' m := by unfold slip bits; positivity
  refine ENNReal.le_of_add_le_add_right hc (s₁.trans ?_)
  rw [e]
  calc _ ≤ mean (ran C Z C' Q ν key next n) v + (c + L * δ + (h + 40688 * m : ℕ) * (18 * L * .ofReal (bits 340)) + 2 * L * .ofReal ((3 * h' + 34 * m) * ε)) +
        2 * L * .ofReal (X.slip ε h' m) := by
        gcongr
        refine (mul_le_mul_right s₂ _).trans ?_
        rw [mul_add]
        gcongr
        exact s₃.trans (by gcongr)
    _ = _ := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add sl (by positivity), ENNReal.ofReal_ofNat]
      ring

end RobustTables.Rate
