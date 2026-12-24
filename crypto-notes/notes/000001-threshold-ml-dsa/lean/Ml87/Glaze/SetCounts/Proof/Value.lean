import Ml87.Glaze.SetCounts.Proof.Round
-- A copy of `Glaze.SetCounts.Proof.Value` at the constants of ML-DSA-87.
/-! # The mean under slots as a function of the hidden values -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Common.Gauss Flurry.Bridged Finset Function Classical Real Matrix MeasureTheory ProbabilityTheory
open JointTest (Chal mix)
open Glaze.Game.Joined.Counted (power)
open scoped ENNReal
variable {n : ℕ} {W Y α : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}

instance kept : MeasurableSpace (List (Vec n ℤ)) := ⊤
instance : DiscreteMeasurableSpace (List (Vec n ℤ)) := ⟨fun _ => trivial⟩
abbrev Held (n : ℕ) := Space n × List (Vec n ℤ)
theorem arms_some {b : Book F Y} {l x B} (h : b.arms l x = some B) : b.held l = some B ∧ (∀ j, power x.c j ≤ F.peak) ∧ F.chance ≤ x.plain.toOuterMeasure {r | x.stop r.1 r.2} := by
  obtain ⟨a, c⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨a, of_decide_eq_true c⟩
theorem releases_some {b : Book F Y} {l j B x w} (h : b.releases l j = some (B, x, w)) :
    b.held l = some B ∧ B.armed[j]? = some (x, w) ∧ (F.tests → ∀ k, l = .inl k → ∀ r, b.spent k.1 r + power x.c r ≤ F.bound) := by
  simp only [Book.releases, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, a, _, c, d, rfl, rfl⟩ := h
  exact ⟨a, c, d⟩
theorem started_some (b : Book F Y) (l t v) : ∃ B, (b.started l t v).held l = some B := ⟨_, update_self ..⟩
theorem dropped_free {b : Book F Y} {l} (h : b.held l = none) : b.dropped l = b := by rw [Book.dropped, ← h, update_eq_self]
theorem measurable_at {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] {z : X → Z} (hz : Measurable z) {G : Z → X → ℝ≥0∞}
    (hG : ∀ a, Measurable (G a)) : Measurable fun x => G (z x) x :=
  (measurable_from_prod_countable_left (f := fun p : X × Z => G p.2 p.1) hG).comp (measurable_id.prodMk hz)

variable (ct : Chal → W) (g : α → Book F Y → ℝ≥0∞)
/-- A place that is free is not read. -/
theorem slots_update (p : Player F Y α) (l : F.Lane) (y : Held n) : ∀ b P V v, b.held l = none → slots ct g p b P V (update v l y) = slots ct g p b P V v := by
  induction p with
  | ret a => intro b P V v _; rfl
  | draw p f ih => intro b P V v h; exact mean_congr p fun x _ => ih x b P V v h
  | ask x f ih =>
    intro b P V v h
    have ne {k B} (e : b.held k = some B) : l ≠ k := fun c => by rw [c, e] at h; cases h
    rcases x with ⟨k, t, w⟩ | ⟨k, x⟩ | ⟨k, j⟩ | k <;> rw [slots, slots]
    · split_ifs
      · dsimp only
        split_ifs
        swap; · rfl
        refine lintegral_congr fun u => ?_
        by_cases e : l = k
        · rw [e, update_idem]
        · rw [update_comm e]; exact ih _ _ _ _ _ ((update_of_ne e _ _).trans h)
      · exact ih _ _ _ _ _ h
    · cases e : b.arms k x with
      | none => exact ih _ _ _ _ _ h
      | some B =>
        have := ne (arms_some e).1
        simp only [Option.elim_some, update_of_ne this.symm, update_comm this]
        exact mean_congr _ fun r _ => ih _ _ _ _ _ ((update_of_ne this _ _).trans h)
    · rcases e : b.releases k j with _ | ⟨B, x, w⟩
      · exact ih _ _ _ _ _ h
      · have := ne (releases_some e).1
        simp only [Option.elim_some, update_of_ne this.symm]
        exact ih _ _ _ _ _ ((update_of_ne this _ _).trans h)
    · cases e : b.held k with
      | none => rw [dropped_free e]; exact ih _ _ _ _ _ h
      | some B =>
        have := ne e
        simp only [Option.elim_some, update_of_ne this.symm]
        exact ih _ _ _ _ _ ((update_of_ne this _ _).trans h)
variable (fit : F.Fits) (tests : F.tests)
include fit tests
theorem slots_one (p : Player F Y α) : ∀ b P V v, Within b P → slots ct (fun _ _ => 1) p b P V v = 1 := by
  induction p with
  | ret a => intro b P V v _; rfl
  | draw p f ih => intro b P V v h; exact (mean_congr p fun x _ => ih x b P V v h).trans (mean_const ..)
  | ask x f ih =>
    intro b P V v h
    rcases x with ⟨k, t, w⟩ | ⟨k, x⟩ | ⟨k, j⟩ | k <;> rw [slots]
    · split_ifs with s
      · obtain ⟨B, e⟩ := started_some b k t w
        have := (h.started fit s e).2
        simp only [e, Option.elim_some, if_pos (this.psd fit), ih _ _ _ _ _ this, lintegral_const, measure_univ, mul_one]
      · exact ih _ _ _ _ _ h
    · cases e : b.arms k x with
      | none => exact ih _ _ _ _ _ h
      | some B => exact (mean_congr _ fun r _ => ih _ _ _ _ _ (h.armed fit (arms_some e).1 (arms_some e).2.1 _)).trans (mean_const ..)
    · rcases e : b.releases k j with _ | ⟨B, x, w⟩
      · exact ih _ _ _ _ _ h
      · exact ih _ _ _ _ _ (h.released fit (releases_some e).1 ((releases_some e).2.2 tests))
    · cases e : b.held k with
      | none => rw [dropped_free e]; exact ih _ _ _ _ _ h
      | some B => exact ih _ _ _ _ _ (h.dropped fit e)
theorem measurable_slots [Countable Y] (p : Player F Y α) : ∀ b P, Within b P → Measurable fun q : Space n × (F.Lane → Held n) => slots ct g p b P q.1 q.2 := by
  induction p with
  | ret a => intro b P _; exact measurable_const
  | draw p f ih => intro b P h; exact measurable_mean p fun x => ih x b P h
  | ask x f ih =>
    intro b P h
    have at' (k : F.Lane) : Measurable fun q : Space n × (F.Lane → Held n) => q.2 k := (measurable_pi_apply k).comp measurable_snd
    rcases x with ⟨k, t, w⟩ | ⟨k, x⟩ | ⟨k, j⟩ | k <;> unfold slots
    · split_ifs with s
      · obtain ⟨B, e⟩ := started_some b k t w
        have := (h.started fit s e).2
        simp only [e, Option.elim_some, if_pos (this.psd fit)]
        refine measurable_normal ((continuous_app _).measurable.comp measurable_fst) _ (G := fun p : Space n × Space n × (F.Lane → Held n) =>
          slots ct g (f ()) (b.started k t w) (P - diagonal (B.slot F)) (p.2.1 - p.1) (update p.2.2 k (p.1, []))) ?_
        exact (ih _ _ _ this).comp ((measurable_snd.fst.sub measurable_fst).prodMk (measurable_update'.comp (measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_const))))
      · exact ih _ _ _ h
    · cases e : b.arms k x with
      | none => exact ih _ _ _ h
      | some B =>
        obtain ⟨a, c, d⟩ := arms_some e
        refine measurable_kept ct fit ((h.fine k B a).1.fine_le fit) (at' k).fst fun r => ?_
        exact (ih _ _ _ (h.armed fit a c _)).comp (measurable_fst.prodMk (measurable_update'.comp (measurable_snd.prodMk ((at' k).fst.prodMk
          ((measurable_from_top (f := (r.1 :: ·))).comp (at' k).snd)))))
    · rcases e : b.releases k j with _ | ⟨B, x, w⟩
      · exact ih _ _ _ h
      · refine measurable_at (at' k).snd (G := fun L q => slots ct g (f (some (L.getD j 0))) (b.released k x.c) _
          (q.1 + ((q.2 k).1 - onto (B.back x) (WithLp.toLp 2 fun i => L.getD j 0 i + B.shift x i))) q.2) fun L => ?_
        exact (ih _ _ _ (h.released fit (releases_some e).1 ((releases_some e).2.2 tests))).comp ((measurable_fst.add ((at' k).fst.sub_const _)).prodMk measurable_snd)
    · cases e : b.held k with
      | none => rw [dropped_free e]; exact ih _ _ _ h
      | some B => exact (ih _ _ _ (h.dropped fit e)).comp ((measurable_fst.add (at' k).fst).prodMk measurable_snd)
omit fit tests
theorem defined : Defined := fun _ _ _ _ _ _ _ fit tests ct _ p =>
  ⟨fun _ => slots_one ct fit tests p _ _ _ _ (within_empty fit), fun g => (measurable_slots ct g fit tests p _ _ (within_empty fit)).comp measurable_prodMk_right⟩
theorem fine_started (fit : F.Fits) {b : Book F Y} {l t w B} (s : b.Starts l t w) (e : B ∈ (b.started l t w).held l) : Fine F B := by
  have e' : ((Book.empty : Book F Y).started l t w).held l = some B := by
    have := Option.mem_def.1 e
    simpa only [Book.started, update_self] using this
  exact (((within_empty fit).started fit (l := l) ⟨rfl, s.2⟩ e').2.fine l B e').1
theorem stops : Stops := fun _ _ _ _ _ _ _ fit even _ _ _ _ s _ e x ct V => stops_band x ct fit even ((fine_started fit s e).fine_le fit) V
theorem steps : Steps := fun _ _ _ _ _ _ F fit _ _ _ _ s B e x hc => by
  have h := fine_started fit s e
  refine ⟨?_, ?_, fun i => ?_⟩
  · by_cases z : B.e = 0
    · have p : B.part F = 0 := funext fun i => if_pos z
      simpa [z, p] using PosSemidef.zero
    have pos := h.slot_pos fit z
    have part (i) : (B.t • B.part F) i = B.t * F.η * F.least i.divNat := by simp only [Pi.smul_apply, nsmul_eq_mul, Block.part, if_neg z, mul_assoc]
    have := cov_psd (PosDef.diagonal pos) (B.e • times x.c) (v := B.t • B.part F) (fun i => by rw [part]; exact mul_pos (mul_pos (h.t_pos fit) (eta_pos fit)) (fit.2.2.2.2.1 _))
      (h.covers fit hc (.inr fun i => (part i).ge))
    rwa [show (diagonal (B.slot F))⁻¹ = diagonal (B.slot F)⁻¹ from Matrix.inv_eq_left_inv (by
      rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => inv_mul_cancel₀ (pos i).ne'))] at this
  · rcases h.cov_ge fit with z | z
    · simpa [z] using (h.slot_psd fit).smul (eta_pos fit).le
    refine psd_of (by rw [transpose_sub, transpose_smul, diagonal_transpose, Block.back, conj_symm]) fun y => ?_
    have := eta_pos fit
    rw [sub_mulVec, dotProduct_sub, sub_nonneg, smul_mulVec, dotProduct_smul, slot_eq, quad_over fit]
    refine (gain_le fit _ _ (h.t_pos fit) z y).trans ((mul_le_mul_of_nonneg_left (en_le hc _) (by positivity)).trans_eq ?_)
    rw [sq, smul_eq_mul]; field_simp
  · have a := h.floor i; have c := h.part_le fit i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Block.cov] at a ⊢
    linarith
end SetCounts
