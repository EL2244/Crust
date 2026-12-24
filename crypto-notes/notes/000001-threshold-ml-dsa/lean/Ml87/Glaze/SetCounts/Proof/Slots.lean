import Ml87.Glaze.SetCounts.Proof.Value
-- A copy of `Glaze.SetCounts.Proof.Slots` at the constants of ML-DSA-87.
/-! # Lemma 4: the first half against slots, as means over what the open slots hold -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Common.Gauss Flurry.Bridged Finset Function Classical Real Matrix MeasureTheory ProbabilityTheory Block
open JointTest (Chal mix)
open Glaze.Game.Joined.Counted (power)
open scoped ENNReal
variable {n : ℕ} {W Y α : Type} [AddCommGroup W] [Fintype W] (F : Frame n W) (s : Space n) (ct : Chal → W) (B : Block n W Y)

/-- The vector of a slot, and the kept vectors with their weights. -/
def law : List (Attempt n W Y × W) → Measure (Held n)
  | [] => (N (app (diagonal (B.slot F)) s) (diagonal (B.slot F))).map (·, [])
  | x :: l => .sum fun z => ((law l).withDensity fun p => ω F B x.1 ct x.2 p.1 z).map fun p => (p.1, z :: p.2)
theorem law_armed (a) : ∀ l, law F s ct { B with armed := a } l = law F s ct B l
  | [] => rfl
  | x :: l => by rw [law, law, law_armed a l]; rfl
theorem measurable_cons (z : Vec n ℤ) : Measurable fun p : Held n => ((p.1, z :: p.2) : Held n) :=
  measurable_fst.prodMk ((measurable_from_top (f := (z :: ·))).comp measurable_snd)
theorem law_nil {G : Held n → ℝ≥0∞} (hG : Measurable G) : ∫⁻ p, G p ∂law F s ct B [] = ∫⁻ u, G (u, []) ∂N (app (diagonal (B.slot F)) s) (diagonal (B.slot F)) :=
  lintegral_map hG measurable_prodMk_right
theorem law_cons (x l) {G : Held n → ℝ≥0∞} (hG : Measurable G) : ∫⁻ p, G p ∂law F s ct B (x :: l) = ∫⁻ p, ∑' z, ω F B x.1 ct x.2 p.1 z * G (p.1, z :: p.2) ∂law F s ct B l := by
  have m (z) : Measurable fun p : Held n => ω F B x.1 ct x.2 p.1 z := (measurable_ω F B x.1 ct x.2 z).comp measurable_fst
  rw [law, lintegral_sum_measure, lintegral_tsum (f := fun z (p : Held n) => ω F B x.1 ct x.2 p.1 z * G (p.1, z :: p.2)) fun z => ((m z).mul (hG.comp (measurable_cons z))).aemeasurable]
  exact tsum_congr fun z => by rw [lintegral_map hG (measurable_cons z), lintegral_withDensity_eq_lintegral_mul _ (m z) (g := fun p : Held n => G (p.1, z :: p.2)) (hG.comp (measurable_cons z))]; rfl
variable {F B}
section Laws
variable (fit : F.Fits) (even : F.Even)
include fit even
section
variable (fine : F.floor ≤ B.fine F)
include fine
theorem law_finite : ∀ l, IsFiniteMeasure (law F s ct B l)
  | [] => by rw [law]; infer_instance
  | x :: l => ⟨by
    have := law_finite l
    rw [← lintegral_one, law_cons F s ct B x l measurable_const]
    refine (lintegral_mono fun p => (le_of_eq (by simp only [mul_one])).trans (ω_band x.1 ct fit even fine x.2 p.1).2).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top es_top.lt_top) (ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (lo_ne fit).bot_lt) hi_top.lt_top)) (measure_lt_top ..)⟩
theorem base_le {G : Space n → ℝ≥0∞} (hG : Measurable G) : ∀ l, ∫⁻ u, G u ∂N (app (diagonal (B.slot F)) s) (diagonal (B.slot F)) ≤ ∫⁻ p, G p.1 ∂law F s ct B l
  | [] => (law_nil F s ct B (hG.comp measurable_fst)).ge
  | x :: l => by
    rw [law_cons F s ct B x l (G := fun p => G p.1) (hG.comp measurable_fst)]
    refine (base_le hG l).trans (lintegral_mono fun p => ?_)
    simp only [ENNReal.tsum_mul_right]
    exact le_mul_of_one_le_left' (ω_band x.1 ct fit even fine x.2 p.1).1
theorem pick_le {G : Vec n ℤ → Space n → ℝ≥0∞} (hG : ∀ z, Measurable (G z)) {x} : ∀ l j, l[j]? = some x →
    ∫⁻ u, ∑' z, ω F B x.1 ct x.2 u z * G z u ∂N (app (diagonal (B.slot F)) s) (diagonal (B.slot F)) ≤ ∫⁻ p, G (p.2.getD j 0) p.1 ∂law F s ct B l
  | [], _, h => by simp at h
  | y :: l, j, h => by
    rw [law_cons F s ct B y l (G := fun p => G (p.2.getD j 0) p.1) (measurable_at measurable_snd (G := fun (L : List (Vec n ℤ)) (p : Held n) => G (L.getD j 0) p.1) fun L => (hG _).comp measurable_fst)]
    cases j with
    | zero =>
      obtain rfl : y = x := by simpa using h
      exact base_le s ct fit even fine (Measurable.tsum fun z => (measurable_ω F B y.1 ct y.2 z).mul (hG z)) l
    | succ j =>
      refine (pick_le hG l j (by simpa using h)).trans (lintegral_mono fun p => ?_)
      simp only [List.getD_cons_succ, ENNReal.tsum_mul_right]
      exact le_mul_of_one_le_left' (ω_band y.1 ct fit even fine y.2 p.1).1
end

omit fit even in
variable (F) in
/-- The measure at each place. -/
def laws (b : Book F Y) (l : F.Lane) : Measure (Held n) := (b.held l).elim (.dirac (0, [])) fun B => law F s ct B B.armed
theorem laws_finite {b : Book F Y} {P} (h : Within b P) (l) : IsFiniteMeasure (laws F s ct b l) := by
  unfold laws
  cases e : b.held l with
  | none => exact inferInstanceAs (IsFiniteMeasure (.dirac _))
  | some B => exact law_finite s ct fit even ((h.fine l B e).1.fine_le fit) _
end Laws
section Marginal
variable {δ X : Type} [DecidableEq δ] [MeasurableSpace X] {μ μ' : δ → Measure X} {O : Finset δ} {r : δ → X}
theorem marg_congr (h : ∀ i ∈ O, μ i = μ' i) (G : (δ → X) → ℝ≥0∞) : lmarginal μ O G r = lmarginal μ' O G r := by
  have : (fun i : O => μ i) = fun i : O => μ' i := funext fun i => h i i.2
  simp only [lmarginal, this]
theorem marg_mean {β : Type} (p : PMF β) {G : β → (δ → X) → ℝ≥0∞} (hG : ∀ b, Measurable (G b)) : lmarginal μ O (fun w => mean p fun b => G b w) r = mean p fun b => lmarginal μ O (G b) r :=
  lintegral_mean _ p (g := fun y b => G b (updateFinset r O y)) fun b => (hG b).comp measurable_updateFinset
theorem marg_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (G : (δ → X) → ℝ≥0∞) : lmarginal μ O (fun w => c * G w) r = c * lmarginal μ O G r := lintegral_const_mul' _ _ hc
theorem meas_slot {G : (δ → X) → ℝ≥0∞} (hG : Measurable G) (i : δ) (ν : Measure X) [SFinite ν] : Measurable fun w => ∫⁻ p, G (update w i p) ∂ν :=
  (hG.comp measurable_update').lintegral_prod_right'
end Marginal

variable (g : α → Book F Y → ℝ≥0∞)
/-- The mean under slots, over the account. -/
def copy (p : Player F Y α) (b : Book F Y) (P : Square n) (v : F.Lane → Held n) : ℝ≥0∞ := ∫⁻ V, slots ct g p b P V v ∂N (app P s) P
variable [Countable Y] (fit : F.Fits) (even : F.Even) (tests : F.tests) {b : Book F Y} {P : Square n}
include fit even tests
theorem measurable_copy (p) (h : Within b P) : Measurable (copy s ct g p b P) := (measurable_slots ct g fit tests p b P h).lintegral_prod_left'
theorem measurable_one (p) (h : Within b P) (v) : Measurable fun V => slots ct g p b P V v := (measurable_slots ct g fit tests p b P h).comp measurable_prodMk_right
variable (h : Within b P) {l : F.Lane}
include h
theorem copy_start {t w} (st : b.Starts l t w) (f v) : copy s ct g (.ask (.start l t w) f) b P v =
    ∫⁻ p, copy s ct g (f ()) (b.started l t w) (P - diagonal (((b.started l t w).held l).elim 0 (·.slot F))) (update v l p) ∂laws F s ct (b.started l t w) l := by
  obtain ⟨B, e⟩ := started_some b l t w
  obtain ⟨a, h'⟩ := h.started fit st e
  simp only [laws, e, Option.elim_some, a]
  rw [law_nil F s ct B (G := fun p => copy s ct g (f ()) (b.started l t w) (P - diagonal (B.slot F)) (update v l p)) ((measurable_copy s ct g fit even tests _ h').comp (measurable_update v))]
  simp only [copy, slots, if_pos st, e, Option.elim_some, if_pos (h'.psd fit)]
  exact split_law ((h'.fine l B e).1.slot_cases fit) (h'.psd fit) s (G := fun p => slots ct g (f ()) (b.started l t w) (P - diagonal (B.slot F)) p.2 (update v l (p.1, [])))
    ((measurable_slots ct g fit tests _ _ _ h').comp (measurable_snd.prodMk ((measurable_update v).comp (measurable_fst.prodMk measurable_const))))
theorem copy_arm {x B} (e : b.arms l x = some B) (f v) :
    (mean (given x.plain fun r => x.stop r.1 r.2) fun r => ∫⁻ p, copy s ct g (f (some r)) (b.armed l B x r.1) P (update v l p) ∂laws F s ct (b.armed l B x r.1) l) ≤
      es F ^ (B.t + 2) * ∫⁻ p, copy s ct g (.ask (.arm l x) f) b P (update v l p) ∂laws F s ct b l := by
  obtain ⟨a, c, d⟩ := arms_some e
  have m (r : W × Y) := measurable_copy s ct g fit even tests (f (some r)) (h.armed fit a c r.1)
  have one (r : W × Y) : laws F s ct (b.armed l B x r.1) l = law F s ct B ((x, r.1) :: B.armed) := by
    simp only [laws, Book.armed, update_self, Option.elim_some, law_armed]
  have two (r : W × Y) := law_cons F s ct B (x, r.1) B.armed (G := fun p => copy s ct g (f (some r)) (b.armed l B x r.1) P (update v l p)) ((m r).comp (measurable_update v))
  simp only [one, two]
  rw [← lintegral_mean _ _ (g := fun (p : Held n) (r : W × Y) => ∑' z, ω F B x ct r.1 p.1 z * copy s ct g (f (some r)) (b.armed l B x r.1) P (update v l (p.1, z :: p.2)))
      fun r => Measurable.tsum fun z => ((measurable_ω F B x ct r.1 z).comp measurable_fst).mul (((m r).comp (measurable_update v)).comp (measurable_cons z)),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top es_top), laws, a, Option.elim_some]
  refine lintegral_mono fun p => (kept_ge ct fit even ((h.fine l B a).1.fine_le fit) (fit.2.2.2.2.2.2.2.2.2.2.2.trans_le d).ne' p.1 fun r z => copy s ct g (f (some r)) (b.armed l B x r.1) P (update v l (p.1, z :: p.2))).trans_eq ?_
  simp only [copy, slots, e, Option.elim_some, update_self, update_idem]
  rw [lintegral_mean _ _ fun r => measurable_one ct g fit even tests _ (h.armed fit a c _) _]
theorem copy_drop {B} (e : b.held l = some B) (f v) :
    copy s ct g (f ()) (b.dropped l) (P + diagonal (B.slot F)) v ≤ ∫⁻ p, copy s ct g (.ask (.drop l) f) b P (update v l p) ∂laws F s ct b l := by
  have m := measurable_one ct g fit even tests (f ()) (h.dropped fit e) v
  have fine := (h.fine l B e).1
  rw [copy, ← add_law (fine.slot_psd fit) (h.psd fit) s m, laws, e, Option.elim_some]
  refine (base_le s ct fit even (fine.fine_le fit) (m.comp (measurable_snd.add measurable_fst)).lintegral_prod_right' _).trans_eq (lintegral_congr fun p => ?_)
  simp only [copy, slots, e, Option.elim_some, update_self, slots_update ct g _ l _ (b.dropped l) _ _ _ (update_self ..)]
  rfl
omit s ct in
theorem copy_release (s : Vec n ℤ) {j B x w} (e : b.releases l j = some (B, x, w)) (f v) : let ct := fun c => F.image (scale c s); let s' : Space n := WithLp.toLp 2 fun i => s i
    (mean (B.release F s x w) fun z => copy s' ct g (f (some z)) (b.released l x.c) (P + (diagonal (B.slot F) - B.back x * (B.e • times x.c))) v) ≤
      ∫⁻ p, copy s' ct g (.ask (.release l j) f) b P (update v l p) ∂laws F s' ct b l := by
  intro ct s'
  obtain ⟨a, c, d⟩ := releases_some e
  have fine := (h.fine l B a).1
  have peak := fine.peaks _ (List.mem_of_getElem? c)
  have h' := h.released fit a (d tests)
  let H (z : Vec n ℤ) (u : Space n) := ∫⁻ V, slots ct g (f (some z)) (b.released l x.c) (P + (diagonal (B.slot F) - B.back x * (B.e • times x.c))) (V + u) v ∂N (app P s') P
  have m (z) : Measurable (H z) := ((measurable_one ct g fit even tests _ h' v).comp (measurable_snd.add measurable_fst)).lintegral_prod_right'
  have m' (z : Vec n ℤ) : Measurable fun u => H z (u - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i)) := (m z).comp (measurable_sub_const _)
  rw [laws, a, Option.elim_some]
  refine le_trans ?_ ((pick_le s' ct fit even (fine.fine_le fit) m' _ j c).trans_eq (lintegral_congr fun p => ?_))
  · rw [lintegral_tsum (f := fun z u => ω F B x ct w u z * H z (u - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i))) fun z => ((measurable_ω F B x ct w z).mul (m' z)).aemeasurable]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have k : es F ^ B.t * (many W * (lo F)⁻¹ * ind (B.last F x ct z = w)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top es_top) (ENNReal.mul_ne_top (ENNReal.mul_ne_top many_top (ENNReal.inv_ne_top.2 (lo_ne fit))) (ind_ne_top _))
    have r := release n W Y F fit even B s x w fine.one fine.floor z
    simp only [es_pow fit, last_iff] at r
    have o (u) : ω F B x ct w u z * H z (u - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i)) = es F ^ B.t * (many W * (lo F)⁻¹ * ind (B.last F x ct z = w)) *
      (soft F B x u z * H z (u - onto (B.back x) (WithLp.toLp 2 fun i => z i + B.shift x i))) := by rw [ω]; ring
    simp only [o]
    rw [lintegral_const_mul' _ _ k, seen_release fit fine peak _ z (m z), add_law (fine.rest_psd fit peak) (h.psd fit) s' (measurable_one ct g fit even tests _ h' v), ← mul_assoc]
    refine mul_le_mul_left (r.trans ((mul_le_mul_right (given_le fit even (wide_le fit fine.floor fine.one) _ _ z) _).trans_eq ?_)) _
    simp only [last_iff, mul_assoc]; rfl
  · simp only [copy, slots, e, Option.elim_some, update_self, H, slots_update ct g _ l _ (b.released l x.c) _ _ _ (update_self ..)]
omit h s ct g in
theorem within (s : Vec n ℤ) (g : α → Book F Y → ℝ≥0∞) (p : Player F Y α) : let ct := fun c => F.image (scale c s); let s' : Space n := WithLp.toLp 2 fun i => s i
    ∀ b P O r, Within b P → (∀ l, l ∈ O ↔ b.held l ≠ none) → es F ^ b.paid * mean (lawWith (firstHalf s) p b) (fun r => g r.1 r.2) ≤
      lmarginal (laws F s' ct b) O (copy s' ct (fun a b => .ofReal (F.smooth ^ b.paid) * g a b) p b P) r := by
  intro ct s'
  set g' : α → Book F Y → ℝ≥0∞ := fun a b => .ofReal (F.smooth ^ b.paid) * g a b with hg
  have mc {b P} (p) (h : Within b P) := measurable_copy s' ct g' fit even tests p h
  induction p with
  | ret a =>
    intro b P O r h _
    have := laws_finite s' ct fit even h
    have e : copy s' ct g' (.ret a) b P = fun _ => es F ^ b.paid * g a b := funext fun v => by simp only [copy, slots, hg, es_pow fit, lintegral_const, measure_univ, mul_one]
    rw [e, lmarginal, lintegral_const, Measure.pi_univ, lawWith, mean_pure]
    refine le_mul_of_one_le_right' (one_le_prod' fun l _ => ?_)
    unfold laws
    cases e : b.held l with
    | none => simp
    | some B => simpa using base_le s' ct fit even ((h.fine l B e).1.fine_le fit) (G := fun _ => 1) measurable_const B.armed
  | draw q f ih =>
    intro b P O r h o
    have e : copy s' ct g' (.draw q f) b P = fun v => mean q fun y => copy s' ct g' (f y) b P v :=
      funext fun v => lintegral_mean _ q (g := fun V y => slots ct g' (f y) b P V v) fun y => measurable_one ct g' fit even tests _ h v
    rw [e, marg_mean q fun y => mc _ h, lawWith, mean_bind, ← mean_mul]
    exact mean_mono q fun y _ => ih y b P O r h o
  | ask x f ih =>
    intro b P O r h o
    have := laws_finite s' ct fit even h
    have off {l} {b' : Book F Y} {y} (e : b'.held = update b.held l y) {O' : Finset F.Lane} (n : l ∉ O') (G r) : lmarginal (laws F s' ct b') O' G r = lmarginal (laws F s' ct b) O' G r :=
      marg_congr (fun i m => by rw [laws, laws, e, update_of_ne (ne_of_mem_of_not_mem m n)]) G
    have less (l) (k) : k ∈ O.erase l ↔ update b.held l none k ≠ none := by by_cases c : k = l <;> simp [c, o]
    have mem {l B} (e : b.held l = some B) : l ∈ O := (o l).2 (by simp [e])
    rw [lawWith, mean_bind]
    rcases x with ⟨l, t, w⟩ | ⟨l, x⟩ | ⟨l, j⟩ | l <;> rw [firstHalf]
    · rw [mean_pure']
      by_cases st : b.Starts l t w
      swap
      · rw [if_neg st, show copy s' ct g' (.ask (.start l t w) f) b P = copy s' ct g' (f ()) b P from funext fun v => by simp only [copy, slots, if_neg st]]
        exact ih () b P O r h o
      obtain ⟨B, e⟩ := started_some b l t w
      have h' := (h.started fit st e).2
      have new : l ∉ O := fun m => (o l).1 m st.1
      have := laws_finite s' ct fit even h'
      have := ih () _ _ (insert l O) r h' fun k => by by_cases c : k = l <;> simp [Book.started, c, o]
      rw [lmarginal_insert' _ (mc _ h') new, off rfl new] at this
      simp only [if_pos st, funext (copy_start s' ct g' fit even tests h st f), e, Option.elim_some]
      exact this
    · cases e : b.arms l x with
      | none =>
        rw [Option.elim_none, mean_pure', show copy s' ct g' (.ask (.arm l x) f) b P = copy s' ct g' (f none) b P from funext fun v => by simp only [copy, slots, e, Option.elim_none]]
        exact ih none b P O r h o
      | some B =>
        obtain ⟨a, c, d⟩ := arms_some e
        have k0 : es F ^ (B.t + 2) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le (one_le_es fit)).ne'
        rw [Option.elim_some, mean_map', ← ENNReal.mul_le_mul_iff_right k0 (ENNReal.pow_ne_top es_top), ← mul_assoc, ← pow_add, add_comm, ← mean_mul,
          lmarginal_erase' _ (mc _ h) (mem a), ← marg_mul (ENNReal.pow_ne_top es_top)]
        refine le_trans ?_ (lmarginal_mono (fun v => copy_arm s' ct g' fit even tests h e f v) r)
        rw [marg_mean _ fun y => by have := laws_finite s' ct fit even (h.armed fit a c y.1); exact meas_slot (mc _ (h.armed fit a c y.1)) l _]
        refine mean_mono _ fun y _ => ?_
        have := laws_finite s' ct fit even (h.armed fit a c y.1)
        have := ih (some y) _ P O r (h.armed fit a c y.1) fun k => by by_cases c : k = l <;> simp [Book.armed, c, o, a]
        rwa [lmarginal_erase' _ (mc _ (h.armed fit a c y.1)) (mem a), off rfl (notMem_erase l O)] at this
    · rcases e : b.releases l j with _ | ⟨B, x, w⟩
      · rw [Option.elim_none, mean_pure', show copy s' ct g' (.ask (.release l j) f) b P = copy s' ct g' (f none) b P from funext fun v => by simp only [copy, slots, e, Option.elim_none]]
        exact ih none b P O r h o
      · obtain ⟨a, c, d⟩ := releases_some e
        have h' := h.released fit a (d tests)
        simp only [Option.elim_some]
        rw [mean_map', ← mean_mul, lmarginal_erase' _ (mc _ h) (mem a)]
        refine le_trans ?_ (lmarginal_mono (fun v => copy_release g' fit even tests h s e f v) r)
        rw [marg_mean _ fun z => mc _ h']
        exact mean_mono _ fun z _ => (ih (some z) _ _ _ r h' (less l)).trans_eq (off rfl (notMem_erase l O) _ _)
    · rw [mean_pure']
      cases e : b.held l with
      | none =>
        rw [dropped_free e, show copy s' ct g' (.ask (.drop l) f) b P = copy s' ct g' (f ()) b P from funext fun v => by simp only [copy, slots, e, Option.elim_none, dropped_free e]]
        exact ih () b P O r h o
      | some B =>
        rw [lmarginal_erase' _ (mc _ h) (mem e)]
        exact ((ih () _ _ _ r (h.dropped fit e) (less l)).trans_eq (off rfl (notMem_erase l O) _ _)).trans (lmarginal_mono (fun v => copy_drop s' ct g' fit even tests h e f v) r)
omit h s ct g fit even tests in
theorem slotted : Slots := fun _ _ _ _ _ _ _ fit even tests s _ p g => by
  have := within fit even tests s g p _ _ ∅ (fun _ => (0, [])) (within_empty fit) fun _ => by simp [Book.empty]
  rwa [lmarginal_empty, show (Book.empty : Book _ _).paid = 0 from rfl, pow_zero, one_mul] at this
end SetCounts
