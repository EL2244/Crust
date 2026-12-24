import CompressedOracle.Picture
/-! Functions of the oracle in the plain picture. -/
open Finset Classical Matrix
noncomputable section
namespace QueryPcd.Pic
variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  {cl : Cu → ι} (π : Pic F Cu Y C Pt) {M M' M'' : Type} [Fintype M] [Fintype M'] [Fintype M'']
set_option linter.unusedSectionVars false
theorem shift {β : Type} [AddCommMonoid β] (p : F) (H : Cu → Y) (φ : F → β) :
    ∑ f ∈ univ.filter fun f => π.r f = H + π.r p, φ f = ∑ f ∈ univ.filter fun f => π.r f = H, φ (f + p) := by
  rw [sum_filter, sum_filter, ← Equiv.sum_comp (Equiv.addRight p)]
  simp
theorem star_mul_self (c : C) (f : F) : star (π.ch c f) * π.ch c f = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', AddChar.norm_apply]; simp
theorem vanish (H : Cu → Y) {c c' : C} {g : F} (h0 : π.r g = 0) (n : π.ch c g ≠ π.ch c' g) (φ : F → ℂ) (inv : ∀ f, φ (f + g) = φ f) :
    ∑ f ∈ univ.filter fun f => π.r f = H, star (π.ch c' f) * π.ch c f * φ f = 0 := by
  have a := π.shift g H fun f => star (π.ch c' f) * π.ch c f * φ f
  rw [h0, add_zero] at a
  have u := π.star_mul_self c' g
  refine (mul_eq_zero.1 (?_ : (π.ch c' g - π.ch c g) * _ = 0)).resolve_left (sub_ne_zero.2 n.symm)
  rw [sub_mul, sub_eq_zero]
  conv_lhs => rw [a]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [AddChar.map_add_eq_mul, star_mul', inv]
  linear_combination (star (π.ch c' f) * π.ch c f * π.ch c g * φ f) * u
theorem compl' {f f' : F} (h : π.r f = π.r f') : ∑ c, star (π.ch c f) * π.ch c f' = if f = f' then (Fintype.card C : ℂ) else 0 := by
  split_ifs with e
  · subst e; simp only [π.star_mul_self]; simp
  · rw [← π.compl (f' - f) (sub_ne_zero.2 (Ne.symm e)) (by rw [map_sub, h, sub_self])]
    refine sum_congr rfl fun c _ => ?_
    have u := π.star_mul_self c f
    have : π.ch c f' = π.ch c (f' - f) * π.ch c f := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [this]; linear_combination π.ch c (f' - f) * u
theorem card_fib (H : Cu → Y) : #(univ.filter fun f => π.r f = H) = Fintype.card C := by
  obtain ⟨p, rfl⟩ := π.onto H
  have a := π.shift p 0 fun _ => (1 : ℂ)
  have b : ∑ f ∈ univ.filter fun f => π.r f = 0, ∑ c, star (π.ch c 0) * π.ch c f = Fintype.card C := by
    rw [sum_congr rfl fun f hf => π.compl' (f := 0) (f' := f) (by rw [map_zero, (mem_filter.1 hf).2])]
    simp
  rw [sum_comm, sum_eq_single π.c0 (fun c _ n => by
    obtain ⟨g, hg⟩ := not_forall.1 fun h => n (π.orth c π.c0 h)
    push Not at hg
    simpa [π.ch0] using π.vanish 0 hg.1 hg.2 (fun _ => 1) fun _ => rfl) (by simp)] at b
  simp only [π.ch0, star_one, mul_one] at b
  rw [zero_add, b] at a
  exact_mod_cast (by simpa using a : ((#(univ.filter fun f => π.r f = π.r p) : ℕ) : ℂ) = Fintype.card C)
include π in
theorem cardC : (Fintype.card C : ℂ) ≠ 0 := by
  have : Nonempty C := ⟨π.c0⟩
  exact_mod_cast Fintype.card_ne_zero
theorem orth' (H : Cu → Y) (c c' : C) :
    ∑ f ∈ univ.filter fun f => π.r f = H, star (π.ch c' f) * π.ch c f = if c' = c then (Fintype.card C : ℂ) else 0 := by
  split_ifs with e
  · subst e; simp only [π.star_mul_self]; simp [π.card_fib]
  · obtain ⟨g, hg⟩ := not_forall.1 fun h => e (π.orth c c' h).symm
    push Not at hg
    simpa using π.vanish H hg.1 hg.2 (fun _ => 1) fun _ => rfl
theorem resolve (H : Cu → Y) {f : F} (hf : π.r f = H) (φ : F → ℂ) :
    ∑ c, π.ch c f * ∑ f' ∈ univ.filter fun f' => π.r f' = H, star (π.ch c f') * φ f' = Fintype.card C * φ f := by
  simp only [mul_sum]
  rw [sum_comm]
  have : ∀ f' ∈ univ.filter fun f' => π.r f' = H, ∑ c, π.ch c f * (star (π.ch c f') * φ f') = if f' = f then Fintype.card C * φ f' else 0 :=
    fun f' h => by
      rw [← ite_zero_mul, ← π.compl' ((mem_filter.1 h).2.trans hf.symm), sum_mul]
      exact sum_congr rfl fun c _ => by ring
  rw [sum_congr rfl this]; simp [hf]
theorem hat_mulVec (G : F → Matrix M' M ℂ) (v : Ix C cl Y M → ℂ) (x) : (π.hat G *ᵥ v) x = (Fintype.card C : ℂ)⁻¹ *
    ∑ f ∈ univ.filter fun f => π.r f = tab x.2.1, star (π.ch x.1 f) * ∑ m, G f x.2.2 m * ∑ c, π.ch c f * v (c, x.2.1, m) := by
  simp only [mulVec, dotProduct, hat, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [sum_comm]
  rw [sum_eq_single x.2.1 (fun D _ n => by simp [n.symm]) (by simp)]
  simp only [if_true, mul_sum, sum_mul]
  rw [sum_comm, sum_congr rfl fun m _ => sum_comm, sum_comm]
  exact sum_congr rfl fun f _ => sum_congr rfl fun m _ => sum_congr rfl fun c _ => by ring
theorem hat_mul (G' : F → Matrix M'' M' ℂ) (G : F → Matrix M' M ℂ) :
    π.hat (cl := cl) G' * π.hat (cl := cl) G = π.hat fun f => G' f * G f := by
  refine ext_of_mulVec_single fun y => ?_
  rw [← mulVec_mulVec]
  generalize (Pi.single y 1 : Ix C cl Y M → ℂ) = v
  funext x
  rw [hat_mulVec, hat_mulVec]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  congr 1
  simp only [hat_mulVec, mul_left_comm (π.ch _ f), ← mul_sum]
  simp only [π.resolve _ (mem_filter.1 hf).2, inv_mul_cancel_left₀ π.cardC, mul_apply, sum_mul, mul_assoc]
  rw [sum_comm]; simp only [mul_sum]
theorem hat_one : π.hat (cl := cl) (fun _ => (1 : Matrix M M ℂ)) = 1 := by
  ext ⟨c, D, m⟩ ⟨c', D', m'⟩
  simp only [hat, ← sum_mul, π.orth', one_apply, Prod.mk.injEq]
  by_cases a : c = c' <;> by_cases b : D = D' <;> by_cases d : m = m' <;> simp [a, b, d, π.cardC]
theorem hat_star (G : F → Matrix M' M ℂ) : (π.hat (cl := cl) G)ᴴ = π.hat fun f => (G f)ᴴ := by
  ext ⟨c, D, m⟩ ⟨c', D', m'⟩
  simp only [hat, conjTranspose_apply]
  by_cases b : D = D'
  · subst b
    simp only [if_true, star_mul', star_sum, star_star, star_inv₀, star_natCast]
    congr 1
    exact sum_congr rfl fun f _ => by ring
  · simp [b, Ne.symm b]
variable {G : F → Matrix M' M ℂ} {J S J' S'}
theorem hat_ne (h : π.Reads G J S J' S') {x y : _} (n : π.hat (cl := cl) G x y ≠ 0) :
    x.2.1 = y.2.1 ∧ π.Near (J y.2.2) y.1 x.1 ∧ ∃ f, G f x.2.2 y.2.2 ≠ 0 := by
  unfold hat at n
  split_ifs at n with e
  · refine ⟨e, fun g hg h0 => by_contra fun k => n ?_, by_contra fun k => n ?_⟩
    · rw [π.vanish _ h0 k (fun f => G f x.2.2 y.2.2) fun f => h.inv _ _ _ _ hg fun p _ => by simp [h0], mul_zero]
    · push Not at k; simp [k]
  · exact absurd rfl n
theorem lift {J : Finset Pt} {c c' : C} (T : Cu → Prop)
    (h : ∀ w, ¬ T w → ∀ y, ∃ p ∈ π.van J, π.r p = Pi.single w y ∧ π.ch c p = π.ch c' p) (δ : Cu → Y) (z : ∀ w, T w → δ w = 0) :
    ∃ p ∈ π.van J, π.r p = δ ∧ π.ch c p = π.ch c' p := by
  have : ∀ w, ∃ p ∈ π.van J, π.r p = Pi.single w (δ w) ∧ π.ch c p = π.ch c' p := fun w => by
    by_cases t : T w
    · exact ⟨0, zero_mem _, by simp [z w t], by simp⟩
    · exact h w t _
  choose p a b d using this
  refine ⟨∑ w, p w, sum_mem fun w _ => a w, by rw [map_sum]; simp only [b]; exact univ_sum_single δ, ?_⟩
  exact sum_induction p (fun q => π.ch c q = π.ch c' q) (fun x y a b => by simp only [AddChar.map_add_eq_mul, a, b]) (by simp)
    fun w _ => d w
theorem hat_local (h : π.Reads G J S J' S') (c' c m' m) {D D' : DB cl Y}
    (e : ∀ p ∈ π.Bp (J m) c ∪ S m, tab D p = tab D' p) :
    π.hat G (c', D, m') (c, D, m) = π.hat G (c', D', m') (c, D', m) := by
  by_cases n : π.Near (J m) c c'
  · obtain ⟨p, a, b, d⟩ := π.lift (· ∈ π.Bp (J m) c ∪ S m) (fun w hw => π.loc _ _ _ n w fun k => hw (mem_union_left _ k))
      (tab D - tab D') fun w hw => sub_eq_zero.2 (e w hw)
    simp only [hat, if_true]
    rw [show tab D = tab D' + π.r p by rw [b]; abel, π.shift]
    congr 1
    refine sum_congr rfl fun f _ => ?_
    have u := π.star_mul_self c' p
    rw [h.inv _ _ _ _ a fun q hq => by rw [b]; exact sub_eq_zero.2 (e q (mem_union_right _ hq))]
    simp only [AddChar.map_add_eq_mul, star_mul', d]
    linear_combination (star (π.ch c' f) * π.ch c f * G f m' m) * u
  · have k : ∀ D : DB cl Y, π.hat G (c', D, m') (c, D, m) = 0 := fun D => by_contra fun k => n (π.hat_ne h k).2.1
    rw [k, k]
theorem sq_sqrt : (((√(Fintype.card C))⁻¹ : ℝ) : ℂ) * ((√(Fintype.card C))⁻¹ : ℝ) = (Fintype.card C : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
theorem nn_cx {I : Type} [Fintype I] (v : I → ℂ) : (nn v : ℂ) = ∑ i, star (v i) * v i := by
  simp only [nn, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj']; push_cast; rfl
/-- Parseval on a fibre, both ways -/
theorem pars1 (H : Cu → Y) (a : C → ℂ) :
    ∑ f ∈ univ.filter fun f => π.r f = H, ‖(((√(Fintype.card C))⁻¹ : ℝ) : ℂ) * ∑ c, π.ch c f * a c‖ ^ 2 = ∑ c, ‖a c‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', ← Complex.star_def, star_mul', star_sum]
  have s := sq_sqrt (C := C)
  push_cast at s
  have r : star ((√(Fintype.card C) : ℝ) : ℂ)⁻¹ = ((√(Fintype.card C) : ℝ) : ℂ)⁻¹ := by simp
  simp only [r, mul_mul_mul_comm _ _ ((√(Fintype.card C) : ℝ) : ℂ)⁻¹, s, sum_mul_sum]
  rw [← mul_sum, sum_comm, sum_congr rfl fun c _ => sum_comm]
  have : ∀ c c', ∑ f ∈ univ.filter fun f => π.r f = H, π.ch c f * a c * (star (π.ch c' f) * star (a c')) =
      if c' = c then Fintype.card C * (a c * star (a c')) else 0 := fun c c' => by
    rw [← ite_zero_mul, ← π.orth' H, sum_mul]; exact sum_congr rfl fun f _ => by ring
  simp only [this, sum_ite_eq', mem_univ, if_true, ← mul_sum, inv_mul_cancel_left₀ π.cardC]
theorem pars2 (H : Cu → Y) (a : F → ℂ) :
    ∑ c, ‖(((√(Fintype.card C))⁻¹ : ℝ) : ℂ) * ∑ f ∈ univ.filter fun f => π.r f = H, star (π.ch c f) * a f‖ ^ 2 =
      ∑ f ∈ univ.filter fun f => π.r f = H, ‖a f‖ ^ 2 := by
  rw [← π.pars1 H]
  refine sum_congr rfl fun f hf => ?_
  simp only [mul_left_comm (π.ch _ f), ← mul_sum]
  rw [π.resolve H (mem_filter.1 hf).2, ← mul_assoc, sq_sqrt, inv_mul_cancel_left₀ π.cardC]
theorem nn_un (v : Ix C cl Y M → ℂ) : nn (π.un v) = nn v := by
  simp only [nn, Fintype.sum_prod_type]
  rw [sum_comm (s := (univ : Finset C))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm, sum_comm (s := (univ : Finset C))]
  refine sum_congr rfl fun m _ => ?_
  rw [← π.pars1 (tab D), sum_filter]
  exact sum_congr rfl fun f _ => by unfold un; split_ifs <;> simp
theorem un_dg (Q : M → F → Prop) (v : Ix C cl Y M → ℂ) :
    π.un (π.hat (dg Q) *ᵥ v) = cut (fun x => Q x.2.2 x.2.1) (π.un v) := by
  funext ⟨D, f, m⟩
  simp only [un, cut]
  by_cases h : π.r f = tab D
  · simp only [h, if_true, hat_mulVec, mul_left_comm (π.ch _ f), ← mul_sum]
    rw [π.resolve _ h, inv_mul_cancel_left₀ π.cardC, sum_eq_single m (fun m' _ n => by simp [dg, n.symm]) (by simp)]
    by_cases q : Q m f <;> simp [dg, q]
  · simp [h]
theorem hat_plain (G : F → Matrix M' M ℂ) (χ : F × M → ℂ) :
    π.hat (cl := cl) G *ᵥ π.plain χ = π.plain fun x => ∑ m, G x.1 x.2 m * χ (x.1, m) := by
  funext ⟨c, D, m'⟩
  rw [hat_mulVec]
  simp only [plain]
  split_ifs with h
  · rw [← sq_sqrt, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun f hf => ?_
    simp only [mul_left_comm (π.ch _ f), ← mul_sum, π.resolve _ (mem_filter.1 hf).2]
    rw [mul_left_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, ← mul_assoc (((√(Fintype.card C))⁻¹ : ℝ) : ℂ), sq_sqrt, inv_mul_cancel_left₀ π.cardC]
  · simp
/-- filled databases are tables -/
def fill (cl : Cu → ι) (H : Cu → Y) : DB cl Y := fun i => some (cellOf cl H i)
theorem tab_fill (H : Cu → Y) : tab (fill cl H) = H := rfl
theorem fill_tab {D : DB cl Y} (h : ∀ i, D i ≠ none) : fill cl (tab D) = D := funext fun i => by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h i)
  rw [hv]; refine congrArg some (funext fun ⟨p, e⟩ => ?_)
  subst e; simp [cellOf, tab, hv]
theorem sum_filled {β : Type} [AddCommMonoid β] (φ : DB cl Y → β) (h : ∀ D, ¬ (∀ i, D i ≠ none) → φ D = 0) :
    ∑ D, φ D = ∑ H, φ (fill cl H) := by
  rw [← sum_image (s := univ) (g := fill cl) (f := φ) fun H _ H' _ e => congrArg tab e]
  exact (sum_subset (subset_univ _) fun D _ n => h D fun k => n (mem_image.2 ⟨_, mem_univ _, fill_tab k⟩)).symm
/-- the law of the cube values and the other registers is that of the state over oracles -/
theorem plain_law (χ : F × M → ℂ) (E : (Cu → Y) → M → Prop) :
    nn (cut (fun x => E (tab x.2.1) x.2.2) (π.plain (cl := cl) χ)) = nn (cut (fun x => E (π.r x.1) x.2) χ) := by
  simp only [nn, Fintype.sum_prod_type]
  rw [sum_comm, sum_filled _ fun D n => by simp [cut, plain, n], ← sum_fiberwise univ π.r]
  refine sum_congr rfl fun H _ => ?_
  rw [sum_comm, sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun m _ => ?_
  by_cases e : E H m
  · rw [sum_congr (s₁ := univ.filter fun f => π.r f = H) (g := fun f => ‖χ (f, m)‖ ^ 2) rfl fun f hf => by
      simp [cut, (mem_filter.1 hf).2, e], ← π.pars2 H fun f => χ (f, m)]
    exact sum_congr rfl fun c _ => by
      rw [cut, if_pos (show E (tab (fill cl H)) m from e), plain, if_pos (show ∀ i, fill cl H i ≠ none from fun i => Option.some_ne_none _)]; rfl
  · rw [sum_eq_zero fun c _ => by simp [cut, tab_fill, e], sum_eq_zero fun f hf => by simp [cut, (mem_filter.1 hf).2, e]]
include π in
theorem cardF : Fintype.card F = Fintype.card C * ∏ i, Fintype.card (Val cl Y i) := by
  rw [← Fintype.card_pi, ← Fintype.card_congr (Equiv.piCongrFiberwise (f := cl) (γ₁ := fun _ => Y) fun i => Equiv.refl _), ← card_univ,
    card_eq_sum_card_fiberwise (f := π.r) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  simp [π.card_fib, mul_comm]
/-- the uniform oracle: c = c0 and every cell in uniform superposition -/
theorem plain_start (m0 : M) (x : Ix C cl Y M) :
    π.plain (fun x => if x.2 = m0 then ((√(Fintype.card F))⁻¹ : ℝ) else 0) x =
      if x.1 = π.c0 ∧ x.2.2 = m0 then ∏ i, (x.2.1 i).elim 0 fun _ => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨c, D, m⟩ := x
  simp only [plain]
  by_cases h : ∀ i, D i ≠ none
  · have o := π.orth' (tab D) π.c0 c
    simp only [π.ch0, mul_one] at o
    rw [if_pos h, sum_congr rfl (g := fun f => star (π.ch c f) * if m = m0 then (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) else 0)
      fun f _ => by congr, ← sum_mul, o, prod_congr rfl (g := fun i => (((√(Fintype.card (Val cl Y i)))⁻¹ : ℝ) : ℂ)) fun i _ => by
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h i); rw [hv]; rfl]
    by_cases a : c = π.c0 <;> by_cases b : m = m0 <;> simp only [a, b, if_true, if_false, and_true, and_false, and_self] <;> try simp
    rw [π.cardF (cl := cl), Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_prod, Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _]
    have s := sq_sqrt (C := C)
    push_cast at s ⊢
    rw [mul_inv, mul_left_comm, ← mul_assoc (_⁻¹) (_⁻¹), s, mul_inv_cancel_left₀ π.cardC]
    simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (by rw [hi]; rfl), ite_self]
theorem weighted (N1 N2 : AddSubgroup F) (le : N1 ≤ N2) (E W : F → Prop) (ε : ℝ) (hE : ∀ f (n : N2), E (f + n) ↔ E f)
    (hW : ∀ f (n : N1), W (f + n) ↔ W f) (den : ∀ f, LowDegreeOracle.P (fun n : N2 => W (f + n)) ≤ ε) (Λ : Finset C) (χ : C → AddChar F ℂ)
    (hΛ : ∀ φ ∈ Λ, ∀ φ' ∈ Λ, (∀ n : N1, χ φ n = χ φ' n) → ∀ n : N2, χ φ n = χ φ' n) (c : C → ℂ) :
    ∑ f, (if E f ∧ W f then 1 else 0) * ‖∑ φ ∈ Λ, c φ * χ φ f‖ ^ 2 ≤ ε * ∑ f, (if E f then 1 else 0) * ‖∑ φ ∈ Λ, c φ * χ φ f‖ ^ 2 := by
  let κ : C → N1 → ℂ := fun φ n => χ φ n
  let p : (N1 → ℂ) → F → ℂ := fun k f => ∑ φ ∈ Λ.filter (fun φ => κ φ = k), c φ * χ φ f
  have e : ∀ f, ∑ φ ∈ Λ, c φ * χ φ f = ∑ k ∈ Λ.image κ, p k f := fun f =>
    (sum_fiberwise_of_maps_to (fun φ h => mem_image_of_mem κ h) _).symm
  have py := fun w => LowDegreeOracle.BadLabelWeight.pyth N1 (Λ.image κ) id p w
    (fun k hk n => by obtain ⟨φ, _, rfl⟩ := mem_image.1 hk; exact (χ φ).norm_apply _) (fun _ _ _ _ h => h)
    (fun k _ f n => by
      simp only [p, mul_sum]
      refine sum_congr rfl fun φ h => ?_
      rw [AddChar.map_add_eq_mul, ← (mem_filter.1 h).2]; simp only [κ, id]; ring)
  simp only [e]
  rw [py _ fun f n => by simp only [hW, hE f ⟨n, le n.2⟩], py _ fun f n => by simp only [hE f ⟨n, le n.2⟩], mul_sum]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨φ0, h0, rfl⟩ := mem_image.1 hk
  have inv : ∀ f (n : N2), ‖p (κ φ0) (f + n)‖ = ‖p (κ φ0) f‖ := fun f n => by
    have : p (κ φ0) (f + n) = χ φ0 n * p (κ φ0) f := by
      simp only [p, mul_sum]
      refine sum_congr rfl fun φ h => ?_
      rw [AddChar.map_add_eq_mul, hΛ φ (mem_filter.1 h).1 φ0 h0 (congrFun (mem_filter.1 h).2) n]; ring
    rw [this, norm_mul, (χ φ0).norm_apply, one_mul]
  have pos : (0:ℝ) < Fintype.card N2 := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ pos
  calc _ = ∑ n : N2, ∑ f, (if E f ∧ W (f + n) then 1 else 0) * ‖p (κ φ0) f‖ ^ 2 := by
        rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
        refine sum_congr rfl fun n _ => ?_
        rw [← Equiv.sum_comp (Equiv.addRight (n : F))]; simp only [Equiv.coe_addRight, inv, hE]
    _ ≤ _ := by
        rw [sum_comm, mul_sum, mul_sum]
        refine sum_le_sum fun f _ => ?_
        have := den f
        rw [LowDegreeOracle.P_eq_sum, div_le_iff₀ pos] at this
        by_cases k : E f
        · simp only [k, true_and, if_true, one_mul]
          rw [← sum_mul, ← mul_assoc, mul_comm _ ε]
          exact mul_le_mul_of_nonneg_right (by convert this) (by positivity)
        · simp [k]
theorem sum_update (φ : DB cl Y → ℝ) (ξ : ι) :
    ∑ D, ∑ o, φ (Function.update D ξ o) = Fintype.card (Option (Val cl Y ξ)) * ∑ D, φ D := by
  let e : DB cl Y × Option (Val cl Y ξ) ≃ DB cl Y × Option (Val cl Y ξ) :=
    Function.Involutive.toPerm (fun x => (Function.update x.1 ξ x.2, x.1 ξ)) fun x => by simp
  rw [← Fintype.sum_prod_type' (f := fun D o => φ (Function.update D ξ o)), ← Equiv.sum_comp e, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_congr rfl (g := fun _ => φ D) fun o _ => by simp [e, Function.Involutive.toPerm], sum_const, card_univ, nsmul_eq_mul]
theorem tab_update (D : DB cl Y) (ξ : ι) (a : Val cl Y ξ) (H : Cu → Y) :
    H = tab (Function.update D ξ (some a)) ↔ (∀ p, cl p ≠ ξ → H p = tab D p) ∧ cellOf cl H ξ = a := by
  have k1 : ∀ p, cl p ≠ ξ → tab (Function.update D ξ (some a)) p = tab D p := fun p h => by simp [tab, Function.update_of_ne h]
  have k2 : ∀ p (h : cl p = ξ), tab (Function.update D ξ (some a)) p = a ⟨p, h⟩ := fun p h => by subst h; simp [tab]
  constructor
  · rintro rfl
    exact ⟨k1, funext fun p => k2 _ p.2⟩
  · rintro ⟨h, rfl⟩
    funext p
    by_cases c : cl p = ξ
    · rw [k2 p c]; rfl
    · rw [k1 p c, h p c]
/-- Lemma 12(iv), on all states: ξ is untied and in uniform superposition -/
theorem fresh (ξ : ι) (J : Finset Pt) (Bad : F → Val cl Y ξ → Prop) {ε : ℝ}
    (inv : ∀ f g v, g ∈ π.van J → Bad f v → Bad (f + g) v) (far : ∀ f v, Bad f v → ∀ p, cl p = ξ → p ∉ π.R' J)
    (den : ∀ f, LowDegreeOracle.P (Bad f) ≤ ε) (v : Ix C cl Y M → ℂ)
    (untied : ∀ x, v x ≠ 0 → x.2.1 ξ ≠ none ∧ ∀ p ∈ π.B x.1, cl p ≠ ξ)
    (flat : ∀ c D m a b, v (c, Function.update D ξ (some a), m) = v (c, Function.update D ξ (some b), m)) :
    nn (π.hat (dg fun _ f => Bad f (cellOf cl (π.r f) ξ)) *ᵥ v) ≤ ε * nn v := by
  have ε0 : 0 ≤ ε := (LowDegreeOracle.P_nonneg _).trans (den 0)
  rw [← π.nn_un, un_dg, ← π.nn_un v]
  by_cases ex : ∃ f a, Bad f a
  swap
  · push Not at ex
    simp only [nn, cut, ex, if_false, norm_zero]
    simpa using mul_nonneg ε0 (sum_nonneg fun _ _ => by positivity)
  obtain ⟨f0, a0, b0⟩ := ex
  have fr := far f0 a0 b0
  have inv' : ∀ f g a, g ∈ π.van J → (Bad (f + g) a ↔ Bad f a) := fun f g a hg =>
    ⟨fun b => by simpa using inv _ (-g) a (neg_mem hg) b, inv f g a hg⟩
  let N1 : AddSubgroup F := π.van J ⊓ π.r.ker
  let N2 : AddSubgroup F := π.van J ⊓
    { carrier := {g | ∀ p, cl p ≠ ξ → π.r g p = 0}
      zero_mem' := by simp
      add_mem' := fun a b p h => by simp [a p h, b p h]
      neg_mem' := fun a p h => by simp [a p h] }
  have lf : ∀ c c', π.Near J c c' → (∀ p ∈ π.B c, cl p ≠ ξ) → (∀ p ∈ π.B c', cl p ≠ ξ) → ∀ δ : Cu → Y, (∀ w, cl w ≠ ξ → δ w = 0) →
      ∃ p ∈ π.van J, π.r p = δ ∧ π.ch c p = π.ch c' p := fun c c' n u u' =>
    π.lift (cl · ≠ ξ) fun w hw => have e := not_not.1 hw
      π.far J c c' n w (fr w e) (fun k => u w k e) fun k => u' w k e
  simp only [nn, Fintype.sum_prod_type]
  have pos : (0:ℝ) < Fintype.card (Option (Val cl Y ξ)) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ pos
  rw [mul_left_comm, ← sum_update, ← sum_update, mul_sum]
  refine sum_le_sum fun D _ => ?_
  have z : ∀ f m, π.un v (Function.update D ξ none, f, m) = 0 := fun f m => by
    have : ∀ c, v (c, Function.update D ξ none, m) = 0 := fun c => by_contra fun n => (untied _ n).1 (by simp)
    simp [un, this]
  simp only [Fintype.sum_option, cut, z, ite_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_add]
  rw [sum_comm, sum_congr rfl fun f _ => sum_comm, sum_comm, sum_comm (s := (univ : Finset (Val cl Y ξ))),
    sum_congr rfl fun f (_ : f ∈ (univ : Finset F)) => sum_comm (s := (univ : Finset (Val cl Y ξ))), sum_comm (s := (univ : Finset F)), mul_sum]
  refine sum_le_sum fun m _ => ?_
  let Λ := univ.filter fun c => ∀ p ∈ π.B c, cl p ≠ ξ
  let co : C → ℂ := fun c => (((√(Fintype.card C))⁻¹ : ℝ) : ℂ) * v (c, Function.update D ξ (some a0), m)
  let E : F → Prop := fun f => ∀ p, cl p ≠ ξ → π.r f p = tab D p
  have u : ∀ f a, π.un v (Function.update D ξ (some a), f, m) =
      if E f ∧ cellOf cl (π.r f) ξ = a then ∑ c ∈ Λ, co c * π.ch c f else 0 := fun f a => by
    simp only [un, tab_update]
    refine if_congr Iff.rfl ?_ rfl
    rw [mul_sum, ← sum_subset (subset_univ Λ) fun c _ n => by
      have : v (c, Function.update D ξ (some a), m) = 0 := by_contra fun k => n (mem_filter.2 ⟨mem_univ _, (untied _ k).2⟩)
      simp [this]]
    exact sum_congr rfl fun c _ => by rw [flat c D m a a0]; ring
  have w := weighted N1 N2 (inf_le_inf_left _ fun g hg p _ => by simp [AddMonoidHom.mem_ker.1 hg]) E
    (fun f => Bad f (cellOf cl (π.r f) ξ)) ε
    (fun f n => forall₂_congr fun p h => by rw [map_add, Pi.add_apply, n.2.2 p h, add_zero])
    (fun f n => by simp only [map_add, AddMonoidHom.mem_ker.1 n.2.2, add_zero, inv' f n _ n.2.1])
    (fun f => by
      let ρ : F →+ Val cl Y ξ := AddMonoidHom.mk' (fun f => cellOf cl (π.r f) ξ) fun a b => by rw [map_add]; rfl
      refine le_trans (le_of_eq ?_) ((LowDegreeOracle.BadLabelWeight.coset_uniform N2 ρ (fun y => ?_) (Bad f) f).trans_le (den f))
      · exact congrArg _ (funext fun n => propext (inv' f n _ n.2.1))
      · obtain ⟨p, a, b, -⟩ := lf π.c0 π.c0 (fun _ _ _ => rfl) (by simp [π.B0]) (by simp [π.B0])
          (fun w => if h : cl w = ξ then y ⟨w, h⟩ else 0) fun w h => dif_neg h
        exact ⟨p, ⟨a, fun w h => by rw [b]; exact dif_neg h⟩, funext fun w => by
          show π.r p w.1 = _
          rw [b]; exact dif_pos w.2⟩)
    Λ π.ch (fun c hc c' hc' k n => by
      have nr : π.Near J c c' := fun g a b => k ⟨g, a, b⟩
      obtain ⟨p, a, b, d⟩ := lf c c' nr (mem_filter.1 hc).2 (mem_filter.1 hc').2 (π.r n) n.2.2
      have := nr (n - p) (sub_mem n.2.1 a) (by rw [map_sub, b, sub_self])
      rw [show (n : F) = (n - p) + p by abel, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, this, d]) co
  refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_)) (w.trans (le_of_eq (congrArg _ (sum_congr rfl fun f _ => ?_))))
  · simp only [u]
    rw [sum_eq_single (cellOf cl (π.r f) ξ) (fun a _ n => by simp [n.symm]) (by simp)]
    by_cases a : E f <;> by_cases b : Bad f (cellOf cl (π.r f) ξ) <;> simp [a, b]
  · simp only [u]
    rw [sum_eq_single (cellOf cl (π.r f) ξ) (fun a _ n => by simp [n.symm]) (by simp)]
    by_cases a : E f <;> simp [a]
end QueryPcd.Pic
