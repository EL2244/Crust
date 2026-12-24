import LowerBounds.Bytes.Leak.Statement
/-! # Three uses of Gibbs' inequality -/
noncomputable section
namespace LowerBounds.Bytes.Leak
open Finsupp hiding mul_sum sum_mul sum_comm sum_ite_eq' sum_congr sum_sub sum_add
open Finset Classical Real
variable {G U α β γ : Type}

/-- The mean of `f`. -/
def ev (f : G → ℝ) : (G →₀ ℝ) →ₗ[ℝ] ℝ := linearCombination ℝ f
theorem ev_eq (f : G → ℝ) (p : G →₀ ℝ) : ev f p = ∑ x ∈ p.support, p x * f x := rfl
theorem ev_both (f : G → ℝ) (g : α → β → G) (p : α →₀ ℝ) (q : β →₀ ℝ) :
    ev f (both g p q) = ∑ x ∈ p.support, ∑ y ∈ q.support, p x * q y * f (g x y) := by
  simp only [both, Finsupp.sum, map_sum, ev, linearCombination_single, smul_eq_mul]
theorem ev_point (p : G →₀ ℝ) (w : G) : ev (fun x => if x = w then 1 else 0) p = p w := by
  rw [ev_eq]; simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']; split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm
theorem ext_ev {p q : G →₀ ℝ} (h : ∀ f, ev f p = ev f q) : p = q :=
  Finsupp.ext fun w => by rw [← ev_point, h, ev_point]
theorem both_apply (g : α → β → G) (p : α →₀ ℝ) (q : β →₀ ℝ) (w : G) :
    both g p q w = ∑ x ∈ p.support, ∑ y ∈ q.support, if g x y = w then p x * q y else 0 := by
  rw [← ev_point, ev_both]; simp
theorem entropy_eq (p : G →₀ ℝ) : entropy p = ev (fun x => -log (p x)) p :=
  (sum_congr rfl fun x _ => by simp only [negMulLog]; ring).trans (ev_eq _ _).symm
theorem IsDist.total {p : G →₀ ℝ} (h : IsDist p) : ∑ x ∈ p.support, p x = 1 := h.2
theorem IsDist.pos {p : G →₀ ℝ} (h : IsDist p) {x} (hx : x ∈ p.support) : 0 < p x :=
  (h.1 x).lt_of_ne' (mem_support_iff.1 hx)
theorem IsDist.sum_le {p : G →₀ ℝ} (h : IsDist p) (S : Finset G) : ∑ x ∈ S, p x ≤ 1 := by
  rw [← h.total, ← sum_filter_ne_zero]
  exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_support_iff.2 (mem_filter.1 hx).2) fun x _ _ => h.1 x
theorem IsDist.both {p : α →₀ ℝ} {q : β →₀ ℝ} (hp : IsDist p) (hq : IsDist q) (g : α → β → G) : IsDist (both g p q) :=
  ⟨fun w => by
    rw [both_apply]; exact sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs; exacts [mul_nonneg (hp.1 x) (hq.1 y), le_rfl], by
    have := ev_both (fun _ => 1) g p q
    simp only [ev_eq, mul_one, ← mul_sum, hq.total, hp.total] at this
    exact this⟩
theorem both_pos {p : α →₀ ℝ} {q : β →₀ ℝ} (hp : IsDist p) (hq : IsDist q) (g : α → β → G) {x y} (hx : x ∈ p.support)
    (hy : y ∈ q.support) : 0 < both g p q (g x y) := by
  have nn : ∀ x y w, 0 ≤ if g x y = w then p x * q y else 0 := fun x y w => by
    split_ifs; exacts [mul_nonneg (hp.1 x) (hq.1 y), le_rfl]
  rw [both_apply]
  refine sum_pos' (fun x _ => sum_nonneg fun y _ => nn ..) ⟨x, hx, sum_pos' (fun y _ => nn ..) ⟨y, hy, ?_⟩⟩
  rw [if_pos rfl]; exact mul_pos (hp.pos hx) (hq.pos hy)

theorem sum_le_of_injOn {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β) (he : Set.InjOn e s)
    (ht : ∀ x ∈ s, e x ∈ t) (h : ∀ x ∈ s, f x ≤ g (e x)) (hg : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y :=
  (sum_le_sum h).trans ((sum_image he).ge.trans (sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 ht)
    fun y hy _ => hg y hy))

theorem gibbs (T : Finset α) (w R : α → ℝ) (hw : ∀ x ∈ T, 0 ≤ w x) (h1 : ∑ x ∈ T, w x = 1) (hR : ∀ x ∈ T, 0 < R x)
    (h : ∑ x ∈ T, w x * R x ≤ 1) : ∑ x ∈ T, w x * log (R x) ≤ 0 := by
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hR x hx)) (hw x hx)).trans ?_
  simp only [mul_sub, mul_one, sum_sub_distrib, h1]; linarith

theorem entropy_le_log {p : G →₀ ℝ} (hp : IsDist p) {Ω : ℕ} (h : #p.support ≤ Ω) : entropy p ≤ log Ω := by
  have ne : p.support.Nonempty := nonempty_of_sum_ne_zero (hp.total ▸ one_ne_zero)
  have Ω0 : (0 : ℝ) < Ω := by exact_mod_cast ne.card_pos.trans_le h
  have := gibbs p.support p (fun x => (p x * Ω)⁻¹) (fun x _ => hp.1 x) hp.total
    (fun x hx => inv_pos.2 (mul_pos (hp.pos hx) Ω0)) (by
      rw [sum_congr rfl fun x hx => show p x * (p x * Ω)⁻¹ = (Ω : ℝ)⁻¹ by field_simp [(hp.pos hx).ne'], sum_const,
        nsmul_eq_mul, ← div_eq_mul_inv, div_le_one Ω0]
      exact_mod_cast h)
  rw [sum_congr rfl fun x hx => show p x * log (p x * Ω)⁻¹ = p x * -log (p x) - p x * log Ω by
    rw [log_inv, log_mul (hp.pos hx).ne' Ω0.ne']; ring, sum_sub_distrib, ← sum_mul, hp.total] at this
  rw [entropy_eq, ev_eq]; linarith

variable [AddCommGroup G] [AddCommGroup U]
/-- The distribution of a sum of two independent draws. -/
abbrev conv (p q : G →₀ ℝ) : G →₀ ℝ := both (· + ·) p q
theorem conv_comm (p q : G →₀ ℝ) : conv p q = conv q p := ext_ev fun f => by
  rw [ev_both, ev_both, sum_comm]; simp only [add_comm, mul_comm]
theorem ev_conv3 (f : G → ℝ) (a b c : G →₀ ℝ) : ev f (conv a (conv b c)) =
    ∑ x ∈ a.support, ∑ y ∈ b.support, ∑ z ∈ c.support, a x * b y * c z * f (x + y + z) := by
  rw [ev_both]
  refine sum_congr rfl fun x _ => ?_
  have := ev_both (fun w => f (x + w)) (· + ·) b c
  simp only [ev_eq] at this
  simp only [mul_assoc, ← mul_sum, this, add_assoc]
theorem conv_assoc (a b c : G →₀ ℝ) : conv (conv a b) c = conv a (conv b c) := ext_ev fun f => by
  rw [conv_comm, ev_conv3, ev_conv3, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [add_rotate]; ring
theorem conv_apply (a q : G →₀ ℝ) (w : G) : conv a q w = ∑ x ∈ a.support, a x * q (w - x) := by
  rw [both_apply]
  refine sum_congr rfl fun x _ => ?_
  simp only [← eq_sub_iff_add_eq', sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]

/-- Adding an independent draw does not lower the entropy. -/
theorem entropy_le_conv {a b : G →₀ ℝ} (ha : IsDist a) (hb : IsDist b) : entropy a ≤ entropy (conv a b) := by
  have := gibbs (a.support ×ˢ b.support) (fun x => a x.1 * b x.2) (fun x => conv a b (x.1 + x.2) / a x.1)
    (fun x _ => mul_nonneg (ha.1 _) (hb.1 _)) (by simp only [sum_product, ← mul_sum, hb.total, mul_one, ha.total])
    (fun x hx => div_pos (both_pos ha hb _ (mem_product.1 hx).1 (mem_product.1 hx).2) (ha.pos (mem_product.1 hx).1)) (by
      rw [sum_product_right, ← hb.total]
      refine sum_le_sum fun y _ => ?_
      rw [sum_congr rfl fun x hx => show a x * b y * (conv a b (x + y) / a x) = b y * conv a b (x + y) by
        field_simp [(ha.pos hx).ne'], ← mul_sum, ← sum_image (g := (· + y)) (f := conv a b) fun _ _ _ _ => add_right_cancel]
      exact mul_le_of_le_one_right (hb.1 y) ((ha.both hb _).sum_le _))
  rw [sum_product, sum_congr rfl fun x hx => sum_congr rfl fun y hy => show a x * b y * log (conv a b (x + y) / a x) =
    a x * -log (a x) * b y - a x * b y * -log (conv a b (x + y)) by
      rw [log_div (both_pos ha hb (· + ·) hx hy).ne' (ha.pos hx).ne']; ring] at this
  simp only [sum_sub_distrib, ← mul_sum, hb.total, mul_one] at this
  rw [entropy_eq, entropy_eq, ev_both, ev_eq]; linarith

/-- A draw adds less entropy to a sum than to a part of it. -/
theorem submodular {a b c : G →₀ ℝ} (ha : IsDist a) (hb : IsDist b) (hc : IsDist c) :
    entropy (conv a (conv b c)) + entropy b ≤ entropy (conv a b) + entropy (conv b c) := by
  have habc := ha.both (hb.both hc (· + ·)) (· + ·)
  have pos : ∀ x ∈ a.support, ∀ y ∈ b.support, ∀ z ∈ c.support, 0 < conv a (conv b c) (x + y + z) := fun x hx y hy z hz => by
    rw [add_assoc]; exact both_pos ha (hb.both hc _) (· + ·) hx (mem_support_iff.2 (both_pos hb hc (· + ·) hy hz).ne')
  have := gibbs (a.support ×ˢ b.support ×ˢ c.support) (fun x => a x.1 * b x.2.1 * c x.2.2)
    (fun x => conv a b (x.1 + x.2.1) * conv b c (x.2.1 + x.2.2) / (conv a (conv b c) (x.1 + x.2.1 + x.2.2) * b x.2.1))
    (fun x _ => mul_nonneg (mul_nonneg (ha.1 _) (hb.1 _)) (hc.1 _))
    (by simp only [sum_product, ← mul_sum, hc.total, mul_one, hb.total, ha.total])
    (fun x hx => by
      obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by simpa only [mem_product] using hx
      exact div_pos (mul_pos (both_pos ha hb _ h1 h2) (both_pos hb hc _ h2 h3)) (mul_pos (pos _ h1 _ h2 _ h3) (hb.pos h2)))
    (by
      let F : G × G × G → ℝ := fun t =>
        a t.2.1 * conv b c (t.1 - t.2.1) * (c t.2.2 * conv a b (t.1 - t.2.2)) / conv a (conv b c) t.1
      refine (sum_le_of_injOn (t := (conv a (conv b c)).support ×ˢ a.support ×ˢ c.support) (g := F)
        (fun x => (x.1 + x.2.1 + x.2.2, x.1, x.2.2)) ?_ ?_ ?_ ?_).trans (le_of_eq ?_)
      · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - e
        simp only [Prod.mk.injEq] at e ⊢
        obtain ⟨e, rfl, rfl⟩ := e
        exact ⟨rfl, add_left_cancel (add_right_cancel e), rfl⟩
      · intro x hx
        obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by simpa only [mem_product] using hx
        simp only [mem_product]
        exact ⟨mem_support_iff.2 (pos _ h1 _ h2 _ h3).ne', h1, h3⟩
      · intro x hx
        obtain ⟨h1, h2, h3⟩ : _ ∧ _ ∧ _ := by simpa only [mem_product] using hx
        simp only [F, add_sub_cancel_right, add_assoc, add_sub_cancel_left]
        have := (hb.pos h2).ne'
        have := (pos _ h1 _ h2 _ h3).ne'
        rw [add_assoc] at this
        rw [← add_assoc, add_sub_cancel_right, add_assoc]
        exact le_of_eq (by field_simp)
      · exact fun t _ => div_nonneg (mul_nonneg (mul_nonneg (ha.1 _) ((hb.both hc _).1 _))
          (mul_nonneg (hc.1 _) ((ha.both hb _).1 _))) (habc.1 _)
      · rw [sum_product, ← habc.total]
        refine sum_congr rfl fun w hw => ?_
        simp only [sum_product, F, ← sum_div, ← mul_sum, ← sum_mul, ← conv_apply]
        rw [conv_comm c, conv_assoc]
        field_simp [(habc.pos hw).ne'])
  simp only [sum_product] at this
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => show a x * b y * c z *
    log (conv a b (x + y) * conv b c (y + z) / (conv a (conv b c) (x + y + z) * b y)) =
      a x * b y * c z * -log (conv a (conv b c) (x + y + z)) + a x * (b y * -log (b y) * c z) -
        a x * b y * -log (conv a b (x + y)) * c z - a x * (b y * c z * -log (conv b c (y + z))) by
    rw [log_div (mul_pos (both_pos ha hb (· + ·) hx hy) (both_pos hb hc (· + ·) hy hz)).ne'
      (mul_pos (pos x hx y hy z hz) (hb.pos hy)).ne', log_mul (both_pos ha hb (· + ·) hx hy).ne'
      (both_pos hb hc (· + ·) hy hz).ne', log_mul (pos x hx y hy z hz).ne' (hb.pos hy).ne']; ring] at this
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hc.total, ha.total, mul_one, one_mul] at this
  rw [entropy_eq, entropy_eq b, entropy_eq (conv a b), entropy_eq (conv b c), ev_conv3, ev_eq, ev_both, ev_both]
  linarith

theorem isDist_sumOf {l : List (G →₀ ℝ)} (h : ∀ p ∈ l, IsDist p) : IsDist (sumOf l) := by
  induction l with
  | nil => exact ⟨fun x => by rw [sumOf, single_apply]; split_ifs <;> norm_num, sum_single_index rfl⟩
  | cons p l ih => exact (h p List.mem_cons_self).both (ih fun q hq => h q (List.mem_cons_of_mem _ hq)) _

theorem conv_one (p : G →₀ ℝ) : conv p (single 0 1) = p := ext_ev fun f => by
  rw [ev_both, ev_eq, support_single_ne_zero _ one_ne_zero]; simp

theorem chain {μ : G →₀ ℝ} (hμ : IsDist μ) {a : G →₀ ℝ} (ha : IsDist a) {l : List (G →₀ ℝ)} (h : ∀ p ∈ l, IsDist p) :
    entropy (conv (conv a (sumOf l)) μ) ≤ entropy (conv a μ) + (l.map fun p => entropy (conv μ p) - entropy μ).sum := by
  induction l with
  | nil => rw [sumOf, conv_one]; simp
  | cons p l ih =>
    have hl : ∀ q ∈ l, IsDist q := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := submodular (ha.both (isDist_sumOf hl) (· + ·)) hμ (h p List.mem_cons_self)
    have e : conv (conv a (sumOf (p :: l))) μ = conv (conv a (sumOf l)) (conv μ p) := by
      rw [show sumOf (p :: l) = conv p (sumOf l) from rfl, conv_comm p, ← conv_assoc, conv_assoc _ p, conv_comm p]
    have := ih hl
    rw [e, List.map_cons, List.sum_cons]; linarith

theorem ev_map (f : G → ℝ) (c : α → G) (χ : α →₀ ℝ) : ev f (χ.mapDomain c) = ∑ u ∈ χ.support, χ u * f (c u) := by
  rw [ev, linearCombination_mapDomain]; rfl
theorem IsDist.map {χ : α →₀ ℝ} (h : IsDist χ) (c : α → G) : IsDist (χ.mapDomain c) :=
  ⟨fun w => by
    rw [← ev_point, ev_map]; exact sum_nonneg fun u _ => mul_nonneg (h.1 u) (by split_ifs <;> norm_num), by
    have := ev_map (fun _ => 1) c χ
    simp only [ev_eq, mul_one, h.total] at this; exact this⟩
theorem response_eq (c : U →+ G) (χ : U →₀ ℝ) (μ : G →₀ ℝ) : response c χ μ = conv μ (χ.mapDomain c) := ext_ev fun f => by
  rw [response, ev_both, ev_both, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have := ev_map (fun w => f (y + w)) c χ
  rw [ev_eq] at this
  simp only [mul_assoc, ← mul_sum, this, mul_left_comm (χ _)]

theorem leak_eq (c : U →+ G) {χ : U →₀ ℝ} {μ : G →₀ ℝ} (hχ : IsDist χ) (hμ : IsDist μ) :
    leak c χ μ = entropy (conv μ (χ.mapDomain c)) - entropy μ := by
  have joint : ∀ u ∈ χ.support, ∀ y ∈ μ.support, both (fun u y => (u, y + c u)) χ μ (u, y + c u) = χ u * μ y :=
    fun u hu y hy => by
      rw [both_apply, sum_eq_single_of_mem u hu, sum_eq_single_of_mem y hy, if_pos rfl]
      · exact fun y' _ h => if_neg fun e => h (add_right_cancel (Prod.mk.inj e).2)
      · exact fun u' _ h => sum_eq_zero fun _ _ => if_neg fun e => h (Prod.mk.inj e).1
  have : entropy (both (fun u y => (u, y + c u)) χ μ) = entropy χ + entropy μ := by
    rw [entropy_eq, ev_both, sum_congr rfl fun u hu => sum_congr rfl fun y hy => show χ u * μ y *
      -log (both (fun u y => (u, y + c u)) χ μ (u, y + c u)) = χ u * -log (χ u) * μ y + χ u * (μ y * -log (μ y)) by
        rw [joint u hu y hy, log_mul (hχ.pos hu).ne' (hμ.pos hy).ne']; ring]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hμ.total, hχ.total, mul_one, one_mul, entropy_eq, ev_eq]
  rw [leak, this, response_eq]; ring

theorem fresh_core (c₀ : U →+ G) (l : List (U →+ G)) {χ : U →₀ ℝ} {μ : G →₀ ℝ} (hχ : IsDist χ) (hμ : IsDist μ) :
    entropy (sumOf ((c₀ :: l).map fun c : U →+ G => χ.mapDomain c)) - entropy (response c₀ χ μ) ≤
      (l.map fun c => leak c χ μ).sum := by
  have hl : ∀ p ∈ l.map fun c : U →+ G => χ.mapDomain c, IsDist p := fun p hp => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp; exact hχ.map _
  have h1 := chain hμ (hχ.map c₀) hl
  have h2 := entropy_le_conv ((hχ.map c₀).both (isDist_sumOf hl) (· + ·)) hμ
  rw [List.map_map] at h1
  simp only [leak_eq _ hχ hμ]
  rw [response_eq, conv_comm μ, List.map_cons, show ∀ p l, sumOf (G := G) (p :: l) = conv p (sumOf l) from fun _ _ => rfl]
  exact sub_le_iff_le_add'.2 (h2.trans h1)

theorem freshChallenges : FreshChallenges := fun G U _ _ c₀ l χ μ Ω hχ hμ h =>
  (sub_le_sub_left (entropy_le_log (hχ.both hμ _) h) _).trans (fresh_core c₀ l hχ hμ)

theorem sumOf_map (c : U →+ G) (l : List (U →₀ ℝ)) : sumOf (l.map fun p => p.mapDomain c) = (sumOf l).mapDomain c := by
  induction l with
  | nil => simp [sumOf]
  | cons p l ih =>
    refine ext_ev fun f => ?_
    have a := ev_both (fun u => f (c u)) (· + ·) p (sumOf l)
    have b := ev_map (fun x => ∑ y ∈ ((sumOf l).mapDomain c).support, (sumOf l).mapDomain c y * f (x + y)) c p
    rw [List.map_cons, sumOf, ih, ev_both, ev_map, sumOf, ← ev_eq, a]
    simp only [ev_eq, mul_sum, ← mul_assoc] at b
    rw [b]
    refine sum_congr rfl fun u _ => ?_
    have := ev_map (fun y => f (c u + y)) c (sumOf l)
    rw [ev_eq] at this
    simp only [mul_assoc, ← mul_sum, this, map_add]

theorem responseEntropy : ResponseEntropy := fun G U _ _ c χ μ ν hc hχ hμ => by
  have := fresh_core c (List.replicate ν c) hχ hμ
  rw [← List.replicate_succ, List.map_replicate, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
    ← List.map_replicate (f := fun p : U →₀ ℝ => p.mapDomain c), sumOf_map, entropy,
    sum_mapDomain_index_inj hc] at this
  exact this

theorem oneChallenge : OneChallenge := fun G U _ _ c χ μ Ω ν hc hχ hμ h =>
  (sub_le_sub_left (entropy_le_log (hχ.both hμ _) h) _).trans (responseEntropy G U c χ μ ν hc hχ hμ)

end LowerBounds.Bytes.Leak
