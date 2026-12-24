import Mathlib
/-! Names cost bits (Theorem 2), the divergence step of Theorem 4, and depth under overlap (Theorem 9). -/
set_option linter.deprecated false
namespace Hits
open Finset Real Classical

/-- In nats: E sum_t H_t log(1/p_t) <= log|strings| + m log 2, for ANY choice bs of the real string. -/
theorem hits {Ω β ι : Type} [Fintype Ω] [Fintype β] [Fintype ι] (μ : Ω → ℝ) (μ0 : ∀ w, 0 ≤ μ w)
    (μ1 : ∑ w, μ w = 1) (hit : β → ι → Ω → Prop) (p : ι → ℝ) (p0 : ∀ t, 0 < p t) (p1 : ∀ t, p t ≤ 1)
    (J : ∀ b (S : Finset ι), ∑ w, (if ∀ t ∈ S, hit b t w then μ w else 0) ≤ ∏ t ∈ S, p t) (bs : Ω → β) :
    ∑ w, μ w * ∑ t, (if hit (bs w) t w then log (p t)⁻¹ else 0)
      ≤ log (Fintype.card β) + Fintype.card ι * log 2 := by
  set X : β → Ω → ℝ := fun b w => ∏ t, (1 + if hit b t w then (p t)⁻¹ - 1 else 0) with hX
  have q0 : ∀ t, 0 ≤ (p t)⁻¹ - 1 := fun t => sub_nonneg.2 (one_le_inv_iff₀.2 ⟨p0 t, p1 t⟩)
  have f0 : ∀ b w t, 0 < (1 + if hit b t w then (p t)⁻¹ - 1 else 0) := fun b w t => by
    have := q0 t; split_ifs <;> linarith
  have X0 : ∀ b w, 0 < X b w := fun b w => prod_pos (fun t _ => f0 b w t)
  have EX : ∀ b, ∑ w, μ w * X b w ≤ 2 ^ Fintype.card ι := by
    intro b
    calc _ = ∑ S ∈ (univ : Finset ι).powerset, (∏ t ∈ S, ((p t)⁻¹ - 1)) *
            ∑ w, (if ∀ t ∈ S, hit b t w then μ w else 0) := by
          simp only [hX, prod_one_add, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl (fun S _ => sum_congr rfl (fun w _ => ?_))
          rw [prod_ite_zero]; split_ifs <;> ring
      _ ≤ ∑ S ∈ (univ : Finset ι).powerset, (1:ℝ) := by
          refine sum_le_sum (fun S _ => ?_)
          refine (mul_le_mul_of_nonneg_left (J b S) (prod_nonneg (fun t _ => q0 t))).trans ?_
          rw [← prod_mul_distrib]
          refine prod_le_one₀ (fun t _ => mul_nonneg (q0 t) (p0 t).le) (fun t _ => ?_)
          rw [sub_mul, inv_mul_cancel₀ (p0 t).ne']; linarith [p0 t]
      _ = _ := by simp
  have hne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h; simp at μ1
  have : Nonempty β := hne.map bs
  have cβ : (0:ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  set c : ℝ := Fintype.card β * 2 ^ Fintype.card ι with hc
  have c0 : 0 < c := by positivity
  have E2 : ∑ w, μ w * X (bs w) w ≤ c := by
    calc _ ≤ ∑ w, ∑ b, μ w * X b w := sum_le_sum (fun w _ =>
          single_le_sum (f := fun b => μ w * X b w) (fun b _ => mul_nonneg (μ0 w) (X0 b w).le) (mem_univ _))
      _ ≤ ∑ _b : β, (2:ℝ) ^ Fintype.card ι := by rw [sum_comm]; exact sum_le_sum (fun b _ => EX b)
      _ = c := by simp [hc]
  have lc : log c = log (Fintype.card β) + Fintype.card ι * log 2 := by
    rw [hc, log_mul cβ.ne' (by positivity), log_pow]
  rw [← lc]
  calc _ ≤ ∑ w, (μ w * X (bs w) w / c + μ w * (log c - 1)) := by
        refine sum_le_sum (fun w _ => ?_)
        have e : ∑ t, (if hit (bs w) t w then log (p t)⁻¹ else 0) = log (X (bs w) w) := by
          simp only [hX]
          rw [log_prod (fun t _ => (f0 _ w t).ne')]
          exact sum_congr rfl (fun t _ => by split_ifs <;> simp)
        have := log_le_sub_one_of_pos (div_pos (X0 (bs w) w) c0)
        rw [log_div (X0 _ w).ne' c0.ne'] at this
        rw [e, mul_div_assoc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (μ0 w)
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, ← sum_mul, μ1]
        have := (div_le_one c0).2 E2
        linarith

/-- Theorem 2, in bits. The verifier's string has at most B bits, so there are fewer than 2^(B+1) strings; (J) holds
for each fixed string, with p = q 2^-s; each marked set is hit except with probability δ. -/
theorem names_cost_bits {Ω β ι : Type} [Fintype Ω] [Fintype β] [Fintype ι] (μ : Ω → ℝ) (μ0 : ∀ w, 0 ≤ μ w)
    (μ1 : ∑ w, μ w = 1) (hit : β → ι → Ω → Prop) (q s B : ℕ) (q0 : 0 < q) (qs : q ≤ 2 ^ s)
    (hB : Fintype.card β ≤ 2 ^ (B+1))
    (J : ∀ b (S : Finset ι), ∑ w, (if ∀ t ∈ S, hit b t w then μ w else 0) ≤ ((q : ℝ) / 2 ^ s) ^ S.card)
    (bs : Ω → β) (δ : ℝ) (hδ : ∀ t, 1 - δ ≤ ∑ w, if hit (bs w) t w then μ w else 0) :
    Fintype.card ι * ((1 - δ) * (s - logb 2 q) - 1) - 1 ≤ B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast q0
  have hqs : (q : ℝ) ≤ 2 ^ s := by exact_mod_cast qs
  have l2 : 0 < log 2 := log_pos one_lt_two
  have p1 : (q : ℝ) / 2 ^ s ≤ 1 := (div_le_one (by positivity)).2 hqs
  have h := hits μ μ0 μ1 hit (fun _ => (q : ℝ) / 2 ^ s) (fun _ => by positivity) (fun _ => p1)
    (fun b S => by simpa only [prod_const] using J b S) bs
  have e : log ((q : ℝ) / 2 ^ s)⁻¹ = (s - logb 2 q) * log 2 := by
    rw [log_inv, log_div hq.ne' (by positivity), log_pow, logb]; field_simp; ring
  have e0 : 0 ≤ log ((q : ℝ) / 2 ^ s)⁻¹ := log_nonneg ((one_le_inv₀ (by positivity)).2 p1)
  have h1 : Fintype.card ι * ((1 - δ) * log ((q : ℝ) / 2 ^ s)⁻¹)
      ≤ ∑ w, μ w * ∑ t, (if hit (bs w) t w then log ((q : ℝ) / 2 ^ s)⁻¹ else 0) := by
    simp only [mul_sum]
    rw [sum_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun t _ => (mul_le_mul_of_nonneg_right (hδ t) e0).trans (le_of_eq ?_)
    rw [sum_mul]; exact sum_congr rfl fun w _ => by split_ifs <;> simp
  have h2 : log (Fintype.card β) ≤ (B + 1) * log 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card β) with h0 | h0
    · rw [h0]; simp; positivity
    · have := log_le_log (by exact_mod_cast h0) (show (Fintype.card β : ℝ) ≤ 2 ^ (B+1) by exact_mod_cast hB)
      rwa [log_pow, Nat.cast_add, Nat.cast_one] at this
  rw [e] at h1 h
  refine le_of_mul_le_mul_right ?_ l2
  linarith

/-- (J) holds, with equality, when each marked set is one independent uniform point and the points asked are fixed -/
theorem joint_of_uniform {A ι : Type} [Fintype A] [Nonempty A] [Fintype ι] (asked : Finset A) (S : Finset ι) :
    ∑ w : ι → A, (if ∀ t ∈ S, w t ∈ asked then ((Fintype.card A : ℝ)⁻¹) ^ Fintype.card ι else 0)
      = ((asked.card : ℝ) / Fintype.card A) ^ S.card := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := by positivity
  calc _ = ∑ w : ι → A, ∏ t, (if t ∈ S → w t ∈ asked then (Fintype.card A : ℝ)⁻¹ else 0) := by
        refine sum_congr rfl fun w _ => ?_
        rw [prod_ite_zero]; simp
    _ = ∏ t, ∑ a, (if t ∈ S → a ∈ asked then (Fintype.card A : ℝ)⁻¹ else 0) :=
        (Fintype.prod_sum fun t a => if t ∈ S → a ∈ asked then (Fintype.card A : ℝ)⁻¹ else 0).symm
    _ = ∏ t, if t ∈ S then (asked.card : ℝ) / Fintype.card A else 1 := by
        refine prod_congr rfl fun t _ => ?_
        by_cases h : t ∈ S <;> simp [h, hA, div_eq_mul_inv]
    _ = _ := by simp [div_pow]

/-- The hypotheses of names_cost_bits hold with q = m, B = m s and δ = 0 for m uniform points of s bits and a
verifier that is given them all and asks them. The bound m (s - log m - 1) - 1 is then within m (log m + 1) + 1 of B. -/
theorem names_instance (m s : ℕ) :
    let μ : (Fin m → Fin s → Bool) → ℝ := fun _ => ((2 : ℝ) ^ s)⁻¹ ^ m
    let hit : (Fin m → Fin s → Bool) → Fin m → (Fin m → Fin s → Bool) → Prop := fun b t w => ∃ j, b j = w t
    ∑ w, μ w = 1 ∧ Fintype.card (Fin m → Fin s → Bool) ≤ 2 ^ (m * s + 1) ∧
    (∀ b (S : Finset (Fin m)), ∑ w, (if ∀ t ∈ S, hit b t w then μ w else 0) ≤ ((m : ℝ) / 2 ^ s) ^ S.card) ∧
    ∀ t, 1 - 0 ≤ ∑ w, if hit w t w then μ w else 0 := by
  intro μ hit
  have cA : Fintype.card (Fin s → Bool) = 2 ^ s := by simp
  have h1 : ∑ w, μ w = 1 := by simp [μ]
  refine ⟨h1, ?_, fun b S => ?_, fun t => ?_⟩
  · rw [Fintype.card_fun, cA, Fintype.card_fin, ← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · refine le_of_eq_of_le (by convert joint_of_uniform (univ.image b) S <;> simp [hit, μ]) ?_
    rw [cA]; push_cast; gcongr
    exact card_image_le.trans (by simp)
  · have : ∀ w, hit w t w := fun w => ⟨t, rfl⟩
    simp [this, h1]

/-- In nats: KL(P||Q) >= P(E) log(1/b) - log 2 whenever Q(E) <= b. -/
theorem kl_event {Ω : Type} [Fintype Ω] (P Q : Ω → ℝ) (P0 : ∀ w, 0 ≤ P w) (Q0 : ∀ w, 0 ≤ Q w)
    (ac : ∀ w, 0 < P w → 0 < Q w) (P1 : ∑ w, P w = 1) (Q1 : ∑ w, Q w = 1) (E : Ω → Prop) (b : ℝ) (b0 : 0 < b)
    (hb : ∑ w, (if E w then Q w else 0) ≤ b) :
    (∑ w, if E w then P w else 0) * log b⁻¹ - log 2 ≤ ∑ w, P w * log (P w / Q w) := by
  have key : ∀ w, (if E w then P w else 0) * log b⁻¹ - P w * log 2 + P w
      - ((if E w then Q w else 0) / (2*b) + Q w / 2) ≤ P w * log (P w / Q w) := by
    intro w
    have q := Q0 w
    rcases (P0 w).eq_or_lt with h | h
    · rw [← h]
      have : 0 ≤ (if E w then Q w else 0) / (2*b) + Q w / 2 := by split_ifs <;> positivity
      simp only [ite_self]; linarith
    have hq := ac w h
    rw [log_div h.ne' hq.ne', log_inv]
    split_ifs
    · have := log_le_sub_one_of_pos (show 0 < Q w / (2*b) / P w by positivity)
      rw [log_div (by positivity) h.ne', log_div hq.ne' (by positivity), log_mul (by norm_num) b0.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      rw [mul_sub (P w) (_ / _), mul_div_cancel₀ _ h.ne'] at h2
      nlinarith
    · have := log_le_sub_one_of_pos (show 0 < Q w / 2 / P w by positivity)
      rw [log_div (by positivity) h.ne', log_div hq.ne' (by norm_num)] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      rw [mul_sub (P w) (_ / _), mul_div_cancel₀ _ h.ne'] at h2
      simp only [zero_div]
      nlinarith
  have := sum_le_sum (fun w (_ : w ∈ univ) => key w)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, P1, Q1] at this
  have h3 : (∑ w, if E w then Q w else 0) / (2*b) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! Depth lower bound. An item gives each leaf its depth (⊤ = not covered). -/
section Overlap
variable {f D : ℕ}
abbrev Item (f D : ℕ) := Fin f × ZMod (D+1) → ℕ∞
abbrev V (f D : ℕ) := Fin f → ZMod (D+1)
def rawI (l : Fin f × ZMod (D+1)) : Item f D := fun x => if x = l then 0 else ⊤
def inp (obj : ℕ → V f D → Finset (Item f D)) : ℕ → V f D → Fin f → Finset (Item f D)
  | 0, v, u => {rawI (u, v u)}
  | j+1, v, u => obj j (v + Pi.single u 1)
def Inh (I : Fin f → Finset (Item f D)) (it : Item f D) : Prop := ∃ u, ∃ a ∈ I u, a ≤ it
def New (I : Fin f → Finset (Item f D)) (it : Item f D) : Prop :=
  ∀ l, it l ≠ ⊤ → ∃ u, ∃ a ∈ I u, a l + 1 ≤ it l
structure Policy (f D k : ℕ) where
  obj : ℕ → V f D → Finset (Item f D)
  card : ∀ j v, j ≤ D → (obj j v).card ≤ k
  src : ∀ j v, j ≤ D → ∀ it ∈ obj j v, Inh (inp obj j v) it ∨ New (inp obj j v) it
  cov : ∀ j v u, j ≤ D → ∃ it ∈ obj j v, it (u, v u + j) ≠ ⊤
variable {k : ℕ} (P : Policy f D k)
/-- depth of the u-end in O(j,v): least over the items held -/
noncomputable def Policy.dep (j : ℕ) (v : V f D) (u : Fin f) : ℕ∞ := (P.obj j v).inf (fun it => it (u, v u + j))

lemma from_inp {j v} (hj : j ≤ D) {it} (h : it ∈ P.obj j v) {l} (hl : it l ≠ ⊤) :
    ∃ u, ∃ a ∈ inp P.obj j v u, a l ≠ ⊤ := by
  rcases P.src j v hj it h with ⟨u, a, ha, hle⟩ | hn
  · exact ⟨u, a, ha, ne_top_of_le_ne_top hl (hle l)⟩
  · obtain ⟨u, a, ha, hle⟩ := hn l hl
    exact ⟨u, a, ha, ne_top_of_le_ne_top hl (le_self_add.trans hle)⟩
lemma supp : ∀ j v, j ≤ D → ∀ it ∈ P.obj j v, ∀ u z, it (u, z) ≠ ⊤ → ∃ i : ℕ, i ≤ j ∧ z = v u + i := by
  intro j
  induction j with
  | zero =>
    intro v hj it h u z hl
    obtain ⟨u', a, ha, h2⟩ := from_inp P hj h hl
    simp only [inp, mem_singleton] at ha
    subst ha
    simp [rawI] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨0, le_rfl, by simp⟩
  | succ j ih =>
    intro v hj it h u z hl
    obtain ⟨u', a, ha, h2⟩ := from_inp P hj h hl
    obtain ⟨i, hi, rfl⟩ := ih _ (by omega) a ha u z h2
    by_cases e : u = u'
    · subst e; exact ⟨i+1, by omega, by simp; ring⟩
    · exact ⟨i, by omega, by simp [e]⟩
lemma excl {j v u u'} (hj : j ≤ D) {a} (ha : a ∈ inp P.obj j v u') (h : a (u, v u + j) ≠ ⊤) : u' = u := by
  cases j with
  | zero =>
    simp only [inp, mem_singleton] at ha
    subst ha
    simp [rawI] at h
    exact h.1.symm
  | succ j =>
    obtain ⟨i, hi, e⟩ := supp P j _ (by omega) a ha u _ h
    by_contra hne
    rw [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hne), add_zero, add_right_inj,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
    omega
lemma local_step (hk : k < f) {j} (hj : j ≤ D) (v : V f D) :
    ∑ u, (inp P.obj j v u).inf (fun it => it (u, v u + j)) + ((f - k + 1 : ℕ) : ℕ∞) ≤ ∑ u, P.dep j v u := by
  have : ∀ u, ∃ c ∈ P.obj j v, P.dep j v u = c (u, v u + j) ∧ c (u, v u + j) ≠ ⊤ := by
    intro u
    obtain ⟨it, h1, h2⟩ := P.cov j v u hj
    obtain ⟨c, h3, h4⟩ := exists_mem_eq_inf (P.obj j v) ⟨it, h1⟩ (fun it => it (u, v u + j))
    exact ⟨c, h3, h4, ne_top_of_le_ne_top h2 (h4 ▸ inf_le h1)⟩
  choose c c1 c2 c3 using this
  set K := univ.filter (fun u => ¬ New (inp P.obj j v) (c u)) with hK
  have inj : Set.InjOn c K := by
    intro u hu u2 _ e
    obtain ⟨u', a, ha, hle⟩ := (P.src j v hj _ (c1 u)).resolve_right (mem_filter.1 hu).2
    have a1 := excl P hj ha (ne_top_of_le_ne_top (c3 u) (hle _))
    have a2 := excl P hj ha (ne_top_of_le_ne_top (c3 u2) (e ▸ hle _))
    exact a1.symm.trans a2
  have hc := P.card j v hj
  have k1 : K.card ≤ (P.obj j v).card := card_le_card_of_injOn c (fun u _ => c1 u) inj
  obtain ⟨u0, _, hu0⟩ := exists_mem_notMem_of_card_lt_card (s := K) (t := univ) (by simp; omega)
  have k2 : K.card ≤ ((P.obj j v).erase (c u0)).card := card_le_card_of_injOn c (fun u hu =>
    mem_erase.2 ⟨fun e => hu0 (mem_filter.2 ⟨mem_univ _, e ▸ (mem_filter.1 hu).2⟩), c1 u⟩) inj
  rw [card_erase_of_mem (c1 u0)] at k2
  have k3 := card_pos.2 ⟨_, c1 u0⟩
  have k4 := card_filter_add_card_filter_not (s := univ) (fun u => New (inp P.obj j v) (c u))
  rw [← hK, card_univ, Fintype.card_fin] at k4
  have k5 : ((f - k + 1 : ℕ) : ℕ∞) ≤ ∑ u, (if New (inp P.obj j v) (c u) then 1 else 0) := by
    rw [sum_boole]; exact Nat.cast_le.2 (by omega)
  refine (add_le_add_right k5 _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum (fun u _ => ?_)
  rw [c2]
  split_ifs with hn
  · obtain ⟨u', a, ha, hle⟩ := hn _ (c3 u)
    obtain rfl := excl P hj ha (ne_top_of_le_ne_top (c3 u) (le_self_add.trans hle))
    exact (add_le_add_left (inf_le ha) _).trans hle
  · obtain ⟨u', a, ha, hle⟩ := (P.src j v hj _ (c1 u)).resolve_right hn
    obtain rfl := excl P hj ha (ne_top_of_le_ne_top (c3 u) (hle _))
    rw [add_zero]; exact (inf_le ha).trans (hle _)
theorem sum_dep (hk : k < f) : ∀ j, j ≤ D →
    ∑ _v : V f D, (((j+1) * (f - k + 1) : ℕ) : ℕ∞) ≤ ∑ v, ∑ u, P.dep j v u := by
  intro j
  induction j with
  | zero => exact fun hj => sum_le_sum (fun v _ => le_trans (by simp) (local_step P hk hj v))
  | succ j ih =>
    intro hj
    refine le_trans ?_ (sum_le_sum (fun v _ => local_step P hk hj v))
    have e : ∑ v : V f D, ∑ u, (inp P.obj (j+1) v u).inf (fun it => it (u, v u + (j+1 : ℕ)))
        = ∑ v, ∑ u, P.dep j v u := by
      rw [sum_comm, sum_comm (f := fun v u => P.dep j v u)]
      refine sum_congr rfl (fun u _ => ?_)
      rw [← Equiv.sum_comp (Equiv.addRight (Pi.single u 1 : V f D)) (fun v => P.dep j v u)]
      refine sum_congr rfl (fun v _ => ?_)
      simp [inp, Policy.dep, add_assoc, add_comm (1 : ZMod (D+1))]
    rw [sum_add_distrib, e]
    refine le_trans (le_of_eq ?_) (add_le_add_left (ih (by omega)) _)
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun _ _ => ?_)
    rw [← Nat.cast_add]; congr 1; ring
/-- If every end of every final object has depth <= d then f d >= (D+1)(f-k+1),
i.e. d >= n(f-k+1)/f^2 with n = f(D+1). -/
theorem depth_lower_bound (hk : k < f) (d : ℕ) (h : ∀ v u, P.dep D v u ≤ d) : (D+1) * (f - k + 1) ≤ f * d := by
  have h1 := (sum_dep P hk D le_rfl).trans (sum_le_sum (fun v _ => sum_le_sum (fun u _ => h v u)))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have h2 : Fintype.card (V f D) * ((D+1) * (f - k + 1)) ≤ Fintype.card (V f D) * (f * d) := by
    exact_mod_cast h1
  exact Nat.le_of_mul_le_mul_left h2 Fintype.card_pos
/-- the hypotheses are satisfiable (k=1, one new item per merge, tracked on the ends) -/
noncomputable def one (f D : ℕ) : Policy f D 1 where
  obj := fun j v => {fun l : Fin f × ZMod (D+1) => if l.2 = v l.1 + j then (((j+1 : ℕ)) : ℕ∞) else ⊤}
  card := by simp
  cov := by simp
  src := by
    intro j v _ it h
    rw [mem_singleton] at h
    subst h
    refine Or.inr (fun ⟨u, z⟩ hl => ?_)
    have e : z = v u + j := by by_contra hh; simp [hh] at hl
    subst e
    cases j with
    | zero => exact ⟨u, _, mem_singleton_self _, by simp [rawI]⟩
    | succ j => exact ⟨u, _, mem_singleton_self _, by simp [add_assoc, add_comm (1 : ZMod (D+1)), one_add_one_eq_two]⟩
/-- with one slot the bound is attained -/
theorem one_dep (f D : ℕ) (v : V f D) (u : Fin f) : (one f D).dep D v u = (D + 1 : ℕ) := by
  simp [Policy.dep, one]
/-- with f slots every end is inherited raw, so k < f is needed -/
noncomputable def all (f D : ℕ) : Policy f D f where
  obj := fun j v => univ.image fun u => rawI (u, v u + j)
  card := fun _ _ _ => card_image_le.trans (by simp)
  cov := fun j v u _ => ⟨_, mem_image_of_mem _ (mem_univ u), by simp [rawI]⟩
  src := by
    intro j v _ it h
    obtain ⟨u, -, rfl⟩ := mem_image.1 h
    refine Or.inl ⟨u, _, ?_, le_rfl⟩
    cases j with
    | zero => simp [inp]
    | succ j => exact mem_image.2 ⟨u, mem_univ _, by simp [add_assoc, add_comm (1 : ZMod (D+1))]⟩
theorem all_dep (f D : ℕ) (v : V f D) (u : Fin f) : (all f D).dep D v u = 0 :=
  le_antisymm ((inf_le (mem_image_of_mem _ (mem_univ u))).trans (by simp [rawI])) bot_le
end Overlap
end Hits
#print axioms Hits.hits
#print axioms Hits.kl_event
#print axioms Hits.depth_lower_bound
#print axioms Hits.one_dep
#print axioms Hits.all_dep
#print axioms Hits.names_cost_bits
#print axioms Hits.names_instance
