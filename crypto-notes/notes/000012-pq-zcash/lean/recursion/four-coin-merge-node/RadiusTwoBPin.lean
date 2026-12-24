import Mathlib
/-! Counting core. Finite weighted laws. -/
namespace RadiusPins
set_option linter.deprecated false
set_option linter.unusedSectionVars false
open Finset Classical

structure Law (X : Type*) [Fintype X] where
  w : X → ℝ
  nn : ∀ x, 0 ≤ w x
  one : ∑ x, w x = 1

variable {X : Type*} [Fintype X]

noncomputable def Law.E (L : Law X) (f : X → ℝ) : ℝ := ∑ x, L.w x * f x
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0
noncomputable def Law.P (L : Law X) (p : X → Prop) : ℝ := L.E fun x => ind (p x)

lemma ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, if_false]; split_ifs <;> norm_num
lemma Law.E_mono (L : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : L.E f ≤ L.E g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (L.nn x)
lemma Law.E_const (L : Law X) (a : ℝ) : L.E (fun _ => a) = a := by
  unfold Law.E; rw [← sum_mul, L.one, one_mul]
lemma Law.E_nn (L : Law X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ L.E f := by
  rw [← L.E_const 0]; exact L.E_mono h
lemma Law.P_nn (L : Law X) (p : X → Prop) : 0 ≤ L.P p := L.E_nn fun _ => ind_nn _
lemma Law.P_mono (L : Law X) {p q : X → Prop} (h : ∀ x, p x → q x) : L.P p ≤ L.P q :=
  L.E_mono fun x => ind_mono (h x)
lemma Law.E_add (L : Law X) (f g : X → ℝ) : L.E (fun x => f x + g x) = L.E f + L.E g := by
  unfold Law.E; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
lemma Law.E_mul (L : Law X) (f : X → ℝ) (a : ℝ) : L.E (fun x => f x * a) = L.E f * a := by
  unfold Law.E; rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
lemma Law.E_sum (L : Law X) {J : Type*} (s : Finset J) (f : J → X → ℝ) :
    L.E (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, L.E (f j) := by
  unfold Law.E; simp_rw [mul_sum]; exact sum_comm
lemma Law.E_comm {Y : Type*} [Fintype Y] (L : Law X) (L' : Law Y) (f : X → Y → ℝ) :
    L.E (fun x => L'.E (f x)) = L'.E (fun y => L.E (fun x => f x y)) := by
  unfold Law.E; simp_rw [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
/-- Jensen for the square root -/
lemma Law.E_sqrt (L : Law X) (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    L.E (fun x => √(f x)) ≤ √(L.E f) := by
  apply Real.le_sqrt_of_sq_le
  set m := L.E (fun x => √(f x))
  have h1 : 0 ≤ L.E (fun x => (f x + √(f x) * (-2 * m)) + m^2) := L.E_nn fun x => by
    have := Real.sq_sqrt (h x); nlinarith [sq_nonneg (√(f x) - m)]
  rw [L.E_add, L.E_add, L.E_mul, L.E_const] at h1
  nlinarith
lemma ind_exists_le {J : Type*} (s : Finset J) (p : J → Prop) :
    ind (∃ j ∈ s, p j) ≤ ∑ j ∈ s, ind (p j) := by
  by_cases h : ∃ j ∈ s, p j
  · obtain ⟨j, hj, hp⟩ := h
    calc _ ≤ ind (p j) := ind_mono fun _ => hp
      _ ≤ _ := single_le_sum (f := fun j => ind (p j)) (fun i _ => ind_nn _) hj
  · have : ind (∃ j ∈ s, p j) = 0 := by unfold ind; rw [if_neg h]
    rw [this]; exact sum_nonneg fun _ _ => ind_nn _
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

section Main
variable {Pt W S : Type*} [Fintype Pt] (L : Law Pt) (Cand : Pt → Finset W)

def Conflict (φ : W → S) (c c' : Pt) : Prop :=
  ∃ u ∈ Cand c, ∃ u' ∈ Cand c', u ≠ u' ∧ φ u = φ u'
/-- density of conflicting pairs -/
noncomputable def gam (φ : W → S) : ℝ := L.E fun c => L.P fun c' => Conflict Cand φ c c'
/-- O(c): the members with value F -/
noncomputable def O (φ : W → S) (F : S) (c : Pt) : Finset W := (Cand c).filter fun u => φ u = F
noncomputable def M (φ : W → S) (F : S) : ℝ := L.P fun c => (O Cand φ F c).Nonempty
noncomputable def m (φ : W → S) (F : S) (a : W) : ℝ := L.P fun c => O Cand φ F c = {a}
/-- probability that some member with value F differs from a -/
noncomputable def miss (φ : W → S) (F : S) (a : W) : ℝ :=
  L.P fun c => ∃ u ∈ Cand c, φ u = F ∧ u ≠ a

lemma gam_nn (φ : W → S) : 0 ≤ gam L Cand φ := L.E_nn fun _ => L.P_nn _

/-- r = M - m_a is exactly the miss probability -/
lemma miss_eq (φ : W → S) (F : S) (a : W) :
    miss L Cand φ F a = M L Cand φ F - m L Cand φ F a := by
  rw [eq_sub_iff_add_eq]; unfold miss m M Law.P; rw [← L.E_add]
  congr 1; funext c
  by_cases h1 : ∃ u ∈ Cand c, φ u = F ∧ u ≠ a
  · obtain ⟨u, hu, hF, hne⟩ := id h1
    have hm : u ∈ O Cand φ F c := mem_filter.2 ⟨hu, hF⟩
    have h2 : ¬ O Cand φ F c = {a} := fun e => hne (by simpa [e] using hm)
    have h3 : (O Cand φ F c).Nonempty := ⟨u, hm⟩
    unfold ind; rw [if_pos h1, if_neg h2, if_pos h3]; ring
  · have : O Cand φ F c = {a} ↔ (O Cand φ F c).Nonempty := by
      constructor
      · intro e; rw [e]; exact singleton_nonempty a
      · intro hn
        refine eq_singleton_iff_nonempty_unique_mem.2 ⟨hn, fun u hu => ?_⟩
        by_contra hne
        exact h1 ⟨u, (mem_filter.1 hu).1, (mem_filter.1 hu).2, hne⟩
    unfold ind; rw [if_neg h1]; simp only [this]; ring_nf

/-- gam ≥ M r ≥ r² when Pin has the largest mass m among candidates. -/
theorem gam_ge (φ : W → S) (F : S) (pin : W)
    (hmax : ∀ c, ∀ a ∈ Cand c, m L Cand φ F a ≤ m L Cand φ F pin) :
    M L Cand φ F * miss L Cand φ F pin ≤ gam L Cand φ ∧
    miss L Cand φ F pin ^ 2 ≤ M L Cand φ F * miss L Cand φ F pin := by
  constructor
  · unfold gam
    conv_lhs => unfold M Law.P
    rw [← L.E_mul]
    refine L.E_mono fun c => ?_
    by_cases h : (O Cand φ F c).Nonempty
    · obtain ⟨a, ha⟩ := id h
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      have e : ind (O Cand φ F c).Nonempty = 1 := by unfold ind; rw [if_pos h]
      rw [e, one_mul]
      calc miss L Cand φ F pin ≤ miss L Cand φ F a := by
            rw [miss_eq, miss_eq]; linarith [hmax c a ha1]
        _ ≤ _ := L.P_mono fun c' ⟨u, hu, hF, hne⟩ => ⟨a, ha1, u, hu, hne.symm, ha2.trans hF.symm⟩
    · have e : ind (O Cand φ F c).Nonempty = 0 := by unfold ind; rw [if_neg h]
      rw [e, zero_mul]; exact L.P_nn _
  · have h0 : 0 ≤ miss L Cand φ F pin := L.P_nn _
    have h1 : miss L Cand φ F pin ≤ M L Cand φ F := by
      rw [miss_eq]; linarith [show 0 ≤ m L Cand φ F pin from L.P_nn _]
    nlinarith

lemma exists_max [Nonempty W] (φ : W → S) (F : S) : ∃ pin : W,
    (∀ c, ∀ a ∈ Cand c, m L Cand φ F a ≤ m L Cand φ F pin) ∧
    ((∃ c, (Cand c).Nonempty) → ∃ c, pin ∈ Cand c) := by
  by_cases h : (univ.biUnion Cand).Nonempty
  · obtain ⟨p, hp, hm⟩ := exists_max_image _ (m L Cand φ F) h
    exact ⟨p, fun c a ha => hm a (mem_biUnion.2 ⟨c, mem_univ _, ha⟩),
      fun _ => let ⟨c, _, hc⟩ := mem_biUnion.1 hp; ⟨c, hc⟩⟩
  · refine ⟨Classical.arbitrary W, fun c a ha => (h ⟨a, mem_biUnion.2 ⟨c, mem_univ _, ha⟩⟩).elim,
      fun ⟨c, a, ha⟩ => (h ⟨a, mem_biUnion.2 ⟨c, mem_univ _, ha⟩⟩).elim⟩

/-- Pin: a function of the table (Cand), φ and F ONLY (so fixed before the middle). -/
noncomputable def Pin [Nonempty W] (φ : W → S) (F : S) : W := (exists_max L Cand φ F).choose

theorem miss_Pin [Nonempty W] (φ : W → S) (F : S) :
    miss L Cand φ F (Pin L Cand φ F) ≤ √(gam L Cand φ) := by
  obtain ⟨h1, h2⟩ := gam_ge L Cand φ F _ (exists_max L Cand φ F).choose_spec.1
  exact Real.le_sqrt_of_sq_le (h2.trans h1)

variable {Ω : Type*} [Fintype Ω] (LΩ : Law Ω) (φ : Ω → W → S) (K : ℕ) (δ : ℝ)

/-- E gam ≤ K² δ -/
theorem E_gam (hK : ∀ c, (Cand c).card ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : ∀ c c', ∀ u ∈ Cand c, ∀ u' ∈ Cand c', u ≠ u' → LΩ.P (fun ω => φ ω u = φ ω u') ≤ δ) :
    LΩ.E (fun ω => gam L Cand (φ ω)) ≤ K^2 * δ := by
  unfold gam
  rw [LΩ.E_comm, ← L.E_const (K^2 * δ)]
  refine L.E_mono fun c => ?_
  unfold Law.P
  rw [LΩ.E_comm, ← L.E_const (K^2 * δ)]
  refine L.E_mono fun c' => ?_
  calc LΩ.E (fun ω => ind (Conflict Cand (φ ω) c c'))
      ≤ LΩ.E (fun ω => ∑ u ∈ Cand c, ∑ u' ∈ Cand c', ind (u ≠ u' ∧ φ ω u = φ ω u')) :=
        LΩ.E_mono fun ω => (ind_exists_le _ _).trans (sum_le_sum fun u _ => ind_exists_le _ _)
    _ = ∑ u ∈ Cand c, ∑ u' ∈ Cand c', LΩ.E (fun ω => ind (u ≠ u' ∧ φ ω u = φ ω u')) := by
        rw [LΩ.E_sum]; exact sum_congr rfl fun u _ => LΩ.E_sum _ _
    _ ≤ ∑ _u ∈ Cand c, ∑ _u' ∈ Cand c', δ := by
        refine sum_le_sum fun u hu => sum_le_sum fun u' hu' => ?_
        by_cases e : u = u'
        · have : (fun ω => ind (u ≠ u' ∧ φ ω u = φ ω u')) = fun _ => 0 := by
            funext ω; unfold ind; simp [e]
          rw [this, LΩ.E_const]; exact hδ0
        · exact (LΩ.E_mono fun ω => ind_mono And.right).trans (hδ c c' u hu u' hu' e)
    _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        have a : ((Cand c).card : ℝ) ≤ K := by exact_mod_cast hK c
        have b : ((Cand c').card : ℝ) ≤ K := by exact_mod_cast hK c'
        have : ((Cand c).card : ℝ) * (Cand c').card ≤ K^2 := by
          rw [sq]; exact mul_le_mul a b (by positivity) (by positivity)
        nlinarith

/-- One column: whatever F the prover answers to φ, with c drawn last, some candidate with value F differs from Pin with expected probability ≤ K √δ. -/
theorem column [Nonempty W] (F : Ω → S) (hK : ∀ c, (Cand c).card ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : ∀ c c', ∀ u ∈ Cand c, ∀ u' ∈ Cand c', u ≠ u' → LΩ.P (fun ω => φ ω u = φ ω u') ≤ δ) :
    LΩ.E (fun ω => miss L Cand (φ ω) (F ω) (Pin L Cand (φ ω) (F ω))) ≤ K * √δ := by
  calc _ ≤ LΩ.E (fun ω => √(gam L Cand (φ ω))) := LΩ.E_mono fun ω => miss_Pin L Cand _ _
    _ ≤ √(LΩ.E fun ω => gam L Cand (φ ω)) := LΩ.E_sqrt _ fun ω => gam_nn L Cand _
    _ ≤ √(K^2 * δ) := Real.sqrt_le_sqrt (E_gam L Cand LΩ φ K δ hK hδ0 hδ)
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end Main

/-- Assembled on-table bound. ω fixes φ and the answers F_j (any joint law with φ's marginal meeting δ);
the middle mid has any law depending on ω, error ≤ e for every W fixed before it (Bad may read the
V_j, which are part of mid); c is drawn last, independently. The probability that SOME tuple of
candidates with the pinned values makes the middle err is ≤ e + k K √δ. -/
theorem onTable {Pt W S Ω Mid J : Type*} [Fintype Pt] [Fintype Ω] [Fintype Mid] [Fintype J] [Nonempty W]
    (L : Law Pt) (Cand : J → Pt → Finset W) (LΩ : Law Ω) (φ : Ω → W → S) (F : Ω → J → S)
    (LM : Ω → Law Mid) (Bad : Ω → Mid → (J → W) → Prop) (K : ℕ) (δ e : ℝ)
    (hK : ∀ j c, (Cand j c).card ≤ K) (hδ0 : 0 ≤ δ)
    (hδ : ∀ j c c', ∀ u ∈ Cand j c, ∀ u' ∈ Cand j c', u ≠ u' → LΩ.P (fun ω => φ ω u = φ ω u') ≤ δ)
    (he : ∀ ω w, (LM ω).P (fun mid => Bad ω mid w) ≤ e) :
    LΩ.E (fun ω => (LM ω).E fun mid => L.P fun c =>
      ∃ w : J → W, (∀ j, w j ∈ Cand j c ∧ φ ω (w j) = F ω j) ∧ Bad ω mid w)
      ≤ e + Fintype.card J * (K * √δ) := by
  let pin : Ω → J → W := fun ω j => Pin L (Cand j) (φ ω) (F ω j)
  calc _ ≤ LΩ.E (fun ω => e + ∑ j, miss L (Cand j) (φ ω) (F ω j) (pin ω j)) := by
        refine LΩ.E_mono fun ω => ?_
        calc _ ≤ (LM ω).E fun mid => ind (Bad ω mid (pin ω)) +
                ∑ j, miss L (Cand j) (φ ω) (F ω j) (pin ω j) := by
              refine (LM ω).E_mono fun mid => ?_
              unfold miss Law.P
              rw [← L.E_sum, ← L.E_const (ind (Bad ω mid (pin ω))), ← L.E_add]
              refine L.E_mono fun c => ?_
              refine le_trans ?_ (add_le_add le_rfl (ind_exists_le univ _))
              refine le_trans (ind_mono ?_) (ind_or_le _ _)
              rintro ⟨w, hw, hb⟩
              by_cases h : w = pin ω
              · exact Or.inl (h ▸ hb)
              · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
                exact Or.inr ⟨j, mem_univ _, w j, (hw j).1, (hw j).2, hj⟩
          _ ≤ _ := by
              rw [(LM ω).E_add, (LM ω).E_const]; exact add_le_add (he ω _) le_rfl
    _ ≤ _ := by
        rw [LΩ.E_add, LΩ.E_const, LΩ.E_sum]
        refine add_le_add le_rfl ?_
        calc _ ≤ ∑ _j : J, K * √δ := sum_le_sum fun j _ =>
              column L (Cand j) LΩ φ K δ (fun ω => F ω j) (hK j) hδ0 (hδ j)
          _ = _ := by simp

/-! ## The whole interactive lemma -/
section laws
variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C]

noncomputable def prodLaw (Ls : J → Law C) : Law (J → C) where
  w c := ∏ j, (Ls j).w (c j)
  nn c := prod_nonneg fun j _ => (Ls j).nn _
  one := by
    rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [Law.one]

lemma resample (Ls : J → Law C) (j : J) (f : (J → C) → ℝ) :
    (prodLaw Ls).E f = (prodLaw Ls).E fun c => (Ls j).E fun y => f (Function.update c j y) := by
  have key : ∀ (c : J → C) (y : C), (prodLaw Ls).w (Function.update c j y) * (Ls j).w (c j)
      = (prodLaw Ls).w c * (Ls j).w y := by
    intro c y
    simp only [prodLaw]
    rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ (fun i => (Ls i).w (c i)) (mem_univ j)]
    have : ∏ i ∈ univ.erase j, (Ls i).w (Function.update c j y i) = ∏ i ∈ univ.erase j, (Ls i).w (c i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [this, Function.update_self]; ring
  have h1 : (prodLaw Ls).E f = ∑ p : (J → C) × C, (prodLaw Ls).w p.1 * (Ls j).w p.2 * f p.1 := by
    rw [Fintype.sum_prod_type]; unfold Law.E
    refine sum_congr rfl fun c _ => ?_
    have : ∑ y, (prodLaw Ls).w c * (Ls j).w y * f c = (prodLaw Ls).w c * f c * ∑ y, (Ls j).w y := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, (Ls j).one, mul_one]
  let sw : (J → C) × C → (J → C) × C := fun p => (Function.update p.1 j p.2, p.1 j)
  have inv : Function.Involutive sw := fun p => by simp [sw]
  rw [h1, ← Equiv.sum_comp inv.toPerm, Fintype.sum_prod_type]
  unfold Law.E
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [Function.Involutive.coe_toPerm, sw]
  rw [key]; ring

lemma marginal (Ls : J → Law C) (j : J) (g : C → ℝ) :
    (prodLaw Ls).E (fun x => g (x j)) = (Ls j).E g := by
  rw [resample Ls j]; simp only [Function.update_self]; exact Law.E_const _ _
end laws

/-- law of "rerun until p": L conditioned on p (L itself on a null p, never reached) -/
noncomputable def cond (L : Law X) (p : X → Prop) : Law X :=
  if h : 0 < L.P p then
    { w := fun x => L.w x * ind (p x) / L.P p
      nn := fun x => div_nonneg (mul_nonneg (L.nn x) (ind_nn _)) h.le
      one := by rw [← sum_div]; exact div_self h.ne' }
  else L

lemma cond_E (L : Law X) (p : X → Prop) (g : X → ℝ) :
    L.P p * (cond L p).E g = L.E fun x => ind (p x) * g x := by
  by_cases h : 0 < L.P p
  · unfold cond; rw [dif_pos h]; unfold Law.E; rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    field_simp
  · have h0 : L.P p = 0 := le_antisymm (not_lt.1 h) (L.P_nn p)
    rw [h0, zero_mul]
    have := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (L.nn x) (ind_nn (p x)))).1 h0
    unfold Law.E; symm
    exact sum_eq_zero fun x hx => by rw [← mul_assoc, this x hx, zero_mul]

/-- a run and its rerun until p see only pairs that satisfy p -/
lemma cond_congr (L : Law X) (p : X → Prop) (g g' : X → X → ℝ) (h : ∀ x y, p x → p y → g x y = g' x y) :
    L.E (fun x => ind (p x) * (cond L p).E (g x)) = L.E fun x => ind (p x) * (cond L p).E (g' x) := by
  by_cases h0 : 0 < L.P p
  · refine congrArg L.E (funext fun x => ?_)
    by_cases hx : p x
    · refine congrArg _ (mul_left_cancel₀ h0.ne' ?_)
      rw [cond_E, cond_E]
      refine congrArg L.E (funext fun y => ?_)
      by_cases hy : p y
      · rw [h x y hx hy]
      · simp [ind, hy]
    · simp [ind, hx]
  · rw [← cond_E, ← cond_E, le_antisymm (not_lt.1 h0) (L.P_nn p), zero_mul, zero_mul]

lemma exists_le_E (L : Law X) (f : X → ℝ) : ∃ x, f x ≤ L.E f := by
  have : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h; have := L.one; simp at this
  obtain ⟨x, -, hx⟩ := exists_min_image univ f univ_nonempty
  exact ⟨x, by rw [← L.E_const (f x)]; exact L.E_mono fun y => hx y (mem_univ _)⟩

/-- expected number of reruns "until acceptance" (geometric mean 1/a), entered on acceptance: ≤ 1 -/
lemma reruns (L : Law X) (p : X → Prop) : L.E (fun x => ind (p x) * (1 / L.P p)) ≤ 1 := by
  rw [L.E_mul]; change L.P p * _ ≤ 1
  rw [mul_one_div]; exact div_self_le_one _

noncomputable def bind {Ω Mid : Type*} [Fintype Ω] [Fintype Mid] (L : Law Ω) (LM : Ω → Law Mid) :
    Law (Ω × Mid) where
  w p := L.w p.1 * (LM p.1).w p.2
  nn p := mul_nonneg (L.nn _) ((LM _).nn _)
  one := by rw [Fintype.sum_prod_type]; simp [← mul_sum, Law.one]

lemma bind_E {Ω Mid : Type*} [Fintype Ω] [Fintype Mid] (L : Law Ω) (LM : Ω → Law Mid)
    (f : Ω × Mid → ℝ) : (bind L LM).E f = L.E fun ω => (LM ω).E fun m => f (ω, m) := by
  unfold Law.E; rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun m _ => by simp [bind]; ring

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

section forks
variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] (Ls : J → Law C)
  (acc : (J → C) → Prop)
/-- second point of a fork at j: conditioned on the accepting part of the fibre -/
noncomputable def fk (c : J → C) (j : J) : Law C := cond (Ls j) fun y => acc (Function.update c j y)

lemma fk_update (c : J → C) (j : J) (x : C) : fk Ls acc (Function.update c j x) j = fk Ls acc c j := by
  unfold fk; simp only [Function.update_idem]

/-- the second point of a fork is distributed as an accepted first point -/
lemma fork_off (j : J) (g : (J → C) → ℝ) :
    (prodLaw Ls).E (fun c => ind (acc c) * (fk Ls acc c j).E fun y => g (Function.update c j y))
      = (prodLaw Ls).E fun c => ind (acc c) * g c := by
  rw [resample Ls j, resample Ls j (fun c => ind (acc c) * g c)]
  congr 1; funext c
  simp only [fk_update, Function.update_idem]
  rw [Law.E_mul]
  exact cond_E (Ls j) (fun y => acc (Function.update c j y)) _

lemma fork_nu (j : J) (nu : C → C → Prop) (μ : ℝ) (hμ : ∀ y, (Ls j).P (fun x => nu x y) ≤ μ) :
    (prodLaw Ls).E (fun c => (fk Ls acc c j).P fun y => nu (c j) y) ≤ μ := by
  rw [resample Ls j, ← (prodLaw Ls).E_const μ]
  refine Law.E_mono _ fun c => ?_
  simp only [fk_update, Function.update_self]
  unfold Law.P
  rw [Law.E_comm, ← (fk Ls acc c j).E_const μ]
  exact Law.E_mono _ hμ

lemma fork_runs (j : J) :
    (prodLaw Ls).E (fun c => ind (acc c) * (1 / (Ls j).P fun y => acc (Function.update c j y))) ≤ 1 := by
  rw [resample Ls j]
  refine (Law.E_mono _ fun c => ?_).trans ((prodLaw Ls).E_const 1).le
  simp only [Function.update_idem]
  exact reruns (Ls j) (fun y => acc (Function.update c j y))
/-- On a line with acceptance a and bad edge mass b the fork errs with ≤ min(a,b/a) ≤ √b -/
lemma fork_edge (j : J) (bad : (J → C) → C → Prop) :
    (prodLaw Ls).E (fun c => ind (acc c) * (fk Ls acc c j).P (bad c))
      ≤ √((prodLaw Ls).E fun c => (Ls j).P (bad c)) := by
  rw [resample Ls j, resample Ls j (fun c => (Ls j).P (bad c))]
  refine le_trans (Law.E_mono _ fun c => ?_)
    (Law.E_sqrt _ _ fun c => Law.E_nn _ fun x => Law.P_nn _ _)
  simp only [fk_update]
  apply Real.le_sqrt_of_sq_le
  set Xc := (Ls j).E fun x => ind (acc (Function.update c j x)) *
    (fk Ls acc c j).P (bad (Function.update c j x)) with hX
  set a := (Ls j).P fun y => acc (Function.update c j y) with ha
  have h0 : 0 ≤ Xc := Law.E_nn _ fun x => mul_nonneg (ind_nn _) (Law.P_nn _ _)
  have h1 : Xc ≤ a := Law.E_mono _ fun x => mul_le_of_le_one_right (ind_nn _)
    ((Law.E_mono _ fun y => ind_le_one _).trans (Law.E_const _ 1).le)
  have h2 : Xc * a ≤ (Ls j).E fun x => (Ls j).P (bad (Function.update c j x)) := by
    rw [hX, ← Law.E_mul]
    refine Law.E_mono _ fun x => ?_
    have e : a * (fk Ls acc c j).P (bad (Function.update c j x)) = _ :=
      cond_E (Ls j) (fun y => acc (Function.update c j y)) _
    rw [mul_assoc, mul_comm _ a, e]
    refine (mul_le_of_le_one_left (Law.E_nn _ fun y => mul_nonneg (ind_nn _) (ind_nn _))
      (ind_le_one _)).trans (Law.E_mono _ fun y => mul_le_of_le_one_left (ind_nn _) (ind_le_one _))
  nlinarith
end forks

lemma slope_lin {R N Y J C : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup Y]
    [Module R Y] [Fintype J] [DecidableEq J] (cv : C → R) (A : N →ₗ[R] Y) (U0 : Y) (U : J → Y)
    (c : J → C) (j : J) (y : C) (z z' : N) (hu : IsUnit (cv (c j) - cv y))
    (h : A z = U0 + ∑ i, cv (c i) • U i)
    (h' : A z' = U0 + ∑ i, cv (Function.update c j y i) • U i) :
    A (Ring.inverse (cv (c j) - cv y) • (z - z')) = U j := by
  have : A (z - z') = (cv (c j) - cv y) • U j := by
    rw [map_sub, h, h', add_sub_add_left_eq_sub, ← sum_sub_distrib,
      sum_eq_single j (fun i _ hi => by rw [Function.update_of_ne hi, sub_self]) (by simp),
      Function.update_self, sub_smul]
  rw [map_smul, this, smul_smul, Ring.inverse_mul_cancel _ hu, one_smul]

/-- The protocol from the state after the names. Ω: verifier's pin φ, prover's F and coins;
Mid: middle coins and messages incl. E and V; z: last answer. -/
structure Proto (R N Y S V J C Ω Mid : Type*) [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup Y] [Module R Y] [AddCommGroup S] [Module R S] [AddCommGroup V] [Module R V]
    [Fintype C] [Fintype Ω] [Fintype Mid] where
  cv : C → R
  Ls : J → Law C
  /-- |z| ≤ B (with integrality, if N holds fractions) -/
  short : N → Prop
  /-- |v| ≤ 2B -/
  short2 : N → Prop
  short_sub : ∀ x y, short x → short y → short2 (x - y)
  A : N →ₗ[R] Y
  U0 : Y
  U : J → Y
  LΩ : Law Ω
  φ : Ω → N →ₗ[R] S
  F0 : Ω × Mid → S
  F : Ω → J → S
  LM : Ω → Law Mid
  Ev : Ω × Mid → N →ₗ[R] V
  V0 : Ω × Mid → V
  Vv : Ω × Mid → J → V
  midOK : Ω × Mid → Prop
  Rel : (J → N) → Prop
  z : Ω × Mid → (J → C) → N

namespace Proto
variable {R N Y S V J C Ω Mid : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [AddCommGroup Y] [Module R Y] [AddCommGroup S] [Module R S] [AddCommGroup V] [Module R V]
    [Fintype C] [Fintype Ω] [Fintype Mid] [Fintype J] [DecidableEq J]
    (P : Proto R N Y S V J C Ω Mid)

def acc (σ : Ω × Mid) (c : J → C) : Prop :=
  P.midOK σ ∧ P.A (P.z σ c) = P.U0 + ∑ i, P.cv (c i) • P.U i ∧
  P.φ σ.1 (P.z σ c) = P.F0 σ + ∑ i, P.cv (c i) • P.F σ.1 i ∧
  P.Ev σ (P.z σ c) = P.V0 σ + ∑ i, P.cv (c i) • P.Vv σ i ∧ P.short (P.z σ c)
noncomputable def LS : Law (Ω × Mid) := bind P.LΩ P.LM
noncomputable def slope (z z' : N) (x y : C) : N := Ring.inverse (P.cv x - P.cv y) • (z - z')
def IsSlope (w : N) : Prop := ∃ z z' x y, P.short z ∧ P.short z' ∧
  IsUnit (P.cv x - P.cv y) ∧ w = P.slope z z' x y
/-- extractor's output -/
noncomputable def ext (σ : Ω × Mid) (c x : J → C) : J → N :=
  fun j => P.slope (P.z σ c) (P.z σ (Function.update c j (x j))) (c j) (x j)
def Good (w : J → N) : Prop := P.Rel w ∧ ∀ j, P.A (w j) = P.U j ∧ P.IsSlope (w j)
/-- Pr[prover accepted and the coordinate-wise extractor's output is not good] -/
noncomputable def err : ℝ := P.LS.E fun σ => (prodLaw P.Ls).E fun c =>
  ind (P.acc σ c) * (prodLaw (fk P.Ls (P.acc σ) c)).P fun x => ¬ P.Good (P.ext σ c x)
def Solves (v : N) : Prop := v ≠ 0 ∧ P.A v = 0 ∧ P.short2 v
/-- success probability of the reduction: run, rerun with the same c until acceptance, output z - z' -/
noncomputable def adv : ℝ := (prodLaw P.Ls).E fun c => P.LS.E fun σ =>
  ind (P.acc σ c) * (cond P.LS fun σ' => P.acc σ' c).P fun σ' => P.Solves (P.z σ c - P.z σ' c)

lemma table (c : J → C) : ∃ t : N, P.LS.P (fun σ => P.acc σ c ∧ P.z σ c ≠ t) ≤
    P.LS.E fun σ => ind (P.acc σ c) *
      (cond P.LS fun σ' => P.acc σ' c).P fun σ' => P.Solves (P.z σ c - P.z σ' c) := by
  set Q := cond P.LS fun σ' => P.acc σ' c with hQ
  by_cases h : 0 < P.LS.P fun σ' => P.acc σ' c
  · obtain ⟨s, hs⟩ := exists_le_E Q fun σ' => P.LS.P (fun σ => P.acc σ c ∧ P.z σ c ≠ P.z σ' c)
    refine ⟨P.z s c, hs.trans ?_⟩
    unfold Law.P
    rw [Q.E_comm]
    refine Law.E_mono _ fun σ => ?_
    refine le_of_mul_le_mul_left ?_ h
    rw [mul_left_comm, hQ, cond_E, cond_E, mul_comm, ← Law.E_mul]
    refine Law.E_mono _ fun σ' => ?_
    rw [← ind_and, ← ind_and, ← ind_and]
    refine ind_mono fun ⟨h', h1, hne⟩ => ⟨⟨h', sub_ne_zero.2 hne, ?_, ?_⟩, h1⟩
    · rw [map_sub, h1.2.1, h'.2.1, sub_self]
    · exact P.short_sub _ _ h1.2.2.2.2 h'.2.2.2.2
  · refine ⟨0, le_trans (P.LS.P_mono fun σ => And.left) ((not_lt.1 h).trans ?_)⟩
    exact Law.E_nn _ fun σ => mul_nonneg (ind_nn _) (Law.P_nn _ _)

/-- slope_bound, if the middle has error e for every family outside the relation. -/
lemma slope_bound_all (μ δ e : ℝ) (hδ0 : 0 ≤ δ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ)
    (hδ : ∀ u u', P.IsSlope u → P.IsSlope u' → P.A u = P.A u' → u ≠ u' →
      P.LΩ.P (fun ω => P.φ ω u = P.φ ω u') ≤ δ)
    (he : ∀ ω w, ¬ P.Rel w → (P.LM ω).P
      (fun m => P.midOK (ω, m) ∧ ∀ j, P.Vv (ω, m) j = P.Ev (ω, m) (w j)) ≤ e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * (Fintype.card C * √δ)
      + (Fintype.card J + 1) * P.adv := by
  choose t ht using P.table
  let L := prodLaw P.Ls
  let n0 : Ω × Mid → ℝ := fun σ => L.P fun c => P.acc σ c ∧ P.z σ c ≠ t c
  have hn0 : P.LS.E n0 ≤ P.adv := by
    simp only [n0]; unfold Law.P; rw [Law.E_comm]; exact L.E_mono ht
  let Cand : J → (J → C) → Finset N := fun j c =>
    (univ.image fun y => P.slope (t c) (t (Function.update c j y)) (c j) y).filter
      fun u => P.IsSlope u ∧ P.A u = P.U j
  let Bad : Ω → Mid → (J → N) → Prop := fun ω m w =>
    ¬ P.Rel w ∧ P.midOK (ω, m) ∧ ∀ j, P.Vv (ω, m) j = P.Ev (ω, m) (w j)
  have hT := onTable L Cand P.LΩ (fun ω => P.φ ω) P.F P.LM Bad (Fintype.card C) δ e
    (fun j c => (card_filter_le _ _).trans card_image_le) hδ0
    (fun j c c' u hu u' hu' hne => hδ u u' (mem_filter.1 hu).2.1 (mem_filter.1 hu').2.1
      ((mem_filter.1 hu).2.2.trans (mem_filter.1 hu').2.2.symm) hne)
    (fun ω w => by
      by_cases hr : P.Rel w
      · refine le_trans ((P.LM ω).P_mono (q := fun _ => False) fun m h => h.1 hr) ?_
        unfold Law.P; rw [Law.E_const]; simpa [ind] using he0
      · exact le_trans ((P.LM ω).P_mono fun m h => h.2) (he ω w hr))
  let T : Ω × Mid → (J → C) → Prop := fun σ c =>
    ∃ w : J → N, (∀ j, w j ∈ Cand j c ∧ P.φ σ.1 (w j) = P.F σ.1 j) ∧ Bad σ.1 σ.2 w
  have hT' : P.LS.E (fun σ => L.P (T σ)) ≤ e + Fintype.card J * (Fintype.card C * √δ) := by
    unfold LS; rw [bind_E]; exact hT
  let off : Ω × Mid → (J → C) → Prop := fun σ c => ¬ P.acc σ c ∨ P.z σ c ≠ t c
  have pt : ∀ σ c x, P.acc σ c → ¬ P.Good (P.ext σ c x) →
      (T σ c ∨ (P.acc σ c ∧ P.z σ c ≠ t c)) ∨
      ∃ j ∈ (univ : Finset J), ¬ IsUnit (P.cv (c j) - P.cv (x j)) ∨ off σ (Function.update c j (x j)) := by
    intro σ c x ha hg
    by_contra hc
    simp only [off, not_or, not_exists, not_and, mem_univ, true_imp_iff, not_not, ne_eq] at hc
    obtain ⟨⟨hnT, h0⟩, hj⟩ := hc
    have h0 := h0 ha
    have hsl : ∀ j, P.A (P.ext σ c x j) = P.U j ∧ P.IsSlope (P.ext σ c x j) := fun j =>
      ⟨slope_lin P.cv P.A P.U0 P.U c j (x j) _ _ (hj j).1 ha.2.1 (hj j).2.1.2.1,
       _, _, _, _, ha.2.2.2.2, (hj j).2.1.2.2.2.2, (hj j).1, rfl⟩
    refine hnT ⟨P.ext σ c x, fun j => ⟨mem_filter.2 ⟨mem_image.2 ⟨x j, mem_univ _, ?_⟩,
      (hsl j).2, (hsl j).1⟩, ?_⟩, fun hr => hg ⟨hr, hsl⟩, ha.1, fun j => ?_⟩
    · rw [← h0, ← (hj j).2.2]; rfl
    · exact slope_lin P.cv (P.φ σ.1) _ _ c j (x j) _ _ (hj j).1 ha.2.2.1 (hj j).2.1.2.2.1
    · exact (slope_lin P.cv (P.Ev σ) _ _ c j (x j) _ _ (hj j).1 ha.2.2.2.1 (hj j).2.1.2.2.2.1).symm
  have step : ∀ σ, (L.E fun c => ind (P.acc σ c) *
        (prodLaw (fk P.Ls (P.acc σ) c)).P fun x => ¬ P.Good (P.ext σ c x))
      ≤ L.P (T σ) + (n0 σ * (Fintype.card J + 1) + Fintype.card J * μ) := by
    intro σ
    calc _ ≤ L.E fun c => (ind (T σ c) + ind (P.acc σ c ∧ P.z σ c ≠ t c)) +
          ∑ j, (((fk P.Ls (P.acc σ) c j).P fun y => ¬ IsUnit (P.cv (c j) - P.cv y)) +
            ind (P.acc σ c) * (fk P.Ls (P.acc σ) c j).E fun y => ind (off σ (Function.update c j y))) := by
          refine L.E_mono fun c => ?_
          by_cases ha : P.acc σ c
          · have e1 : ind (P.acc σ c) = 1 := by unfold ind; rw [if_pos ha]
            simp only [e1, one_mul]
            unfold Law.P
            simp_rw [← Law.E_add, ← marginal (fk P.Ls (P.acc σ) c)]
            rw [← Law.E_sum, ← (prodLaw (fk P.Ls (P.acc σ) c)).E_const
              (ind (T σ c) + ind (P.acc σ c ∧ P.z σ c ≠ t c)), ← Law.E_add]
            refine Law.E_mono _ fun x => ?_
            refine (ind_mono (pt σ c x ha)).trans ((ind_or_le _ _).trans
              (add_le_add (ind_or_le _ _) ((ind_exists_le _ _).trans
                (sum_le_sum fun j _ => ind_or_le _ _))))
          · have e1 : ind (P.acc σ c) = 0 := by unfold ind; rw [if_neg ha]
            simp only [e1, zero_mul, add_zero]
            exact add_nonneg (add_nonneg (ind_nn _) (ind_nn _)) (sum_nonneg fun _ _ => Law.P_nn _ _)
      _ ≤ L.P (T σ) + n0 σ + ∑ _j : J, (μ + n0 σ) := by
          rw [L.E_add, L.E_add, L.E_sum]
          refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
          rw [L.E_add]
          refine add_le_add (fork_nu P.Ls (P.acc σ) j (fun x y => ¬ IsUnit (P.cv x - P.cv y)) μ (hμ j)) ?_
          rw [fork_off P.Ls (P.acc σ) j (fun c => ind (off σ c))]
          refine L.E_mono fun c => ?_
          rw [← ind_and]
          exact ind_mono fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (not_not.2 h1)⟩
      _ = _ := by simp; ring
  have := P.LS.E_mono step
  rw [Law.E_add, Law.E_add, Law.E_mul, Law.E_const] at this
  have h2 := mul_le_mul_of_nonneg_right hn0 (show (0:ℝ) ≤ Fintype.card J + 1 by positivity)
  unfold err
  linarith

/-- slope_fourthRoot, if the middle has error e for every family outside the relation. -/
lemma slope_fourthRoot_all (μ δ e : ℝ) (hδ0 : 0 ≤ δ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ)
    (hδ : ∀ u u', P.IsSlope u → P.IsSlope u' → P.A u = P.A u' → u ≠ u' →
      P.LΩ.P (fun ω => P.φ ω u = P.φ ω u') ≤ δ)
    (he : ∀ ω w, ¬ P.Rel w → (P.LM ω).P
      (fun m => P.midOK (ω, m) ∧ ∀ j, P.Vv (ω, m) j = P.Ev (ω, m) (w j)) ≤ e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * √(√δ) + (Fintype.card J + 1) * P.adv := by
  choose t ht using P.table
  let L := prodLaw P.Ls
  let n0 : Ω × Mid → ℝ := fun σ => L.P fun c => P.acc σ c ∧ P.z σ c ≠ t c
  have hn0 : P.LS.E n0 ≤ P.adv := by
    simp only [n0]; unfold Law.P; rw [Law.E_comm]; exact L.E_mono ht
  let LE : J → Law ((J → C) × C) := fun j => bind L fun _ => P.Ls j
  let Cand : J → (J → C) × C → Finset N := fun j p =>
    ({P.slope (t p.1) (t (Function.update p.1 j p.2)) (p.1 j) p.2} : Finset N).filter
      fun u => P.IsSlope u ∧ P.A u = P.U j
  let pin : Ω → J → N := fun ω j => Pin (LE j) (Cand j) (P.φ ω) (P.F ω j)
  let ms : Ω → J → ℝ := fun ω j => miss (LE j) (Cand j) (P.φ ω) (P.F ω j) (pin ω j)
  have hms : ∀ j, P.LΩ.E (fun ω => √(ms ω j)) ≤ √(√δ) := fun j => by
    refine (P.LΩ.E_sqrt _ fun ω => Law.P_nn _ _).trans (Real.sqrt_le_sqrt ?_)
    have := column (LE j) (Cand j) P.LΩ (fun ω => P.φ ω) 1 δ (fun ω => P.F ω j)
      (fun c => (card_filter_le _ _).trans (by simp)) hδ0
      (fun c c' u hu u' hu' hne => hδ u u' (mem_filter.1 hu).2.1 (mem_filter.1 hu').2.1
        ((mem_filter.1 hu).2.2.trans (mem_filter.1 hu').2.2.symm) hne)
    rw [Nat.cast_one, one_mul] at this
    exact this
  let T : Ω × Mid → Prop := fun σ =>
    ¬ P.Rel (pin σ.1) ∧ P.midOK σ ∧ ∀ j, P.Vv σ j = P.Ev σ (pin σ.1 j)
  have hT : P.LS.E (fun σ => ind (T σ) + ∑ j, √(ms σ.1 j)) ≤ e + Fintype.card J * √(√δ) := by
    unfold LS; rw [bind_E]
    calc _ ≤ P.LΩ.E fun ω => e + ∑ j, √(ms ω j) := by
          refine Law.E_mono _ fun ω => ?_
          rw [Law.E_add]; simp only [Law.E_const]
          refine add_le_add ?_ le_rfl
          by_cases hr : P.Rel (pin ω)
          · refine le_trans ((P.LM ω).P_mono (q := fun _ => False) fun m h => h.1 hr) ?_
            unfold Law.P; rw [Law.E_const]; simpa [ind] using he0
          · exact le_trans ((P.LM ω).P_mono fun m h => h.2) (he ω _ hr)
      _ ≤ _ := by
          rw [Law.E_add, Law.E_const, Law.E_sum]
          have := sum_le_sum (s := univ) fun j _ => hms j
          simp only [sum_const, card_univ, nsmul_eq_mul] at this
          linarith
  let off : Ω × Mid → (J → C) → Prop := fun σ c => ¬ P.acc σ c ∨ P.z σ c ≠ t c
  let bad : Ω → J → (J → C) → C → Prop := fun ω j c y =>
    ∃ u ∈ Cand j (c, y), P.φ ω u = P.F ω j ∧ u ≠ pin ω j
  have pt : ∀ σ c x, P.acc σ c → ¬ P.Good (P.ext σ c x) →
      (T σ ∨ (P.acc σ c ∧ P.z σ c ≠ t c)) ∨
      ∃ j ∈ (univ : Finset J), (¬ IsUnit (P.cv (c j) - P.cv (x j)) ∨ off σ (Function.update c j (x j)))
        ∨ bad σ.1 j c (x j) := by
    intro σ c x ha hg
    by_contra hc
    simp only [off, not_or, not_exists, not_and, mem_univ, true_imp_iff, not_not, ne_eq] at hc
    obtain ⟨⟨hnT, h0⟩, hj'⟩ := hc
    have hj := fun j => (hj' j).1
    have h0 := h0 ha
    have hsl : ∀ j, P.A (P.ext σ c x j) = P.U j ∧ P.IsSlope (P.ext σ c x j) := fun j =>
      ⟨slope_lin P.cv P.A P.U0 P.U c j (x j) _ _ (hj j).1 ha.2.1 (hj j).2.1.2.1,
       _, _, _, _, ha.2.2.2.2, (hj j).2.1.2.2.2.2, (hj j).1, rfl⟩
    have hp : P.ext σ c x = pin σ.1 := by
      funext j
      by_contra hne
      refine (hj' j).2 ⟨P.ext σ c x j, mem_filter.2 ⟨mem_singleton.2 ?_, (hsl j).2, (hsl j).1⟩, ?_, hne⟩
      · simp only []; rw [← h0, ← (hj j).2.2]; rfl
      · exact slope_lin P.cv (P.φ σ.1) _ _ c j (x j) _ _ (hj j).1 ha.2.2.1 (hj j).2.1.2.2.1
    refine hnT ⟨fun hr => hg ⟨hp ▸ hr, hsl⟩, ha.1, fun j => ?_⟩
    rw [← hp]
    exact (slope_lin P.cv (P.Ev σ) _ _ c j (x j) _ _ (hj j).1 ha.2.2.2.1 (hj j).2.1.2.2.2.1).symm
  have step : ∀ σ, (L.E fun c => ind (P.acc σ c) *
        (prodLaw (fk P.Ls (P.acc σ) c)).P fun x => ¬ P.Good (P.ext σ c x))
      ≤ (ind (T σ) + ∑ j, √(ms σ.1 j)) + (n0 σ * (Fintype.card J + 1) + Fintype.card J * μ) := by
    intro σ
    calc _ ≤ L.E fun c => (ind (T σ) + ind (P.acc σ c ∧ P.z σ c ≠ t c)) +
          ∑ j, ((((fk P.Ls (P.acc σ) c j).P fun y => ¬ IsUnit (P.cv (c j) - P.cv y)) +
            ind (P.acc σ c) * (fk P.Ls (P.acc σ) c j).E fun y => ind (off σ (Function.update c j y)))
            + ind (P.acc σ c) * (fk P.Ls (P.acc σ) c j).P (bad σ.1 j c)) := by
          refine L.E_mono fun c => ?_
          by_cases ha : P.acc σ c
          · have e1 : ind (P.acc σ c) = 1 := by unfold ind; rw [if_pos ha]
            simp only [e1, one_mul]
            unfold Law.P
            simp_rw [← Law.E_add, ← marginal (fk P.Ls (P.acc σ) c)]
            rw [← Law.E_sum, ← (prodLaw (fk P.Ls (P.acc σ) c)).E_const
              (ind (T σ) + ind (P.acc σ c ∧ P.z σ c ≠ t c)), ← Law.E_add]
            refine Law.E_mono _ fun x => ?_
            refine (ind_mono (pt σ c x ha)).trans ((ind_or_le _ _).trans
              (add_le_add (ind_or_le _ _) ((ind_exists_le _ _).trans
                (sum_le_sum fun j _ => (ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl)))))
          · have e1 : ind (P.acc σ c) = 0 := by unfold ind; rw [if_neg ha]
            simp only [e1, zero_mul, add_zero]
            exact add_nonneg (add_nonneg (ind_nn _) (ind_nn _)) (sum_nonneg fun _ _ => Law.P_nn _ _)
      _ ≤ ind (T σ) + n0 σ + ∑ j : J, ((μ + n0 σ) + √(ms σ.1 j)) := by
          rw [L.E_add, L.E_add, L.E_sum, L.E_const]
          refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
          rw [L.E_add, L.E_add]
          refine add_le_add (add_le_add
            (fork_nu P.Ls (P.acc σ) j (fun x y => ¬ IsUnit (P.cv x - P.cv y)) μ (hμ j)) ?_) ?_
          · rw [fork_off P.Ls (P.acc σ) j (fun c => ind (off σ c))]
            refine L.E_mono fun c => ?_
            rw [← ind_and]
            exact ind_mono fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (not_not.2 h1)⟩
          · refine (fork_edge P.Ls (P.acc σ) j (bad σ.1 j)).trans (le_of_eq ?_)
            congr 1
            exact (bind_E L (fun _ => P.Ls j) (fun p => ind (bad σ.1 j p.1 p.2))).symm
      _ = _ := by rw [sum_add_distrib]; simp; ring
  have := P.LS.E_mono step
  rw [Law.E_add (f := fun σ => ind (T σ) + ∑ j, √(ms σ.1 j)), Law.E_add (f := fun σ => n0 σ * _),
    Law.E_mul, Law.E_const] at this
  have h2 := mul_le_mul_of_nonneg_right hn0 (show (0:ℝ) ≤ Fintype.card J + 1 by positivity)
  unfold err
  linarith

/-- The middle has error e: every family of slopes that opens the commitments and lies outside the
relation passes with probability at most e. -/
def MidErr (e : ℝ) : Prop := ∀ ω w, (∀ j, P.A (w j) = P.U j ∧ P.IsSlope (w j)) → ¬ P.Rel w →
  (P.LM ω).P (fun m => P.midOK (ω, m) ∧ ∀ j, P.Vv (ω, m) j = P.Ev (ω, m) (w j)) ≤ e

/-- the same protocol, with every family that is not such a family of slopes added to the relation -/
def relax : Proto R N Y S V J C Ω Mid :=
  { P with Rel := fun w => P.Rel w ∨ ¬ ∀ j, P.A (w j) = P.U j ∧ P.IsSlope (w j) }

lemma relax_err : P.relax.err = P.err := by
  have e : P.relax.Good = P.Good := funext fun w => propext
    ⟨fun ⟨h, h2⟩ => ⟨h.resolve_right (not_not.2 h2), h2⟩, fun ⟨h, h2⟩ => ⟨Or.inl h, h2⟩⟩
  unfold err; rw [e]; rfl

/-- Theorem 2 with k|C|√δ in place of k δ^(1/4). -/
theorem slope_bound (μ δ e : ℝ) (hδ0 : 0 ≤ δ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ)
    (hδ : ∀ u u', P.IsSlope u → P.IsSlope u' → P.A u = P.A u' → u ≠ u' →
      P.LΩ.P (fun ω => P.φ ω u = P.φ ω u') ≤ δ) (he : P.MidErr e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * (Fintype.card C * √δ)
      + (Fintype.card J + 1) * P.adv :=
  P.relax_err ▸ P.relax.slope_bound_all μ δ e hδ0 hμ hδ
    (fun ω w h => he ω w (not_not.1 (not_or.1 h).2) (not_or.1 h).1) he0

/-- **Theorem 2**, for one state of the prover after step 1. -/
theorem slope_fourthRoot (μ δ e : ℝ) (hδ0 : 0 ≤ δ)
    (hμ : ∀ j y, (P.Ls j).P (fun x => ¬ IsUnit (P.cv x - P.cv y)) ≤ μ)
    (hδ : ∀ u u', P.IsSlope u → P.IsSlope u' → P.A u = P.A u' → u ≠ u' →
      P.LΩ.P (fun ω => P.φ ω u = P.φ ω u') ≤ δ) (he : P.MidErr e) (he0 : 0 ≤ e) :
    P.err ≤ e + Fintype.card J * μ + Fintype.card J * √(√δ) + (Fintype.card J + 1) * P.adv :=
  P.relax_err ▸ P.relax.slope_fourthRoot_all μ δ e hδ0 hμ hδ
    (fun ω w h => he ω w (not_not.1 (not_or.1 h).2) (not_or.1 h).1) he0

/-- An honest prover, with columns s and mask s0, is accepted if its response is short. -/
theorem acc_honest (s0 : N) (s : J → N) (σ : Ω × Mid) (c : J → C) (hm : P.midOK σ)
    (hz : P.z σ c = s0 + ∑ i, P.cv (c i) • s i) (hs : P.short (P.z σ c))
    (hU : P.U0 = P.A s0 ∧ ∀ i, P.U i = P.A (s i))
    (hF : P.F0 σ = P.φ σ.1 s0 ∧ ∀ i, P.F σ.1 i = P.φ σ.1 (s i))
    (hV : P.V0 σ = P.Ev σ s0 ∧ ∀ i, P.Vv σ i = P.Ev σ (s i)) : P.acc σ c := by
  refine ⟨hm, ?_, ?_, ?_, hs⟩ <;> simp [hz, hU.1, hU.2, hF.1, hF.2, hV.1, hV.2]

/-- If the relation is empty, the extractor fails whenever the prover is accepted. -/
theorem err_empty (h : ∀ w, ¬ P.Rel w) : P.err = P.LS.E fun σ => (prodLaw P.Ls).P (P.acc σ) := by
  have : ∀ σ c, (prodLaw (fk P.Ls (P.acc σ) c)).P (fun x => ¬ P.Good (P.ext σ c x)) = 1 := fun σ c => by
    have e : ∀ x, ind (¬ P.Good (P.ext σ c x)) = 1 := fun x => if_pos fun g => h _ g.1
    simp only [Law.P, e, Law.E_const]
  simp only [err, this, mul_one]; rfl

/-- The reduction's term is the probability that a run is accepted and the accepted rerun with the same
challenge gives another response. -/
theorem adv_eq : P.adv = (prodLaw P.Ls).E fun c => P.LS.E fun σ =>
    ind (P.acc σ c) * (cond P.LS fun σ' => P.acc σ' c).P fun σ' => P.z σ c ≠ P.z σ' c := by
  refine congrArg _ (funext fun c => cond_congr P.LS (fun σ => P.acc σ c) _ _ fun σ σ' h h' => ?_)
  refine congrArg ind (propext ⟨fun s => sub_ne_zero.1 s.1, fun n => ⟨sub_ne_zero.2 n, ?_, ?_⟩⟩)
  · rw [map_sub, h.2.1, h'.2.1, sub_self]
  · exact P.short_sub _ _ h.2.2.2.2 h'.2.2.2.2

/-- If accepted responses to one challenge agree, the reduction's term vanishes. -/
theorem adv_zero (h : ∀ σ σ' c, P.acc σ c → P.acc σ' c → P.z σ c = P.z σ' c) : P.adv = 0 := by
  rw [adv_eq, ← (prodLaw P.Ls).E_const 0]
  refine congrArg _ (funext fun c => (cond_congr P.LS (fun σ => P.acc σ c) _ (fun _ _ => 0)
    fun σ σ' a b => if_neg (not_not.2 (h σ σ' c a b))).trans ?_)
  simp only [Law.E_const, mul_zero]

/-- Expected runs: at most k+1 for the extractor and 2 for the reduction, where a loop that reruns until an
event of probability p is charged 1/p. -/
theorem runs_ext (σ : Ω × Mid) : (prodLaw P.Ls).E (fun c => 1 + ∑ j, ind (P.acc σ c) *
    (1 / (P.Ls j).P fun y => P.acc σ (Function.update c j y))) ≤ Fintype.card J + 1 := by
  rw [Law.E_add, Law.E_const, Law.E_sum]
  have := sum_le_sum (s := univ) fun j _ => fork_runs P.Ls (P.acc σ) j
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  linarith
theorem runs_red (c : J → C) :
    P.LS.E (fun σ => 1 + ind (P.acc σ c) * (1 / P.LS.P fun σ' => P.acc σ' c)) ≤ 2 := by
  rw [Law.E_add, Law.E_const]; linarith [reruns P.LS fun σ => P.acc σ c]
end Proto

/-! ## Pins -/
open Polynomial in
lemma roots_le {K : Type*} [Field K] [Fintype K] {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    (univ.filter fun ζ : K => ∑ i : Fin n, ζ^(i:ℕ) * x i = 0).card ≤ n - 1 := by
  let p : K[X] := ∑ i : Fin n, monomial (i:ℕ) (x i)
  have hc : ∀ i : Fin n, p.coeff i = x i := fun i => by
    simp only [p, finset_sum_coeff, coeff_monomial]
    rw [sum_eq_single i (fun j _ hj => if_neg fun h => hj (Fin.ext h)) (by simp)]; simp
  have hp : p ≠ 0 := fun h => hx (funext fun i => by rw [← hc, h]; simp)
  have hd : p.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (by have := i.2; omega)
  refine le_trans (card_le_card (t := p.roots.toFinset) fun ζ hζ => ?_)
    ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))
  rw [Multiset.mem_toFinset, mem_roots hp, IsRoot, eval_finset_sum]
  simpa [mul_comm] using (mem_filter.1 hζ).2

/-- ζ uniform in a finite ring R, x nonzero in a slot K: Pr[Σ ζ^i x_i = 0] ≤ (n-1)/|K|. -/
theorem power_pin_bound {R K : Type*} [CommRing R] [Fintype R] [Field K] [Fintype K] (π : R →+* K)
    (hπ : Function.Surjective π) {n : ℕ} (x : Fin n → R) (hx : ∃ i, π (x i) ≠ 0) :
    (univ.filter fun ζ : R => ∑ i : Fin n, ζ^(i:ℕ) * x i = 0).card * Fintype.card K
      ≤ (n - 1) * Fintype.card R := by
  set Z := univ.filter fun ζ : K => ∑ i : Fin n, ζ^(i:ℕ) * π (x i) = 0
  have hZ : Z.card ≤ n - 1 := roots_le _ fun h => let ⟨i, hi⟩ := hx; hi (congrFun h i)
  set k := (univ.filter fun r : R => π r = 0).card
  have fib : ∀ a : K, (univ.filter fun r : R => π r = a).card = k := fun a => by
    obtain ⟨r0, rfl⟩ := hπ a
    refine card_bij (fun r _ => r - r0) (fun r hr => ?_) (fun _ _ _ _ h => sub_left_injective h)
      fun s hs => ⟨s + r0, ?_, by simp⟩
    · simp [(mem_filter.1 hr).2]
    · simp [(mem_filter.1 hs).2]
  have tot : Fintype.card R = Fintype.card K * k := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
    simp [fib]
  have sub : (univ.filter fun ζ : R => ∑ i : Fin n, ζ^(i:ℕ) * x i = 0).card ≤ Z.card * k := by
    rw [card_eq_sum_card_fiberwise (f := π) (t := Z)]
    · refine (sum_le_sum (g := fun _ => k) fun a _ => ?_).trans (by simp)
      rw [← fib a]; exact card_le_card fun r hr => by simp [(mem_filter.1 hr).2]
    · intro ζ hζ
      have := congrArg π (mem_filter.1 (mem_coe.1 hζ)).2
      simpa [Z, map_sum] using this
  rw [tot]
  calc _ ≤ (n-1) * k * Fintype.card K := by gcongr; exact sub.trans (by gcongr)
    _ = _ := by ring

/-- Few-slot pin, norm step: a nonzero x with norm < p^(v+1) lies in at most v primes of norm p. -/
theorem slot_pin_norm {O : Type*} [CommRing O] [IsDedekindDomain O] [Infinite O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (p v : ℕ) (hp : 1 ≤ p) (s : Finset (Ideal O)) (hmax : ∀ I ∈ s, I.IsMaximal)
    (hN : ∀ I ∈ s, Ideal.absNorm I = p) (x : O) (hx : x ≠ 0)
    (hb : (Algebra.norm ℤ x).natAbs < p^(v+1)) :
    (s.filter fun I => x ∈ I).card ≤ v := by
  set t := s.filter fun I => x ∈ I
  have h1 : ∏ I ∈ t, I ∣ Ideal.span {x} := by
    refine Finset.prod_dvd_of_coprime (s := fun I => I) (fun I hI I' hI' hne => ?_) fun I hI => ?_
    · have := hmax I (mem_filter.1 hI).1
      have := hmax I' (mem_filter.1 hI').1
      exact Ideal.isCoprime_of_isMaximal hne
    · exact Ideal.dvd_span_singleton.2 (mem_filter.1 hI).2
  have h2 := map_dvd Ideal.absNorm h1
  rw [map_prod, prod_congr rfl fun I hI => hN I (mem_filter.1 hI).1, prod_const,
    Ideal.absNorm_span_singleton] at h2
  have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hx)) h2
  by_contra hc
  exact absurd (h3.trans_lt hb) (not_lt.2 (Nat.pow_le_pow_right hp (not_le.1 hc)))

/-- Few-slot pin, coin step: independent ζ per slot, x nonzero on the slots in g:
    Pr[all slots vanish] ≤ ((n-1)/|K|)^|g|. -/
theorem slot_pin_coins {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I] {n : ℕ}
    (x : I → Fin n → K) (g : Finset I) (hg : ∀ s ∈ g, x s ≠ 0) :
    (univ.filter fun ζ : I → K => ∀ s, ∑ i : Fin n, ζ s^(i:ℕ) * x s i = 0).card * Fintype.card K ^ g.card
      ≤ (n - 1)^g.card * Fintype.card (I → K) := by
  have e : (univ.filter fun ζ : I → K => ∀ s, ∑ i : Fin n, ζ s^(i:ℕ) * x s i = 0) =
      Fintype.piFinset fun s => univ.filter fun a : K => ∑ i : Fin n, a^(i:ℕ) * x s i = 0 := by
    ext ζ; simp
  rw [e, Fintype.card_piFinset, ← prod_mul_prod_compl g, Fintype.card_fun,
    ← card_add_card_compl g, pow_add]
  have a := prod_le_pow_card g _ _ fun s hs => roots_le (x s) (hg s hs)
  have b := prod_le_pow_card gᶜ (fun s => (univ.filter fun a : K => ∑ i : Fin n, a^(i:ℕ) * x s i = 0).card)
    (Fintype.card K) fun s _ => card_le_univ _
  calc _ ≤ (n-1)^g.card * Fintype.card K ^ gᶜ.card * Fintype.card K ^ g.card := by gcongr
    _ = _ := by ring

end RadiusPins
#print axioms RadiusPins.gam_ge
#print axioms RadiusPins.column
#print axioms RadiusPins.onTable
#print axioms RadiusPins.Proto.slope_bound
#print axioms RadiusPins.Proto.runs_ext
#print axioms RadiusPins.Proto.runs_red
#print axioms RadiusPins.power_pin_bound
#print axioms RadiusPins.slot_pin_norm
#print axioms RadiusPins.slot_pin_coins
#print axioms RadiusPins.Proto.slope_fourthRoot
#print axioms RadiusPins.Proto.acc_honest
#print axioms RadiusPins.Proto.err_empty
#print axioms RadiusPins.Proto.adv_eq
#print axioms RadiusPins.Proto.adv_zero
