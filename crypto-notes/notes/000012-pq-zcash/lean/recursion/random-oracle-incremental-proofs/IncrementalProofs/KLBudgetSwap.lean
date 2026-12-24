import IncrementalProofs.FiniteKL
/-! The KL budget and the swap of O for a fresh G on a revealed tree. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law Real
variable {W R A B : Type} [Fintype W] [Fintype R] [Fintype A] [Fintype B] (μ : Law W)

theorem Law.sum_push (f : W → B) (F : B → ℝ) :
    ∑ w, μ.w w * F (f w) = ∑ b, μ.pr (fun w => f w = b) * F b := by
  simp only [pr, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (f w)] <;> simp +contextual [eq_comm]
theorem Law.sum_pr (f : W → B) : ∑ b, μ.pr (fun w => f w = b) = 1 := by
  simpa [μ.one] using (μ.sum_push f fun _ => 1).symm
theorem Law.pr_pos {p : W → Prop} {w : W} (h : 0 < μ.w w) (hp : p w) : 0 < μ.pr p :=
  h.trans_le (le_trans (by simp [hp]) (Finset.single_le_sum (f := fun w => if p w then μ.w w else 0)
    (fun w _ => by split_ifs <;> simp [μ.nn]) (Finset.mem_univ w)))
theorem Law.exists_of_pos {p : W → Prop} (h : 0 < μ.pr p) : ∃ w, 0 < μ.w w ∧ p w := by
  by_contra hn
  refine h.ne' (Finset.sum_eq_zero fun w _ => ?_)
  split_ifs with e
  · exact (μ.nn w).antisymm' (not_lt.1 fun h => hn ⟨w, h, e⟩)
  · rfl

/-- mean over r of KL(X | r ‖ u r) -/
noncomputable def mKL (r : W → R) (X : W → A) (u : R → A → ℝ) : ℝ :=
  klb (fun z : R × A => μ.pr fun w => (r w, X w) = z) (fun z => μ.pr (fun w => r w = z.1) * u z.1 z.2)
theorem mKL_eq (r : W → R) (X : W → A) (u : R → A → ℝ) : mKL μ r X u = ∑ w, μ.w w * logb 2
    (μ.pr (fun w' => (r w', X w') = (r w, X w)) / (μ.pr (fun w' => r w' = r w) * u (r w) (X w))) :=
  (μ.sum_push (fun w => (r w, X w)) fun z => logb 2
    (μ.pr (fun w' => (r w', X w') = z) / (μ.pr (fun w' => r w' = z.1) * u z.1 z.2))).symm
variable {r : W → R} {X : W → A} {u : R → A → ℝ}
theorem mKL_ac (up : ∀ w, 0 < u (r w) (X w)) (z : R × A) (h : 0 < μ.pr fun w => (r w, X w) = z) :
    0 < μ.pr (fun w => r w = z.1) * u z.1 z.2 := by
  obtain ⟨w, hw, rfl⟩ := μ.exists_of_pos h
  exact mul_pos (μ.pr_pos hw rfl) (up w)
theorem ref_one (u1 : ∀ ρ, ∑ a, u ρ a = 1) : ∑ z : R × A, μ.pr (fun w => r w = z.1) * u z.1 z.2 = 1 := by
  rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, u1, mul_one]; exact μ.sum_pr r
theorem mKL_nonneg (u0 : ∀ ρ a, 0 ≤ u ρ a) (u1 : ∀ ρ, ∑ a, u ρ a = 1) (up : ∀ w, 0 < u (r w) (X w)) :
    0 ≤ mKL μ r X u :=
  gibbs (fun _ => μ.pr_nonneg _) (fun _ => mul_nonneg (μ.pr_nonneg _) (u0 _ _)) (mKL_ac μ up)
    (by rw [ref_one μ u1, μ.sum_pr])
theorem sum_congr_pos {f g : W → ℝ} (h : ∀ w, 0 < μ.w w → f w ≤ g w) :
    ∑ w, μ.w w * f w ≤ ∑ w, μ.w w * g w := Finset.sum_le_sum fun w _ => by
  rcases (μ.nn w).eq_or_lt with e | e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (h w e) e.le

theorem sum_eq_pos {f g : W → ℝ} (h : ∀ w, 0 < μ.w w → f w = g w) :
    ∑ w, μ.w w * f w = ∑ w, μ.w w * g w :=
  le_antisymm (sum_congr_pos μ fun w hw => (h w hw).le) (sum_congr_pos μ fun w hw => (h w hw).ge)
theorem mKL_pinsker (u0 : ∀ ρ a, 0 ≤ u ρ a) (u1 : ∀ ρ, ∑ a, u ρ a = 1) (up : ∀ w, 0 < u (r w) (X w))
    {η : ℝ} (hη : 0 < η) (h : mKL μ r X u * log 2 ≤ 2 * η ^ 2) (φ : R × A → ℝ) (h0 : ∀ z, 0 ≤ φ z)
    (h1 : ∀ z, φ z ≤ 1) :
    |∑ w, μ.w w * φ (r w, X w) - ∑ w, μ.w w * ∑ a, u (r w) a * φ (r w, a)| ≤ η := by
  have := pinsker (fun _ => μ.pr_nonneg _) (fun _ => mul_nonneg (μ.pr_nonneg _) (u0 _ _))
    (mKL_ac μ up) (μ.sum_pr _) (ref_one μ u1) hη h φ h0 h1
  rw [← μ.sum_push _ φ, Fintype.sum_prod_type] at this
  rw [μ.sum_push r fun ρ => ∑ a, u ρ a * φ (ρ, a)]
  simpa only [mul_assoc, Finset.mul_sum] using this

variable {D Ω α : Type} [Fintype D] [Fintype Ω] [Nonempty Ω]
/-- what is revealed: r, which holds a table (tab, val) of true pairs of O -/
structure Rev (O : W → D → Ω) (R : Type) where
  r : W → R
  tab : R → Finset D
  val : R → D → Ω
  ok : ∀ w, ∀ x ∈ tab (r w), val (r w) x = O w x
/-- the pairs a computation asks -/
noncomputable def Loc.view (T : Loc D Ω α) (O : D → Ω) : D → Option Ω :=
  fun x => if x ∈ T.pts O then some (O x) else none
theorem Loc.view_eq (T : Loc D Ω α) (O O' : D → Ω) : T.view O' = T.view O ↔ ∀ x ∈ T.pts O, O' x = O x := by
  constructor
  · intro e x hx
    have := congrFun e x
    unfold view at this; rw [if_pos hx] at this; split_ifs at this; simpa using this
  · intro e; funext x; unfold view
    rw [(T.loc O O' fun x hx => (e x hx).symm).2]; split_ifs with hx
    · rw [e x hx]
    · rfl
def Loc.whole (D Ω : Type) [Fintype D] : Loc D Ω Unit := ⟨fun _ => (), fun _ => Finset.univ, fun _ _ _ => ⟨rfl, rfl⟩⟩

namespace Rev
variable {O : W → D → Ω} (s : Rev O R)
/-- law of the pairs asked by T under tab > G -/
noncomputable def ref (T : R → Loc D Ω α) (ρ : R) (a : D → Option Ω) : ℝ :=
  (RO D Ω).pr fun G => (T ρ).view (ovr (s.tab ρ) (s.val ρ) G) = a
/-- mean KL from uniform of the new answers of the revealed tree T -/
noncomputable def kl (T : R → Loc D Ω α) : ℝ := mKL μ s.r (fun w => (T (s.r w)).view (O w)) (s.ref T)
/-- E Φ: the tree that asks every point -/
noncomputable def Phi : ℝ := s.kl μ fun _ => Loc.whole D Ω
theorem ref_eq (T : R → Loc D Ω α) (w : W) : s.ref T (s.r w) ((T (s.r w)).view (O w))
    = 1 / (Fintype.card Ω : ℝ) ^ ((T (s.r w)).pts (O w) \ s.tab (s.r w)).card := by
  rw [← tw_unif _ _ le_rfl (O w)]
  refine pr_congr _ fun G => ?_
  rw [Loc.view_eq]
  refine ⟨fun e x hx => ?_, fun e x hx => ?_⟩
  · have := Finset.mem_sdiff.1 hx
    rw [← e x this.1, ovr_out this.2]; rfl
  · by_cases h : x ∈ s.tab (s.r w)
    · rw [ovr_in h, s.ok w x h]
    · rw [ovr_out h]; exact e x (Finset.mem_sdiff.2 ⟨hx, h⟩)
theorem ref_pos (T : R → Loc D Ω α) (w : W) : 0 < s.ref T (s.r w) ((T (s.r w)).view (O w)) := by
  have : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [ref_eq]; positivity
theorem kl_nonneg (T : R → Loc D Ω α) : 0 ≤ s.kl μ T :=
  mKL_nonneg μ (fun _ _ => pr_nonneg _ _) (fun _ => sum_pr _ _) (s.ref_pos T)

def reveal (y : W → B) : Rev O (R × B) := ⟨fun w => (s.r w, y w), fun z => s.tab z.1, fun z => s.val z.1, s.ok⟩
noncomputable def run (T : R → Loc D Ω α) : Rev O (R × (D → Option Ω)) where
  r w := (s.r w, (T (s.r w)).view (O w))
  tab z := s.tab z.1 ∪ Finset.univ.filter fun x => (z.2 x).isSome
  val z x := (z.2 x).getD (s.val z.1 x)
  ok w x hx := by
    unfold Loc.view at hx ⊢
    by_cases h : x ∈ (T (s.r w)).pts (O w)
    · simp [h]
    · simp only [h, if_false, Option.getD_none]; exact s.ok w x (by simpa [h] using hx)
theorem whole_eq (o o' : D → Ω) : (Loc.whole D Ω).view o' = (Loc.whole D Ω).view o ↔ o' = o := by
  rw [Loc.view_eq]; exact ⟨fun e => funext fun x => e x (Finset.mem_univ x), fun e _ _ => by rw [e]⟩
theorem Phi_eq : s.Phi μ = ∑ w, μ.w w * logb 2 (μ.pr (fun w' => s.r w' = s.r w ∧ O w' = O w) /
    (μ.pr (fun w' => s.r w' = s.r w) * (1 / (Fintype.card Ω : ℝ) ^ (Finset.univ \ s.tab (s.r w)).card))) := by
  rw [Phi, kl, mKL_eq]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [s.ref_eq (fun _ => Loc.whole D Ω) w]; simp only [Prod.mk.injEq, whole_eq]; rfl

/-- KL budget: y independent of O given the past -/
theorem Phi_indep (y : W → B) (h : ∀ ρ b o, μ.pr (fun w => (s.r w, y w) = (ρ, b) ∧ O w = o) *
      μ.pr (fun w => s.r w = ρ) = μ.pr (fun w => (s.r w, y w) = (ρ, b)) * μ.pr (fun w => s.r w = ρ ∧ O w = o)) :
    (s.reveal y).Phi μ = s.Phi μ := by
  have key : ∀ w, 0 < μ.w w → ∀ c : ℝ, μ.pr (fun w' => (s.r w', y w') = (s.r w, y w) ∧ O w' = O w) /
      (μ.pr (fun w' => (s.r w', y w') = (s.r w, y w)) * c) =
      μ.pr (fun w' => s.r w' = s.r w ∧ O w' = O w) / (μ.pr (fun w' => s.r w' = s.r w) * c) := by
    intro w hw c
    rw [← div_div, ← div_div]; congr 1
    rw [div_eq_div_iff (μ.pr_pos hw (by rfl)).ne' (μ.pr_pos hw (by rfl)).ne', h, mul_comm]
  rw [Phi_eq, Phi_eq]
  exact le_antisymm (sum_congr_pos μ fun w hw => (congrArg _ (key w hw _)).le)
    (sum_congr_pos μ fun w hw => (congrArg _ (key w hw _)).ge)

/-- KL budget: a proof takes at most 2^(p+1) values -/
theorem Phi_proof [Nonempty B] (y : W → B) {p : ℕ} (hB : Fintype.card B ≤ 2 ^ (p+1)) :
    (s.reveal y).Phi μ ≤ s.Phi μ + (p + 1) := by
  have b0 : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have o0 : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have g := mKL_nonneg μ (r := s.r) (X := y) (u := fun _ _ => 1 / Fintype.card B)
    (fun _ _ => by positivity) (fun _ => by simp) fun _ => by positivity
  have hl : logb 2 (Fintype.card B) ≤ p + 1 := by
    rw [logb_le_iff_le_rpow (by norm_num) b0]; exact_mod_cast hB
  rw [mKL_eq] at g
  refine (le_add_of_nonneg_right g).trans ?_
  rw [Phi_eq, Phi_eq, ← one_mul ((p:ℝ) + 1), ← μ.one, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, μ.one]
  simp only [← mul_add]
  refine sum_congr_pos μ fun w hw => ?_
  have a1 := μ.pr_pos (p := fun w' => (s.r w', y w') = (s.r w, y w) ∧ O w' = O w) hw ⟨rfl, rfl⟩
  have a2 := μ.pr_pos (p := fun w' => (s.r w', y w') = (s.r w, y w)) hw rfl
  have a3 := μ.pr_pos (p := fun w' => s.r w' = s.r w) hw rfl
  have a4 := μ.pr_mono (p := fun w' => (s.r w', y w') = (s.r w, y w) ∧ O w' = O w)
    (q := fun w' => s.r w' = s.r w ∧ O w' = O w) fun _ e => ⟨(Prod.mk.inj e.1).1, e.2⟩
  have a5 := logb_le_logb_of_le (b := 2) (by norm_num) a1 a4
  have a6 := a1.trans_le a4
  simp only [reveal]
  rw [logb_div a1.ne' (by positivity), logb_div a2.ne' (by positivity), logb_div a6.ne' (by positivity),
    logb_mul a2.ne' (by positivity), logb_mul a3.ne' (by positivity), logb_mul a3.ne' (by positivity),
    one_div (Fintype.card B : ℝ), logb_inv]
  linarith

/-- KL budget: running the revealed tree T lowers Φ by its KL -/
theorem Phi_run (T : R → Loc D Ω α) : (s.run T).Phi μ = s.Phi μ - s.kl μ T := by
  have o0 : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [Phi_eq, Phi_eq, kl, mKL_eq, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine sum_eq_pos μ fun w hw => ?_
  have a1 := μ.pr_pos (p := fun w' => s.r w' = s.r w ∧ O w' = O w) hw ⟨rfl, rfl⟩
  have a2 := μ.pr_pos (p := fun w' => (s.run T).r w' = (s.run T).r w) hw rfl
  have a3 := μ.pr_pos (p := fun w' => s.r w' = s.r w) hw rfl
  have e1 : μ.pr (fun w' => (s.run T).r w' = (s.run T).r w ∧ O w' = O w)
      = μ.pr (fun w' => s.r w' = s.r w ∧ O w' = O w) := pr_congr _ fun w' =>
    ⟨fun e => ⟨(Prod.mk.inj e.1).1, e.2⟩, fun e => ⟨by simp only [run, e.1, e.2], e.2⟩⟩
  have e2 : (Finset.univ \ s.tab (s.r w)).card = (Finset.univ \ (s.run T).tab ((s.run T).r w)).card
      + ((T (s.r w)).pts (O w) \ s.tab (s.r w)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp [run, Loc.view]; tauto
    · rw [Finset.disjoint_left]; intro x; simp [run, Loc.view]; tauto
  rw [e1, ref_eq, e2, ← logb_div (by positivity) (by exact (div_pos a2 (by positivity)).ne')]
  congr 1
  change _ = _ / (μ.pr (fun w' => (s.run T).r w' = (s.run T).r w) / _)
  rw [pow_add]; field_simp

/-- at the start (nothing revealed, O uniform) Φ = 0 -/
theorem Phi_start (hO : Push μ (RO D Ω) O) :
    (⟨fun _ => (), fun _ => ∅, fun _ => Classical.arbitrary _, by simp⟩ : Rev O Unit).Phi μ = 0 := by
  rw [Phi_eq]
  refine Finset.sum_eq_zero fun w _ => ?_
  have := (hO _).trans (tw_unif _ Finset.univ le_rfl (O w))
  have one : μ.pr (fun _ => True) = 1 := by simpa [pr] using μ.one
  have o0 : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [true_and, Finset.sdiff_empty, one, one_mul]
  rw [μ.pr_congr (q := fun w' => ∀ x ∈ Finset.univ, id (O w') x = O w x) fun w' => by simp [funext_iff],
    this, div_self (by positivity)]
  simp

/-- Pinsker and Jensen: on a revealed tree, O and tab > G differ by at most η -/
theorem swap (T : R → Loc D Ω α) {η : ℝ} (hη : 0 < η) (h : s.kl μ T * log 2 ≤ 2 * η ^ 2)
    (E : R → α → Prop) :
    |μ.pr (fun w => E (s.r w) ((T (s.r w)).run (O w))) - (μ.prod (RO D Ω)).pr (fun z =>
      E (s.r z.1) ((T (s.r z.1)).run (ovr (s.tab (s.r z.1)) (s.val (s.r z.1)) z.2)))| ≤ η := by
  let φ : R × (D → Option Ω) → ℝ := fun z =>
    if ∃ o, (T z.1).view o = z.2 ∧ E z.1 ((T z.1).run o) then 1 else 0
  have hφ : ∀ ρ o, φ (ρ, (T ρ).view o) = if E ρ ((T ρ).run o) then 1 else 0 := fun ρ o => by
    refine if_congr ⟨fun ⟨o', e, he⟩ => ?_, fun e => ⟨o, rfl, e⟩⟩ rfl rfl
    rwa [← ((T ρ).loc o o' fun x hx => (((T ρ).view_eq _ _).1 e x hx).symm).1]
  convert mKL_pinsker μ (u := s.ref T) (fun _ _ => pr_nonneg _ _) (fun _ => sum_pr _ _) (s.ref_pos T) hη h φ
    (fun _ => by simp only [φ]; split_ifs <;> norm_num) (fun _ => by simp only [φ]; split_ifs <;> norm_num)
    using 3
  · simp only [hφ, pr, mul_ite, mul_one, mul_zero]
  · rw [pr_prod]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [ref]
    generalize s.r w = ρ
    rw [← (RO D Ω).sum_push (fun G => (T ρ).view (ovr (s.tab ρ) (s.val ρ) G)) fun a => φ (ρ, a)]
    simp only [hφ, pr, mul_ite, mul_one, mul_zero]

/-- a fresh coin c chooses what is done next -/
def mix {C : Type} [Fintype C] {R : C → Type} (s : ∀ c, Rev O (R c)) :
    Rev (fun z : C × W => O z.2) (Σ c, R c) :=
  ⟨fun z => ⟨z.1, (s z.1).r z.2⟩, fun z => (s z.1).tab z.2, fun z => (s z.1).val z.2,
    fun z => (s z.1).ok z.2⟩
theorem Phi_mix {C : Type} [Fintype C] {R : C → Type} [∀ c, Fintype (R c)] (β : Law C)
    (s : ∀ c, Rev O (R c)) : (mix s).Phi (β.prod μ) = ∑ c, β.w c * (s c).Phi μ := by
  rw [Phi_eq, Fintype.sum_prod_type]
  simp only [Phi_eq]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => (Finset.sum_congr rfl fun w _ =>
    mul_assoc (β.w c) (μ.w w) _).trans (Finset.mul_sum _ _ _).symm) (sum_eq_pos β fun c hc => ?_)
  refine Finset.sum_congr rfl fun w _ => ?_
  have key : ∀ q : W → Prop, (β.prod μ).pr (fun z => (mix s).r z = (mix s).r (c, w) ∧ q z.2)
      = β.w c * μ.pr (fun w' => (s c).r w' = (s c).r w ∧ q w') := fun q => by
    rw [pr_prod, Finset.sum_eq_single c]
    · simp [mix]
    · intro c' _ h
      rw [μ.pr_false, mul_zero]
      exact fun _ e => h (congrArg Sigma.fst e.1)
    · simp
  have k2 := key fun _ => True
  simp only [and_true] at k2
  rw [key fun w' => O w' = O w, k2, mul_assoc, mul_div_mul_left _ _ hc.ne']; rfl
end Rev

#print axioms Rev.kl_nonneg
#print axioms Rev.Phi_indep
#print axioms Rev.Phi_proof
#print axioms Rev.Phi_run
#print axioms Rev.Phi_start
#print axioms Rev.swap
#print axioms Rev.Phi_mix
end IncrementalProofs
