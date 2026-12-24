import HashSignerSecurity.GameAgreement
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem sum_supp {ι κ W : Type} [Fintype ι] [Fintype κ] [Fintype W] (F : ι → W → Prop) (g : ι → κ)
    (b : ℝ) (P : Prop) {dP : Decidable P} (h0 : 0 ≤ b) (hP : ∀ i v, F i v → P)
    (hi : ∀ i i' v v', F i v → F i' v' → g i = g i' → i = i')
    (hb : ∀ i v, F i v → pr (F i) ≤ b) : ∑ i, pr (F i) ≤ if P then crd κ * b else 0 := by
  split_ifs with k
  · rw [← sum_filter_of_ne (p := fun i => ∃ v, F i v)
      (fun i _ h => by by_contra z; exact h (pr_false (not_exists.1 z)))]
    refine (sum_le_card_nsmul _ _ b fun i hi => ?_).trans ?_
    · obtain ⟨v, hv⟩ := (mem_filter.1 hi).2; exact hb i v hv
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : (univ.filter fun i => ∃ v, F i v).card ≤ (univ : Finset κ).card :=
        card_le_card_of_injOn g (fun _ _ => mem_univ _) fun a ha b hb e => by
          obtain ⟨v, hv⟩ := (mem_filter.1 ha).2
          obtain ⟨v', hv'⟩ := (mem_filter.1 hb).2
          exact hi _ _ _ _ hv hv' e
      exact_mod_cast this
  · exact le_of_eq (sum_eq_zero fun i _ => pr_false fun v h => k (hP i v h))
theorem pr_prod {α β : Type} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) : pr (fun x : α × β => E x.1 ∧ F x.2) = pr E * pr F := by
  unfold pr; rw [expect_mul_expect, ← univ_product_univ, expect_product]
  exact expect_congr rfl fun a _ => expect_congr rfl fun b _ => by by_cases x : E a <;> by_cases y : F b <;> simp [x, y]
theorem pr_uniq {W : Type} [Fintype W] {F : W → Prop} (v : W) (h : ∀ x, F x → x = v) :
    pr F ≤ 1 / crd W := (pr_mono h).trans (pr_eq v).le

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
variable (adv : Hist t → Qry t) (j : ℕ)
/-- Chance of an event at step j of the ideal run, and mean of a weight. -/
noncomputable def At (b : Om t Q → Hist t → Qry t → Prop) : ℝ :=
  pr fun ω => b ω (run adv (ideal A mk ω) j) (adv (run adv (ideal A mk ω) j))
noncomputable def Mn (w : Om t Q → Qry t → ℝ) : ℝ := 𝔼 ω, w ω (adv (run adv (ideal A mk ω) j))

theorem hid' {W ι : Type} [Fintype W] [Nonempty W] [Fintype ι] (l : ι → Lens (Om t Q) W)
    (hid : Om t Q → Hist t → ι → Prop) (tgt : Om t Q → Qry t → ι → W → Prop) (wt : Om t Q → Qry t → ℝ)
    (ha : ∀ ω e θ i, hid ω (e :: θ) i → hid ω θ i)
    (hb : ∀ ω q a θ i v, hid ω ((q, a) :: θ) i → ideal A mk ((l i).set ω v) θ q = ideal A mk ω θ q)
    (hc : ∀ ω θ i v, hid ω θ i → hid ((l i).set ω v) θ i)
    (hd : ∀ ω q i v x, tgt ω q i x → tgt ((l i).set ω v) q i x)
    (hw : ∀ ω θ q, ∑ i, pr (fun v => hid ω θ i ∧ tgt ω q i v) ≤ wt ω q) (j : ℕ) :
    At A mk adv j (fun ω θ q => ∃ i, hid ω θ i ∧ tgt ω q i ((l i).get ω)) ≤ Mn A mk adv j wt :=
  hidden adv (ideal A mk) l hid tgt wt ha hb hc hd hw j
theorem b1 : At A mk adv j (bad1 (Q := Q)) ≤ Mn A mk adv j
    fun (_ : Om t Q) q => if ∃ s, q = .b11 s then crd t.U * (1 / crd t.Seed) else 0 :=
  hid' A mk adv lSeed (fun _ θ u => ¬ cor θ u) (fun _ q _ v => q = .b11 v) _
    (fun _ _ _ _ => ncor_tail) (fun _ _ _ _ _ v h => (ag1 A v h).ideal A mk) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this) j
theorem b2 : At A mk adv j (bad2 (Q := Q)) ≤ Mn A mk adv j
    fun (_ : Om t Q) q => if ∃ s, q = .b9 s then crd t.U * (1 / crd t.K) else 0 :=
  hid' A mk adv lKa (fun _ θ u => ¬ cor θ u) (fun _ q _ v => q = .b9 v) _
    (fun _ _ _ _ => ncor_tail) (fun _ _ _ _ _ v h => (ag2 A v h).ideal A mk) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this) j
theorem b3 : At A mk adv j (bad3 (Q := Q)) ≤ Mn A mk adv j
    fun (_ : Om t Q) q => if ∃ s, q = .b12 s then crd t.U * (1 / crd t.K) else 0 :=
  hid' A mk adv lKb (fun _ θ u => ¬ cor θ u) (fun _ q _ v => q = .b12 v) _
    (fun _ _ _ _ => ncor_tail) (fun _ _ _ _ _ v h => (ag3 A v h).ideal A mk) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this) j
theorem nask_tail {α β : Type} {e : α × β} {θ q} (h : ¬ asked (e :: θ) q) : ¬ asked θ q :=
  fun k => h ((asked_cons _ _ _).2 (Or.inr k))
theorem b4 : At A mk adv j (bad4 (Q := Q)) ≤ Mn A mk adv j
    fun (_ : Om t Q) q => if ∃ s, q = .ev8 s then crd t.O * (1 / crd t.R) else 0 :=
  hid' A mk adv lR (fun _ θ i => ¬ cor θ i.1 ∧ ¬ asked θ (.sign i.1 i.2.2))
    (fun ω q i v => Injective ω.p ∧ ∃ c, q = .ev8 (ω.p i.1, (v, c), i.2.2)) _
    (fun _ _ _ _ h => ⟨ncor_tail h.1, nask_tail h.2⟩)
    (fun _ _ _ _ _ v h => (ag4 A v h.1 h.2).ideal A mk) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ (fun i => i.2.1) _ _ (by positivity)
      (fun _ v ⟨_, _, _, h⟩ => ⟨_, h⟩)
      (fun i i' _ _ ⟨_, hi, _, h⟩ ⟨_, _, _, h'⟩ e => by
        have := h.symm.trans h'
        simp only [Qry.ev8.injEq, Prod.mk.injEq] at this
        exact Prod.ext (hi this.1) (Prod.ext e this.2.2))
      fun i v ⟨_, _, _, h⟩ => pr_uniq v fun x ⟨_, _, _, h'⟩ => by
        have := h'.symm.trans h
        simp only [Qry.ev8.injEq, Prod.mk.injEq] at this
        exact this.2.1.1) j

def PHid (ω : Om t Q) (q : Qry t) : Prop :=
  ∃ u T M T', q = .evH (ω.p u, T, M) ∧ A.kids T = [.inl T'] ∧ A.hid (ω.V u) (.inl T')
def PSec (ω : Om t Q) (q : Qry t) : Prop :=
  ∃ u T M s, q = .evH (ω.p u, T, M) ∧ A.kids T = [.inr s] ∧ A.hid (ω.V u) (.inr s)
def MkInj : Prop := ∀ T (M M' : List t.Val), M.length = (A.kids T).length →
  M'.length = (A.kids T).length → mk T M = mk T M' → M = M'

theorem b5 (hm : MkInj A mk) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val) :
    At A mk adv j (bad5 (Q := Q) A mk) ≤ Mn A mk adv j
    fun (ω : Om t Q) q => if PHid A ω q then crd Unit * (1 / crd t.Val) else 0 :=
  hid' A mk adv lV (fun ω θ i => ¬ cor θ i.1 ∧ hidc A ω i.1 (.inl i.2))
    (fun ω q i v => Injective ω.p ∧ ∃ T, A.kids T = [.inl i.2] ∧ q = .evH (ω.p i.1, T, mk T [A.tr v])) _
    (fun _ _ _ _ h => ⟨ncor_tail h.1, h.2⟩)
    (fun _ _ _ _ _ v h => (ag5 A v h.1 h.2).ideal A mk)
    (fun ω _ i v h => ⟨h.1, by rw [hidc_congr A (ω := ω) (ω' := (lV i).set ω v) rfl (setV A v h.2)]; exact h.2⟩)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ (fun _ => ()) _ _ (by positivity)
      (fun _ v ⟨g, _, _, k, h⟩ => ⟨_, _, _, _, h, k, g.2.1⟩)
      (fun i i' _ _ ⟨_, hi, _, k, h⟩ ⟨_, _, _, k', h'⟩ e => by
        have := h.symm.trans h'
        simp only [Qry.evH.injEq, Prod.mk.injEq] at this
        rw [this.2.1, k'] at k
        exact Prod.ext (hi this.1) (by simpa using k.symm))
      fun i v ⟨_, _, T, k, h⟩ => le_trans (pr_mono fun x ⟨_, _, _, _, h'⟩ => by
        have := h'.symm.trans h
        simp only [Qry.evH.injEq, Prod.mk.injEq] at this
        obtain ⟨-, rfl, this⟩ := this
        simpa using hm _ _ _ (by simp [k]) (by simp [k]) this) (ht (A.tr v))) j
theorem b6 (hm : MkInj A mk) :
    At A mk adv j (bad6 (Q := Q) A mk) ≤ Mn A mk adv j
    fun (ω : Om t Q) q => if PSec A ω q then crd Unit * (1 / crd t.Val) else 0 :=
  hid' A mk adv lS (fun ω θ i => ¬ cor θ i.1 ∧ hidc A ω i.1 (.inr i.2))
    (fun ω q i v => Injective ω.p ∧ ∃ T, A.kids T = [.inr i.2] ∧ q = .evH (ω.p i.1, T, mk T [v])) _
    (fun _ _ _ _ h => ⟨ncor_tail h.1, h.2⟩)
    (fun _ _ _ _ _ v h => (ag6 A v h.1 h.2).ideal A mk)
    (fun ω _ i v h => h)
    (fun _ _ _ _ _ h => h) (fun ω θ q => sum_supp _ (fun _ => ()) _ _ (by positivity)
      (fun _ v ⟨g, _, _, k, h⟩ => ⟨_, _, _, _, h, k, g.2.1⟩)
      (fun i i' _ _ ⟨_, hi, _, k, h⟩ ⟨_, _, _, k', h'⟩ e => by
        have := h.symm.trans h'
        simp only [Qry.evH.injEq, Prod.mk.injEq] at this
        rw [this.2.1, k'] at k
        exact Prod.ext (hi this.1) (by simpa using k.symm))
      fun i v ⟨_, _, T, k, h⟩ => pr_uniq v fun x ⟨_, _, _, _, h'⟩ => by
        have := h'.symm.trans h
        simp only [Qry.evH.injEq, Prod.mk.injEq] at this
        obtain ⟨-, rfl, this⟩ := this
        simpa using hm _ _ _ (by simp [k]) (by simp [k]) this) j

theorem b7 (δ : ℝ) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) :
    At A mk adv j (bad7 (Q := Q) A) ≤ Mn A mk adv j
    fun (ω : Om t Q) q => if ∃ x, q = .evH x then crd Unit * (if PHid A ω q ∨ PSec A ω q then 1 / crd t.Val
      else max (max (1 / crd t.Val) δ) (crd t.U / crd t.Out)) else 0 :=
  hid' A mk adv lH (fun ω θ x => ¬ asked θ (.evH x))
    (fun ω q x v => q = .evH x ∧ Injective ω.p ∧ ((x.2.1 = A.top ∧ ∃ u, v = ω.V u A.top) ∨
      (x.2.1 ≠ A.top ∧ ∃ u, ω.p u = x.1 ∧ A.hit (ω.V u) x.2.1 v))) _
    (fun _ _ _ _ h => nask_tail h) (fun _ _ _ _ _ v h => (ag7 A v h).ideal A mk)
    (fun ω _ i v h => h) (fun _ _ _ _ _ h => h)
    (fun ω θ q => sum_supp _ (fun _ => ()) _ _ (by split_ifs <;> positivity)
      (fun _ v h => ⟨_, h.2.1⟩)
      (fun i i' _ _ h h' e => by have := h.2.1.symm.trans h'.2.1; injection this)
      fun x v ⟨_, hq, hi, h⟩ => by
        split_ifs with k
        · have : ∃ u c, ω.p u = x.1 ∧ c ∈ A.kids x.2.1 ∧ A.hid (ω.V u) c := by
            rcases k with ⟨u, T, M, c, a, b, d⟩ | ⟨u, T, M, c, a, b, d⟩ <;>
            · have := hq.symm.trans a
              injection this with this
              subst this
              exact ⟨u, _, rfl, by simp [b], d⟩
          obtain ⟨u, c, a, b, d⟩ := this
          refine le_trans (pr_mono ?_) (ht (A.tr (ω.V u x.2.1)))
          rintro o ⟨-, -, -, ⟨e, -⟩ | ⟨-, u', e, f⟩⟩
          · exact absurd d (A.top_open _ _ (e ▸ b))
          · rw [hi (e.trans a.symm)] at f
            exact (A.hit_edge _ _ _ _ b d).1 f
        · rcases h with ⟨e, -⟩ | ⟨e, u, a, -⟩
          · refine le_trans ?_ (le_max_right _ _)
            refine le_trans (pr_mono (F := fun o => ∃ u, o = ω.V u A.top) ?_) ((pr_exists _).trans ?_)
            · rintro o ⟨-, -, -, ⟨-, f⟩ | ⟨f, -⟩⟩
              · exact f
              · exact absurd e f
            · simp [pr_eq, div_eq_mul_inv]
          · refine le_trans (pr_mono ?_) ((hδ (ω.V u) _ e).trans (le_max_left _ _))
            rintro o ⟨-, -, -, ⟨f, -⟩ | ⟨-, u', f, g⟩⟩
            · exact absurd f e
            · rwa [hi (f.trans a.symm)] at g) j
theorem b8 : At A mk adv j (bad8 (Q := Q) A) ≤ Mn A mk adv j
    fun (ω : Om t Q) q => if ∃ x, q = .ev8 x then crd Unit * (pr A.zero * ⨆ u, A.cov (ω.L u)) else 0 :=
  hid' A mk adv lH8 (fun ω θ x => ¬ asked θ (.ev8 x) ∧ ∀ u, ω.p u = x.1 → ¬ cor θ u ∧ ¬ asked θ (.sign u x.2.2))
    (fun ω q x v => q = .ev8 x ∧ Injective ω.p ∧ A.zero v.1 ∧ ∃ u, ω.p u = x.1 ∧ ∀ s ∈ A.sel v.2, covd A ω u s) _
    (fun _ _ _ _ h => ⟨nask_tail h.1, fun u k => ⟨ncor_tail (h.2 u k).1, nask_tail (h.2 u k).2⟩⟩)
    (fun _ _ _ _ _ v h => (ag8 A v h.1 h.2).ideal A mk)
    (fun ω _ i v h => h) (fun _ _ _ _ _ h => h)
    (fun ω θ q => sum_supp _ (fun _ => ()) _ _ (mul_nonneg (pr_nonneg _) (Real.iSup_nonneg fun _ => pr_nonneg _))
      (fun _ v h => ⟨_, h.2.1⟩)
      (fun i i' _ _ h h' e => by have := h.2.1.symm.trans h'.2.1; injection this)
      fun x v ⟨_, hq, hi, _, u, a, _⟩ => by
        refine le_trans (pr_mono ?_) ((pr_prod _ _).le.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun u => A.cov (ω.L u)) (Set.finite_range _).bddAbove u) (pr_nonneg _)))
        rintro o ⟨-, -, -, z, u', f, g⟩
        rw [hi (f.trans a.symm)] at g
        exact ⟨z, g⟩) j
end HashSigs.OracleWorlds
