import HashSignerSecurity.QuantumAgreement
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

def Ev (q : Qry t) : Prop := q.isEval = true
theorem ncor_ev {q : Qry t} {a θ u} (e : Ev q) (h : ¬ cor θ u) : ¬ cor ((q, a) :: θ) u := fun k =>
  ((cor_cons _ _ _ _).1 k).elim (fun k => by simp [k, Ev, Qry.isEval] at e) h
theorem ngone_ev {ω : Oq t Q} {q : Qry t} {a θ u} (e : Ev q) (h : ¬ gone A ω θ u) :
    ¬ gone A ω ((q, a) :: θ) u := fun k =>
  k.elim (ncor_ev e fun z => h (.inl z)) fun k => h (.inr (by rwa [lstR, stp_ev _ _ _ _ e] at k))
variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
noncomputable def fam1 : Fam (ans1 (Q := Q) A mk) Ev (fun ω => bad1 ω.1)
    fun _ q => if ∃ s, q = .b11 s then crd t.U * (1 / crd t.Seed) else 0 where
  W := t.Seed
  ι := t.U
  l u := (lSeed u).fst _
  hid _ θ u := ¬ cor θ u
  tgt _ q _ v := q = .b11 v
  hS _ _ _ h := h
  ha _ _ _ _ := ncor_tail
  he _ _ _ _ _ := ncor_ev
  hb ω q a θ u v h := agree1 A mk ω (update ω.1.seed u v) ω.1.k1 ω.1.k2 ω.1.R (fun u' k => by simp [ne_of_cor h k]) (fun _ _ _ _ => rfl)
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this

noncomputable def fam2 : Fam (ans1 (Q := Q) A mk) Ev (fun ω => bad2 ω.1)
    fun _ q => if ∃ s, q = .b9 s then crd t.U * (1 / crd t.K) else 0 where
  W := t.K
  ι := t.U
  l u := (lKa u).fst _
  hid _ θ u := ¬ cor θ u
  tgt _ q _ v := q = .b9 v
  hS _ _ _ h := h
  ha _ _ _ _ := ncor_tail
  he _ _ _ _ _ := ncor_ev
  hb ω q a θ u v h := agree1 A mk ω ω.1.seed (update ω.1.k1 u v) ω.1.k2 ω.1.R (fun u' k => by simp [ne_of_cor h k]) (fun _ _ _ _ => rfl)
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this

noncomputable def fam3 : Fam (ans1 (Q := Q) A mk) Ev (fun ω => bad3 ω.1)
    fun _ q => if ∃ s, q = .b12 s then crd t.U * (1 / crd t.K) else 0 where
  W := t.K
  ι := t.U
  l u := (lKb u).fst _
  hid _ θ u := ¬ cor θ u
  tgt _ q _ v := q = .b12 v
  hS _ _ _ h := h
  ha _ _ _ _ := ncor_tail
  he _ _ _ _ _ := ncor_ev
  hb ω q a θ u v h := agree1 A mk ω ω.1.seed ω.1.k1 (update ω.1.k2 u v) ω.1.R (fun u' k => by simp [ne_of_cor h k]) (fun _ _ _ _ => rfl)
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ id _ _ (by positivity) (fun _ v h => ⟨v, h.2⟩)
      (fun _ _ _ _ _ _ e => e) fun i v h => pr_uniq v fun x hx => by
        have := hx.2.symm.trans h.2; injection this

noncomputable def fam4 : Fam (ans1 (Q := Q) A mk) Ev (fun ω => bad4 ω.1)
    fun _ q => if ∃ s, q = .ev8 s then crd t.O * (1 / crd t.R) else 0 where
  W := t.R
  ι := t.U × t.O × t.M
  l i := (lR i).fst _
  hid _ θ i := ¬ cor θ i.1 ∧ ¬ asked θ (.sign i.1 i.2.2)
  tgt ω q i v := Injective ω.1.p ∧ ∃ c, q = .ev8 (ω.1.p i.1, (v, c), i.2.2)
  hS _ _ _ h := h
  ha _ _ _ _ h := ⟨ncor_tail h.1, nask_tail h.2⟩
  he _ q _ _ _ e h := ⟨ncor_ev e h.1, fun k => ((asked_cons _ _ _).1 k).elim
    (fun k => by have k : q = _ := k; simp [k, Ev, Qry.isEval] at e) h.2⟩
  hb ω q a θ i v h := agree1 A mk ω ω.1.seed ω.1.k1 ω.1.k2 ((lR i).set ω.1 v).R
    (fun u' k => by simp [lR, ne_of_cor h.1 k]) (fun u o m k => by
      have := upd2 ω.1.R i.1 u i.2 (o, m) v fun e => h.2 ((asked_cons _ _ _).2 (by rw [← e.1, ← e.2]; exact k))
      convert this using 1
      simp only [lR]; congr!)
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ (fun i : t.U × t.O × t.M => i.2.1) _ _ (by positivity)
      (fun _ v ⟨_, _, _, h⟩ => ⟨_, h⟩)
      (fun i i' _ _ ⟨_, hi, _, h⟩ ⟨_, _, _, h'⟩ e => by
        have := h.symm.trans h'
        simp only [Qry.ev8.injEq, Prod.mk.injEq] at this
        exact Prod.ext (hi this.1) (Prod.ext e this.2.2))
      fun i v ⟨_, _, _, h⟩ => pr_uniq v fun x ⟨_, _, _, h'⟩ => by
        have := h'.symm.trans h
        simp only [Qry.ev8.injEq, Prod.mk.injEq] at this
        exact this.2.1.1
noncomputable def fam5 (hm : MkInj A mk) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val) :
    Fam (ans2 (Q := Q) A mk) Ev (s5 A mk)
    fun ω q => if PHid A ω.1 q then crd Unit * (1 / crd t.Val) else 0 where
  W := t.Out
  ι := t.U × t.Ad
  l i := (lV i).fst _
  hid ω θ i := ¬ gone A ω θ i.1 ∧ hidc A ω.1 i.1 (.inl i.2)
  tgt ω q i v := Injective ω.1.p ∧ ∃ T, A.kids T = [.inl i.2] ∧ q = .evH (ω.1.p i.1, T, mk T [A.tr v])
  hS _ _ _ h := h
  ha _ _ _ _ h := ⟨fun k => h.1 (gone_up A _ (List.suffix_cons _ _) k), h.2⟩
  he _ _ _ _ _ e h := ⟨ngone_ev A e h.1, h.2⟩
  hb ω q a θ i v h := agree2 A mk ω ω.1.S ((lV i).set ω.1 v).V (a := a)
    (fun u k => by
      have : u ≠ i.1 := fun e => h.1 (e ▸ k)
      simp [lV, this]) (setV A v h.2) (fun _ _ _ => rfl)
  hc ω _ i v h := ⟨h.1, by
    have := hidc_congr A (ω := ω.1) (ω' := (lV i).set ω.1 v) rfl (setV A v h.2)
    show hidc A ((lV i).set ω.1 v) _ _
    rw [this]; exact h.2⟩
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ (fun _ => ()) _ _ (by positivity)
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
        simpa using hm _ _ _ (by simp [k]) (by simp [k]) this) (ht (A.tr v))
noncomputable def fam6 (hm : MkInj A mk) : Fam (ans2 (Q := Q) A mk) Ev (s6 A mk)
    fun ω q => if PSec A ω.1 q then crd Unit * (1 / crd t.Val) else 0 where
  W := t.Val
  ι := t.U × t.Sec
  l i := (lS i).fst _
  hid ω θ i := ¬ gone A ω θ i.1 ∧ hidc A ω.1 i.1 (.inr i.2)
  tgt ω q i v := Injective ω.1.p ∧ ∃ T, A.kids T = [.inr i.2] ∧ q = .evH (ω.1.p i.1, T, mk T [v])
  hS _ _ _ h := h
  ha _ _ _ _ h := ⟨fun k => h.1 (gone_up A _ (List.suffix_cons _ _) k), h.2⟩
  he _ _ _ _ _ e h := ⟨ngone_ev A e h.1, h.2⟩
  hb ω q a θ i v h := agree2 A mk ω ((lS i).set ω.1 v).S ω.1.V (a := a)
    (fun u k => by
      have : u ≠ i.1 := fun e => h.1 (e ▸ k)
      simp [lS, this]) (fun _ _ _ => rfl)
    (fun u s k => upd2 _ _ _ _ _ _ fun e => k (by rw [e.1, e.2]; exact h.2))
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ (fun _ => ()) _ _ (by positivity)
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
        simpa using hm _ _ _ (by simp [k]) (by simp [k]) this
noncomputable def fam7 (δ : ℝ) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) :
    Fam (ans2 (Q := Q) A mk) Ev (s7 A)
    fun ω q => if ∃ x, q = .evH x then crd Unit * (if PHid A ω.1 q ∨ PSec A ω.1 q then 1 / crd t.Val
      else max (max (1 / crd t.Val) δ) (crd t.U / crd t.Out)) else 0 where
  W := t.Out
  ι := t.P × t.Ad × t.Msg
  l x := (lH x).fst _
  hid _ _ _ := True
  tgt ω q x v := q = .evH x ∧ Injective ω.1.p ∧ v ∈ YH A ω.1 x
  hS _ _ _ h := h
  ha _ _ _ _ h := h
  he _ _ _ _ _ _ h := h
  hb ω q a θ i v h := by cases q <;> rfl
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ (fun _ => ()) _ _ (by split_ifs <;> positivity)
      (fun _ v h => ⟨_, h.2.1⟩)
      (fun i i' _ _ h h' e => by have := h.2.1.symm.trans h'.2.1; injection this)
      fun x v ⟨_, hq, hi, h⟩ => by
        split_ifs with k
        · have : ∃ u c, ω.1.p u = x.1 ∧ c ∈ A.kids x.2.1 ∧ A.hid (ω.1.V u) c := by
            rcases k with ⟨u, T, M, c, a, b, d⟩ | ⟨u, T, M, c, a, b, d⟩ <;>
            · have := hq.symm.trans a
              injection this with this
              subst this
              exact ⟨u, _, rfl, by simp [b], d⟩
          obtain ⟨u, c, a, b, d⟩ := this
          refine le_trans (pr_mono ?_) (ht (A.tr (ω.1.V u x.2.1)))
          rintro o ⟨-, -, -, ⟨e, -⟩ | ⟨-, u', e, -, f⟩⟩
          · exact absurd d (A.top_open _ _ (e ▸ b))
          · rw [hi (e.trans a.symm)] at f
            exact (A.hit_edge _ _ _ _ b d).1 f
        · rcases h with ⟨e, -⟩ | ⟨e, u, a, -⟩
          · refine le_trans ?_ (le_max_right _ _)
            refine le_trans (pr_mono (F := fun o => ∃ u, o = ω.1.V u A.top) ?_) ((pr_exists _).trans ?_)
            · rintro o ⟨-, -, -, ⟨-, f⟩ | ⟨f, -⟩⟩
              · exact f
              · exact absurd e f
            · simp [pr_eq, div_eq_mul_inv]
          · refine le_trans (pr_mono ?_) ((hδ (ω.1.V u) _ e).trans (le_max_left _ _))
            rintro o ⟨-, -, -, ⟨f, -⟩ | ⟨-, u', f, -, g⟩⟩
            · exact absurd f e
            · rwa [hi (f.trans a.symm)] at g
noncomputable def fam8 : Fam (ans2 (Q := Q) A mk) Ev (s8 A)
    fun ω q => if ∃ x, q = .ev8 x then crd Unit * (pr A.zero * ⨆ u, A.cov (ω.1.L u)) else 0 where
  W := t.Zs × t.Dig
  ι := PtKeys t
  l x := (lH8 x).fst _
  hid _ _ _ := True
  tgt ω q x v := q = .ev8 x ∧ Injective ω.1.p ∧ v ∈ Y8 A ω.1 x
  hS _ _ _ h := h
  ha _ _ _ _ h := h
  he _ _ _ _ _ _ h := h
  hb ω q a θ i v h := by cases q <;> rfl
  hc _ _ _ _ h := h
  hd _ _ _ _ _ h := h
  hw ω θ q := sum_supp _ (fun _ => ()) _ _ (mul_nonneg (pr_nonneg _) (Real.iSup_nonneg fun _ => pr_nonneg _))
      (fun _ v h => ⟨_, h.2.1⟩)
      (fun i i' _ _ h h' e => by have := h.2.1.symm.trans h'.2.1; injection this)
      fun x v ⟨_, hq, hi, _, u, a, _⟩ => by
        refine le_trans (pr_mono ?_) ((pr_prod _ _).le.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun u => A.cov (ω.1.L u)) (Set.finite_range _).bddAbove u) (pr_nonneg _)))
        rintro o ⟨-, -, -, z, u', f, g⟩
        rw [hi (f.trans a.symm)] at g
        exact ⟨z, g⟩
def _root_.HashSigs.Fam.w {Ω Q A : Type} {ans : Ω → List (Q × A) → Q → A} {ev S wt} (_ : Fam ans ev S wt) := wt
theorem eps1_nonneg : 0 ≤ eps1 t := le_trans (by positivity) (le_max_left _ _)
theorem eps2_nonneg (δ) (L : (u : t.U) → Fin (Q u) → t.Dig) : 0 ≤ eps2 A δ L :=
  le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
theorem wsum1 (ω : Oq t Q) (q) : (fam1 A mk).w ω q + ((fam2 A mk).w ω q + ((fam3 A mk).w ω q +
    (fam4 A mk).w ω q)) ≤ if Ev q then eps1 t else 0 := by
  have a1 : crd t.O / crd t.R ≤ eps1 t := le_max_left _ _
  have a2 : crd t.U / crd t.Seed ≤ eps1 t := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : crd t.U / crd t.K ≤ eps1 t := (le_max_right _ _).trans (le_max_right _ _)
  have a0 : 0 ≤ eps1 t := eps1_nonneg
  simp only [Fam.w, mul_one_div]
  cases q <;> simp only [Ev, Qry.isEval, reduceCtorEq, exists_false, if_false, if_true, false_and,
      exists_apply_eq_apply', zero_add, add_zero, Bool.false_eq_true] <;> linarith
theorem wsum2 (δ hm ht hδ) (ω : Oq t Q) (q) : (fam5 A mk hm ht).w ω q + ((fam6 A mk hm).w ω q +
    ((fam7 A mk δ ht hδ).w ω q + (fam8 A mk).w ω q)) ≤ if Ev q then eps2 A δ ω.1.L else 0 := by
  have c1 : 2 / crd t.Val ≤ eps2 A δ ω.1.L := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : max δ (crd t.U / crd t.Out) ≤ eps2 A δ ω.1.L := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : (pr A.zero * ⨆ u, A.cov (ω.1.L u)) ≤ eps2 A δ ω.1.L := le_max_right _ _
  have c4 : 0 ≤ 1 / crd t.Val := by positivity
  have c5 : 2 / crd t.Val = 1 / crd t.Val + 1 / crd t.Val := by ring
  have c6 : max (max (1 / crd t.Val) δ) (crd t.U / crd t.Out) ≤ eps2 A δ ω.1.L := by
    rw [max_assoc]; exact max_le (by linarith) c2
  have ex : ¬ (PHid A ω.1 q ∧ PSec A ω.1 q) := by
    rintro ⟨⟨_, _, _, _, a, b, -⟩, ⟨_, _, _, _, c, d, -⟩⟩
    have := a.symm.trans c
    simp only [Qry.evH.injEq, Prod.mk.injEq] at this
    rw [this.2.1, d] at b; simp at b
  have u1 : crd Unit = 1 := by simp [crd]
  simp only [Fam.w, u1, one_mul]
  cases q with
  | evH x =>
    by_cases p5 : PHid A ω.1 (.evH x) <;> by_cases p6 : PSec A ω.1 (.evH x) <;>
      simp only [Ev, p5, p6, Qry.isEval, reduceCtorEq, exists_false, if_false, if_true, or_true, true_or, or_false,
        exists_apply_eq_apply', zero_add, add_zero] <;> first | exact (ex ⟨‹_›, ‹_›⟩).elim | linarith
  | _ =>
    simp only [Ev, PHid, PSec, Qry.isEval, reduceCtorEq, exists_false, if_false, if_true, false_and,
      exists_apply_eq_apply', zero_add, add_zero, Bool.false_eq_true] <;> linarith
end HashSigs.OracleWorlds
