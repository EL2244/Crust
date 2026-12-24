import LowerBounds.Joint.Proof.Order

/-! # Pairwise correlations: conditional means over the coins of the edges -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Pairs

open LowerBounds.Joint.Var

section CE
variable {ε : Type*} [Fintype ε] [DecidableEq ε] {U : ε → Type*} [∀ e, Fintype (U e)]

def pc (F : Finset ε) (u v : ∀ e, U e) : ∀ e, U e := fun e => if e ∈ F then u e else v e

theorem pc_insert (a : ε) (s : Finset ε) (u v : ∀ e, U e) :
    pc (insert a s) u v = Function.update (pc s u v) a (u a) := by
  funext e
  by_cases h : e = a
  · subst h; simp [pc]
  · simp [pc, h]

theorem dep_of_update {β : Type*} (F : Finset ε) (f : (∀ e, U e) → β)
    (h : ∀ e ∉ F, ∀ u a, f (Function.update u e a) = f u) :
    ∀ u u', (∀ e ∈ F, u e = u' e) → f u = f u' := by
  intro u u' huu
  have : ∀ s : Finset ε, (∀ e ∈ s, e ∉ F) → f (pc s u' u) = f u := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; congr 1
    | insert a s ha ih =>
      intro hs
      rw [pc_insert, h a (hs a (mem_insert_self _ _))]
      exact ih fun e he => hs e (mem_insert_of_mem he)
  rw [← this Fᶜ (by simp)]
  congr 1; funext e
  by_cases he : e ∈ F
  · simp [pc, he, huu e he]
  · simp [pc, he]

def Dep (F : Finset ε) (f : (∀ e, U e) → ℝ) : Prop := ∀ u u', (∀ e ∈ F, u e = u' e) → f u = f u'

theorem Dep.mono {F G : Finset ε} {f : (∀ e, U e) → ℝ} (h : Dep F f) (hFG : F ⊆ G) : Dep G f :=
  fun u u' e => h u u' fun x hx => e x (hFG hx)

theorem dep_univ (f : (∀ e, U e) → ℝ) : Dep univ f :=
  fun u u' e => by congr 1; funext x; exact e x (mem_univ x)

def cE (w : ∀ e, U e → ℝ) (F : Finset ε) : ((∀ e, U e) → ℝ) →ₗ[ℝ] ((∀ e, U e) → ℝ) where
  toFun f u := ∑ v, pw w v * f (pc F u v)
  map_add' f g := by funext u; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by funext u; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem cE_apply (w : ∀ e, U e → ℝ) (F f u) : cE w F f u = ∑ v, pw w v * f (pc F u v) := rfl

theorem cE_adj (w : ∀ e, U e → ℝ) (F : Finset ε) (f g) : form w (cE w F f) g = form w f (cE w F g) := by
  simp only [form_apply, cE_apply, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  let σ : (∀ e, U e) × (∀ e, U e) → (∀ e, U e) × (∀ e, U e) := fun p => (pc F p.1 p.2, pc F p.2 p.1)
  have hpc : ∀ u v : ∀ e, U e, pc F (pc F u v) (pc F v u) = u := by
    intro u v; funext e; by_cases he : e ∈ F <;> simp [pc, he]
  have hσ : Function.Involutive σ := by rintro ⟨u, v⟩; simp [σ, hpc]
  simp only [Finset.univ_product_univ]
  refine Fintype.sum_equiv hσ.toPerm _ _ ?_
  rintro ⟨u, v⟩
  simp only [Function.Involutive.coe_toPerm, σ, hpc]
  have : pw w (pc F u v) * pw w (pc F v u) = pw w u * pw w v := by
    unfold pw
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ F <;> simp [pc, he, mul_comm]
  linear_combination (-(f (pc F u v) * g u)) * this

variable {w : ∀ e, U e → ℝ}

theorem cE_inter {G : Finset ε} {f} (hf : Dep G f) (F : Finset ε) : cE w F f = cE w (F ∩ G) f := by
  funext u
  simp only [cE_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hf (pc F u v) (pc (F ∩ G) u v) fun e he => by simp [pc, he]]

theorem cE_self (hw : IsDist w) {G : Finset ε} {f} (hf : Dep G f) : cE w G f = f := by
  funext u
  have : ∀ v, f (pc G u v) = f u := fun v => hf _ _ fun e he => by simp [pc, he]
  simp [cE_apply, this, ← Finset.sum_mul, pw_sum hw]

theorem dep_cE (F : Finset ε) (f) : Dep F (cE w F f) := by
  intro u u' h
  simp only [cE_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 2; funext e
  by_cases he : e ∈ F
  · simp [pc, he, h e he]
  · simp [pc, he]

theorem cE_empty (f u) : cE w ∅ f u = form w f (fun _ => 1) := by
  simp only [cE_apply, form_apply, mul_one]
  rfl

theorem cE_empty_cE (hw : IsDist w) (F : Finset ε) (f) : cE w ∅ (cE w F f) = cE w ∅ f := by
  funext u
  rw [cE_empty, cE_empty, cE_adj, cE_self hw (G := F) (fun _ _ _ => rfl)]

theorem orth (hw : IsDist w) {F G : Finset ε} {f g} (hf : Dep F f) (hg : Dep G g)
    (h0 : cE w (G ∩ F) f = 0) : form w f g = 0 := by
  rw [← cE_self hw hg, ← cE_adj, cE_inter hf, h0]; simp

def c1 (w : ∀ e, U e → ℝ) (e : ε) : ((∀ e, U e) → ℝ) →ₗ[ℝ] ((∀ e, U e) → ℝ) := cE w {e} - cE w ∅

def hi (w : ∀ e, U e → ℝ) : ((∀ e, U e) → ℝ) →ₗ[ℝ] ((∀ e, U e) → ℝ) :=
  LinearMap.id - cE w ∅ - ∑ e, c1 w e

theorem c1_apply (e f) : c1 w e f = cE w {e} f - cE w ∅ f := rfl
theorem hi_apply (f) : hi w f = f - cE w ∅ f - ∑ e, c1 w e f := by
  simp [hi, LinearMap.sum_apply]

theorem e0_c1 (hw : IsDist w) (e f) : cE w ∅ (c1 w e f) = 0 := by
  simp [c1_apply, map_sub, cE_empty_cE hw]

theorem dep_c1 (e f) : Dep {e} (c1 w e f) := fun u u' h => by
  simp only [c1_apply, Pi.sub_apply]
  rw [dep_cE {e} f u u' h, dep_cE ∅ f u u' (by simp)]

theorem c1_of_dep {F : Finset ε} {f} (hf : Dep F f) {e : ε} (he : e ∉ F) : c1 w e f = 0 := by
  rw [c1_apply, cE_inter hf {e}, Finset.singleton_inter_of_notMem he, sub_self]

theorem e0_hi (hw : IsDist w) (f) : cE w ∅ (hi w f) = 0 := by
  simp [hi_apply, map_sub, map_sum, cE_empty_cE hw, e0_c1 hw]

theorem e1_hi (hw : IsDist w) (e f) : cE w {e} (hi w f) = 0 := by
  rw [hi_apply, map_sub, map_sub, map_sum, Finset.sum_eq_single e]
  · rw [cE_self hw (dep_c1 e f), cE_self hw ((dep_cE ∅ f).mono (empty_subset _)), c1_apply]; simp
  · intro b _ hb
    rw [cE_inter (dep_c1 b f), Finset.singleton_inter_of_notMem (by simpa using hb.symm), e0_c1 hw]
  · simp

theorem dep_hi {F : Finset ε} {f} (hf : Dep F f) : Dep F (hi w f) := fun u u' h => by
  simp only [hi_apply, Pi.sub_apply, Finset.sum_apply]
  rw [hf u u' h, dep_cE ∅ f u u' (by simp)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ F
  · exact dep_c1 e f u u' (by simpa using h e he)
  · simp [c1_of_dep hf he]

theorem hi_single (hw : IsDist w) {e : ε} {f} (hf : Dep {e} f) : hi w f = 0 := by
  rw [hi_apply, Finset.sum_eq_single e, c1_apply, cE_self hw hf]
  · simp
  · intro b _ hb; exact c1_of_dep hf (by simpa using hb)
  · simp

theorem hi_const (hw : IsDist w) {f} (hf : Dep ∅ f) : hi w f = 0 := by
  rw [hi_apply, Finset.sum_eq_zero fun e _ => c1_of_dep hf (by simp), cE_self hw hf]; simp

theorem norm_sum {α : Type*} [DecidableEq α] (s : Finset α) (v : α → (∀ e, U e) → ℝ)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → form w (v a) (v b) = 0) :
    form w (∑ a ∈ s, v a) (∑ a ∈ s, v a) = ∑ a ∈ s, form w (v a) (v a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single a]
  · intro b hb hba; exact h b hb a ha hba
  · intro h'; exact absurd ha h'

theorem norm_split (hw : IsDist w) (d : ℝ) (η : (∀ e, U e) → ℝ) (h0 : cE w ∅ η = 0)
    (h1 : ∀ e, cE w {e} η = 0) (f : (∀ e, U e) → ℝ) (F : Finset ε) :
    ∑ u, pw w u * (d + η u + ∑ e ∈ F, c1 w e f u) ^ 2 =
      d ^ 2 + form w η η + ∑ e ∈ F, form w (c1 w e f) (c1 w e f) := by
  have P := proj_avg hw
  let k : (∀ e, U e) → ℝ := fun _ => d
  have hk : Dep ∅ k := fun _ _ _ => rfl
  let s := ∑ e ∈ F, c1 w e f
  have a1 : form w η k = 0 := orth hw (dep_univ η) hk (by simpa using h0)
  have a2 : form w s k = 0 := orth hw (dep_univ s) hk (by simp [s, map_sum, e0_c1 hw])
  have a3 : form w η s = 0 := by
    simp only [s, map_sum]
    exact Finset.sum_eq_zero fun e _ => orth hw (dep_univ η) (dep_c1 e f) (by simpa using h1 e)
  have a4 : form w s s = ∑ e ∈ F, form w (c1 w e f) (c1 w e f) :=
    norm_sum F _ fun a _ b _ hab => orth hw (dep_c1 a f) (dep_c1 b f) (by
      rw [Finset.singleton_inter_of_notMem (by simpa using hab.symm), e0_c1 hw])
  have a5 : form w k k = d ^ 2 := by simp [form_sq, k, ← Finset.sum_mul, pw_sum hw]
  have : ∑ u, pw w u * (d + η u + ∑ e ∈ F, c1 w e f u) ^ 2 = form w (k + η + s) (k + η + s) := by
    rw [form_sq]; simp [k, s, Finset.sum_apply]
  rw [this]
  simp only [map_add, LinearMap.add_apply]
  rw [P.symm k η, P.symm k s, P.symm s η, a1, a2, a3, a4, a5]; ring

theorem product_dist (hw : IsDist w) {R : Type*} (m m' : ∀ e, U e → R)
    (h : ∀ e (φ : R → ℝ), ∑ a, w e a * φ (m e a) = ∑ a, w e a * φ (m' e a)) (φ : (ε → R) → ℝ) :
    ∑ v, pw w v * φ (fun e => m e (v e)) = ∑ v, pw w v * φ (fun e => m' e (v e)) := by
  have P := proj_avg hw
  let G : Finset ε → (∀ e, U e) → ℝ := fun s v => φ (fun e => if e ∈ s then m' e (v e) else m e (v e))
  have one : ∀ e f, form w (avg w e f) (fun _ => 1) = form w f (fun _ => 1) := fun e f => by
    rw [P.adj, avg_of_indep hw e _ (fun _ _ => rfl)]
  have : ∀ s, form w (G s) (fun _ => 1) = form w (G ∅) (fun _ => 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [← ih, ← one a (G (insert a s)), ← one a (G s)]
      congr 2; funext v
      simp only [avg_apply, G]
      have := h a (fun r => φ (Function.update (fun e => if e ∈ s then m' e (v e) else m e (v e)) a r))
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (this.symm.trans (Finset.sum_congr rfl fun x _ => ?_))
      · congr 2; funext e
        by_cases he : e = a
        · subst he; simp
        · simp [he]
      · congr 2; funext e
        by_cases he : e = a
        · subst he; simp [ha]
        · simp [he]
  have := this univ
  simp only [form_apply, G, mul_one, mem_univ, if_true, notMem_empty, if_false] at this
  exact this.symm

theorem additive (Z : (∀ e, U e) → ℝ)
    (h : ∀ e e', e ≠ e' → ∀ u a a', Z u - Z (Function.update u e a) - Z (Function.update u e' a') +
      Z (Function.update (Function.update u e' a') e a) = 0) :
    (∀ e a b u u', Z (Function.update u e a) - Z (Function.update u e b) =
      Z (Function.update u' e a) - Z (Function.update u' e b)) ∧
    ∀ u0 u, Z u = Z u0 + ∑ e, (Z (Function.update u0 e (u e)) - Z u0) := by
  have h1 : ∀ e a b u u', Z (Function.update u e a) - Z (Function.update u e b) =
      Z (Function.update u' e a) - Z (Function.update u' e b) := by
    intro e a b u u'
    refine dep_of_update ∅ (fun u => Z (Function.update u e a) - Z (Function.update u e b)) ?_ u u' (by simp)
    intro e' _ u a'
    by_cases he : e' = e
    · subst he; simp
    · have i1 := h e e' (Ne.symm he) u a a'
      have i2 := h e e' (Ne.symm he) u b a'
      linarith
  refine ⟨h1, fun u0 u => ?_⟩
  have : ∀ s : Finset ε, Z (pc s u u0) = Z u0 + ∑ e ∈ s, (Z (Function.update u0 e (u e)) - Z u0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp; congr 1
    | insert a s ha ih =>
      rw [pc_insert, Finset.sum_insert ha]
      have := h1 a (u a) (u0 a) (pc s u u0) u0
      have e1 : Function.update (pc s u u0) a (u0 a) = pc s u u0 := by
        rw [Function.update_eq_self_iff]; simp [pc, ha]
      rw [e1, Function.update_eq_self] at this
      linarith
  have := this univ
  rwa [show pc univ u u0 = u from by funext e; simp [pc]] at this

end CE

end LowerBounds.Joint.Pairs
