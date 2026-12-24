import Quantum.Proof.WalkDefs
/-! # Sums over a run, for the walk -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

/-! ## Branches side by side -/
omit [Nonempty V] in
theorem nrm_stack {ι : Type} [Fintype ι] (f : ι → St B C V → St B C V) (Ψ : St B C V) :
    nrm (stack f Ψ) = ∑ o, nrm (f o Ψ) := by
  simp only [nrm, stack]
  rw [Fintype.sum_prod_type, sum_comm]
omit [Nonempty V] in
theorem rho_stack {ι : Type} [Fintype ι] (θ : C → ℝ) (f : ι → St B C V → St B C V) (Ψ : St B C V) (D : DB C V) :
    rho θ (stack f Ψ) D = ∑ o, rho θ (f o Ψ) D := by
  simp only [Compressed.rho, stack]
  rw [Fintype.sum_prod_type, sum_comm]
omit [Nonempty V] in
theorem pot_stack {ι : Type} [Fintype ι] (om : DB C V → ℝ) (Rc : DB C V) (f : ι → St B C V → St B C V) (Ψ : St B C V) :
    pot om Rc (stack f Ψ) = ∑ o, pot om Rc (f o Ψ) := by
  simp only [pot, rho_stack, mul_sum]
  rw [sum_comm]
omit [Nonempty V] in
theorem rough_stack {ι : Type} [Fintype ι] (j : C) (f : ι → St B C V → St B C V) (Ψ : St B C V) :
    ∑ b, rough j (stack f Ψ b) = ∑ o, ∑ b, rough j (f o Ψ b) := by
  simp only [stack]
  rw [Fintype.sum_prod_type, sum_comm]
omit [Nonempty V] in
theorem eq_zero_of_nrm {Ψ : St B C V} (h : nrm Ψ = 0) : Ψ = 0 := by
  funext b g
  have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp h b (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp h1 g (mem_univ _)
  simpa using h2
omit [Nonempty V] in
theorem nrm_zero : nrm (0 : St B C V) = 0 := by simp [nrm]
omit [Nonempty V] [Fintype C] [Fintype V] [Fintype B] in
theorem cut_zero (j : C) (v : V) : cut j v (0 : St B C V) = 0 := by
  funext b g; simp [cut]
theorem step_zero {m : ℕ} {f : Fin m → St B C V → St B C V} (h : Moves op r k (stack f)) (o : Fin m) : f o 0 = 0 := by
  have h1 := h.norm 0
  rw [nrm_stack, nrm_zero] at h1
  exact eq_zero_of_nrm ((sum_eq_zero_iff_of_nonneg fun _ _ => nrm_nonneg _).mp h1 o (mem_univ _))
omit [Nonempty V] in
theorem sum_nrm_cut (j : C) (Ψ : St B C V) : ∑ v, nrm (cut j v Ψ) = nrm Ψ := by
  simp only [nrm]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_eq_single (g j)]
  · simp [cut]
  · intro v _ hv; simp [cut, hv.symm]
  · simp
omit [Nonempty V] [Fintype C] [Fintype V] in
theorem ind_nonneg (A : DB C V → Prop) (D : DB C V) : 0 ≤ ind A D := by unfold ind; split_ifs <;> norm_num

/-! ## Sums over a run -/
theorem win_zero (F : DB C V → Prop) (t : Run B C V) (hs : t.Sound op) : ∀ Rc, t.win F 0 Rc = 0 := by
  induction t with
  | stop => intro Rc; simp [Run.win, nrm_zero]
  | call j next ih => intro Rc; simp only [Run.win, cut_zero]; exact sum_eq_zero fun v _ => ih v (hs v) _
  | step r k m f next ih =>
    intro Rc; simp only [Run.win]
    exact sum_eq_zero fun o _ => by rw [step_zero hs.1 o]; exact ih o (hs.2 o) _
theorem total_zero {φ : DB C V → C → St B C V → ℝ} (h0 : ∀ Rc j, φ Rc j 0 = 0) (t : Run B C V) (hs : t.Sound op) :
    ∀ Rc, t.total φ 0 Rc = 0 := by
  induction t with
  | stop => intro Rc; rfl
  | call j next ih =>
    intro Rc; simp only [Run.total, cut_zero, h0, ite_self, zero_add]; exact sum_eq_zero fun v _ => ih v (hs v) _
  | step r k m f next ih =>
    intro Rc; simp only [Run.total]
    exact sum_eq_zero fun o _ => by rw [step_zero hs.1 o]; exact ih o (hs.2 o) _
omit [Nonempty V] in
theorem win_nonneg (F : DB C V → Prop) (t : Run B C V) : ∀ Ψ Rc, 0 ≤ t.win F Ψ Rc := by
  induction t with
  | stop => intro Ψ Rc; exact mul_nonneg (ind_nonneg _ _) (nrm_nonneg _)
  | call j next ih => intro Ψ Rc; exact sum_nonneg fun v _ => ih v _ _
  | step r k m f next ih => intro Ψ Rc; exact sum_nonneg fun o _ => ih o _ _
omit [Nonempty V] [Fintype C] [Fintype B] in
theorem total_nonneg {φ : DB C V → C → St B C V → ℝ} (h0 : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) (t : Run B C V) :
    ∀ Ψ Rc, 0 ≤ t.total φ Ψ Rc := by
  induction t with
  | stop => intro Ψ Rc; exact le_rfl
  | call j next ih =>
    intro Ψ Rc
    refine add_nonneg ?_ (sum_nonneg fun v _ => ih v _ _)
    split_ifs
    · exact h0 _ _ _
    · exact le_rfl
  | step r k m f next ih => intro Ψ Rc; exact sum_nonneg fun o _ => ih o _ _
theorem two_roots {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b') :
    √(a * b) + √(a' * b') ≤ √((a + a') * (b + b')) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha']
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (√a * √b' - √a' * √b), Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt ha', Real.sq_sqrt hb']
theorem sum_roots {ι : Type} (s : Finset ι) (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i ∈ s, √(x i * y i) ≤ √((∑ i ∈ s, x i) * ∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (add_le_add le_rfl ih).trans
      (two_roots (hx i) (hy i) (sum_nonneg fun j _ => hx j) (sum_nonneg fun j _ => hy j))
theorem total_weight {pt : C → Bool} (t : Run B C V) (hs : t.Sound op) : ∀ (Ψ : St B C V) (Rc : DB C V) c d n m,
    t.Fit pt Ψ c d n m → t.total (fun _ j Ψ => if pt j then nrm Ψ else 0) Ψ Rc ≤ m * nrm Ψ := by
  have z : ∀ (t : Run B C V), t.Sound op → ∀ Rc (m : ℕ),
      t.total (fun _ j Ψ => if pt j then nrm Ψ else 0) 0 Rc ≤ m * nrm (0 : St B C V) := fun t hs Rc m => by
    rw [total_zero (fun _ _ => by simp [nrm_zero]) t hs, nrm_zero, mul_zero]
  induction t with
  | stop => intro Ψ Rc c d n m _; exact mul_nonneg (Nat.cast_nonneg _) (nrm_nonneg _)
  | call j next ih =>
    intro Ψ Rc c d n m hf
    rcases hf with rfl | ⟨_, hm, hf⟩
    · exact z _ hs _ _
    have h1 := sum_le_sum fun v (_ : v ∈ univ) => ih v (hs v) _ (Rc.put j v) _ _ _ _ (hf v)
    rw [← mul_sum, sum_nrm_cut, Nat.cast_sub hm] at h1
    have hn := nrm_nonneg Ψ
    simp only [Run.total]
    have h2 : (if Rc j = none then if pt j = true then nrm Ψ else 0 else 0) ≤ ((pt j).toNat : ℝ) * nrm Ψ := by
      cases pt j <;> split_ifs <;> simp_all
    linarith
  | step r k mm f next ih =>
    intro Ψ Rc c d n m hf
    rcases hf with rfl | ⟨_, _, hf⟩
    · exact z _ hs _ _
    have h1 := sum_le_sum fun o (_ : o ∈ univ) => ih o (hs.2 o) _ Rc _ _ _ _ (hf o)
    rw [← mul_sum, ← nrm_stack, hs.1.norm] at h1
    exact h1
omit [Nonempty V] in
theorem total_roots {pt : C → Bool} {φ : DB C V → C → St B C V → ℝ} (h0 : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) (t : Run B C V) :
    ∀ Ψ Rc, t.total (fun Rc j Ψ => if pt j then √(φ Rc j Ψ * nrm Ψ) else 0) Ψ Rc ≤
      √(t.total φ Ψ Rc * t.total (fun _ j Ψ => if pt j then nrm Ψ else 0) Ψ Rc) := by
  have hw : ∀ (Rc : DB C V) j (Ψ : St B C V), 0 ≤ if pt j then nrm Ψ else 0 := fun _ _ _ => by
    split_ifs
    · exact nrm_nonneg _
    · exact le_rfl
  induction t with
  | stop => intro Ψ Rc; exact Real.sqrt_nonneg _
  | call j next ih =>
    intro Ψ Rc
    have h1 := (sum_le_sum fun v (_ : v ∈ univ) => ih v (cut j v Ψ) (Rc.put j v)).trans
      (sum_roots univ _ _ (fun v => total_nonneg h0 _ _ _) fun v => total_nonneg hw _ _ _)
    simp only [Run.total]
    refine le_trans (add_le_add ?_ h1) (two_roots ?_ ?_ (sum_nonneg fun v _ => total_nonneg h0 _ _ _)
      (sum_nonneg fun v _ => total_nonneg hw _ _ _))
    · split_ifs <;> simp
    · split_ifs
      · exact h0 _ _ _
      · exact le_rfl
    · split_ifs
      · exact nrm_nonneg _
      · exact le_rfl
      · exact le_rfl
  | step r k m f next ih =>
    intro Ψ Rc
    exact (sum_le_sum fun o (_ : o ∈ univ) => ih o (f o Ψ) Rc).trans
      (sum_roots univ _ _ (fun v => total_nonneg h0 _ _ _) fun v => total_nonneg hw _ _ _)
end Common.Walk
