import Hiding.Hybrids
/-! The worlds are isometries that act on the oracle alone. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
lemma amp_sq (α : Type) [Fintype α] : ‖amp α‖ ^ 2 = (Fintype.card α : ℝ)⁻¹ := by
  simp [amp, Real.sq_sqrt]
lemma P_fix {T α : Type} [Fintype T] [Fintype α] [DecidableEq T] [DecidableEq α] (x : T → α) (hx : Function.Injective x) (y : T → Y) :
    P (fun H : α → Y => ∀ t, H (x t) = y t) = (Fintype.card (T → Y) : ℝ)⁻¹ := by
  have := BadLabelWeight.coset_uniform (⊤ : AddSubgroup (α → Y)) (AddMonoidHom.mk' (fun H t => H (x t)) fun _ _ => rfl)
    (fun y => ⟨Function.extend x y 0, trivial, funext fun t => hx.extend_apply _ _ t⟩) (· = y) 0
  rw [← P_equiv AddSubgroup.topEquiv.toEquiv]
  refine Eq.trans (congrArg P (funext fun n => ?_)) (this.trans ?_)
  · simp [funext_iff]
  · rw [P_eq_sum, sum_eq_single y (fun _ _ n => by simp [n]) (by simp)]; simp
lemma slice_sum {ι M Z : Type} [Fintype ι] [Fintype M] [Fintype Z] {cl : Cu → ι} (v : Ix C cl Y (M × Z) → ℂ) : ∑ z, nn (slice z v) = nn v := by
  simp only [nn, slice, Fintype.sum_prod_type]
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
lemma calls_calls (Q Q' : (Φ →ₗ[K] Y) → Prop) (u : St C Cu Y M) : S.calls Q (S.calls Q' u) = S.calls (fun f => Q f ∧ Q' f) u := by
  rw [calls, calls, calls, mulVec_mulVec, S.π.hat_mul]
  congr 2; funext f
  simp only [Pic.dg, diagonal_mul_diagonal]
  congr 1; funext _; by_cases Q f <;> by_cases Q' f <;> simp [*]
lemma calls_comm (Q Q' : (Φ →ₗ[K] Y) → Prop) (u : St C Cu Y M) : S.calls Q (S.calls Q' u) = S.calls Q' (S.calls Q u) := by
  simp only [calls_calls, and_comm]
lemma nn_calls (Q : (Φ →ₗ[K] Y) → Prop) (u : St C Cu Y M) : nn (S.calls Q u) = ∑ x, if Q x.2.1 then ‖S.π.un u x‖ ^ 2 else 0 := by
  rw [calls, ← S.π.nn_un, S.π.un_dg, nn_cut]
lemma nn_un' (u : St C Cu Y M) : ∑ x, ‖S.π.un u x‖ ^ 2 = nn u := S.π.nn_un u
lemma calls_sub (Q) (u v : St C Cu Y M) : S.calls Q (u - v) = S.calls Q u - S.calls Q v := mulVec_sub ..
lemma calls_mm (Q) (e : M' → M) (α : M' → ℂ) (u : St C Cu Y M) : S.calls Q (mm e α u) = mm e α (S.calls Q u) := by
  funext ⟨c, E, x⟩
  simp only [calls, mm, Pic.hat_mulVec, Pic.dg, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  exact sum_congr rfl fun f _ => by split_ifs <;> simp [mul_sum, mul_left_comm]
lemma pt_inj {w w' v v' n n' k k'} (h : S.pt w v n k = S.pt w' v' n' k') : k = k' := by
  have := congrArg S.L.pos (S.bits.injective h)
  rwa [S.L.pos_pnt, S.L.pos_pnt, S.types, S.types] at this
lemma nn_spare (w v n) (Q : Fin m → Prop) : nn (S.spare w v n Q) = (Fintype.card ({k // Q k} → Y) : ℝ)⁻¹ := by
  rw [← P_fix (fun k : {k // Q k} => S.pt w v n k) (fun _ _ e => Subtype.ext (S.pt_inj e)) fun k => S.raw w v n k, P_eq_sum, spare, nn_cut,
    Pic.sum_filled _ fun E h => by
      push Not at h; obtain ⟨i, hi⟩ := h
      rw [unif, prod_eq_zero (mem_univ i) (by rw [hi]; rfl)]; simp, sum_div]
  refine sum_congr rfl fun H _ => ?_
  have : ‖unif (Pic.fill (some : Cu → Option Cu) H)‖ ^ 2 = 1 / Fintype.card (Cu → Y) := by
    rw [Fintype.card_congr (Equiv.piCongrFiberwise (f := (some : Cu → Option Cu)) (γ₁ := fun _ => Y) fun i => Equiv.refl _), Fintype.card_pi,
      unif, norm_prod, ← prod_pow, Nat.cast_prod, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun i _ => amp_sq _
  simp only [Pic.tab_fill, this, Subtype.forall]
  split_ifs <;> simp
lemma nn_prog (w v n Q) (u : St C Cu Y M) : nn (S.prog w v n Q u) = nn u * (Fintype.card ({k // Q k} → Y) : ℝ)⁻¹ := by
  rw [prog, nn_act, nn_ten', nn_spare]
lemma show_sub (w v n z Q) (u u' : St C Cu Y M) : S.show' w v n z Q (u - u') = S.show' w v n z Q u - S.show' w v n z Q u' := by
  funext x; simp only [show', slice, prog, act, ten, calls_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
lemma show_mm (w v n z Q) (e : M' → M) (α : M' → ℂ) (u : St C Cu Y M) : S.show' w v n z Q (mm e α u) = mm e α (S.show' w v n z Q u) := by
  funext x; simp only [show', slice, prog, act, ten, calls_mm, mm, Pi.smul_apply, smul_eq_mul]; ring
/-- the probability of the drawn values -/
def cc (v : Fin m → Y) : ℝ := (Fintype.card ({k // ¬ S.vis v k} → Y) : ℝ)⁻¹
lemma cc_pos (v) : 0 < S.cc v := inv_pos.2 (by exact_mod_cast Fintype.card_pos)
lemma cc_eq (v) : (Fintype.card ({k // S.L.hid (S.L.rho v) k} → Y) : ℝ)⁻¹ * (Fintype.card ({k // S.L.cell k} → Y) : ℝ)⁻¹ = S.cc v := by
  rw [cc, ← mul_inv, ← Nat.cast_mul]
  simp only [Fintype.card_fun, ← pow_add, Fintype.card_subtype]
  rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h => S.L.hid_tree _ _ h)]
  congr 4; ext k; unfold vis; simp only [ mem_union, mem_filter, mem_univ, true_and, not_and_or, not_not]; tauto
lemma show_sum (w v n Q) (u : St C Cu Y M) :
    ∑ z, nn (S.show' w v n z Q u) = S.cc v * nn (S.calls (fun f => Q f ∧ S.has w v n (S.vis v) f) u) := by
  simp only [show', nn_smul, ← mul_sum, slice_sum, nn_prog, amp_sq, ← cc_eq]; ring
/-- v has the values of v0 at cells and hidden positions -/
def cls (v0 v : Fin m → Y) : Prop := ∀ k, ¬ S.vis v0 k → v k = v0 k
lemma cls_rho {v0 v} (h : S.cls v0 v) : S.L.rho v = S.L.rho v0 := funext fun k => by
  unfold Lay.rho; split_ifs with c
  · rw [h k fun a => a.1 c]
  · rfl
lemma cls_vis {v0 v} (h : S.cls v0 v) : S.vis v = S.vis v0 := by funext k; simp only [vis, S.cls_rho h]
lemma cls_symm {v0 v} (h : S.cls v0 v) : S.cls v v0 := fun k a => (h k (S.cls_vis h ▸ a)).symm
lemma resum (ψ : (Fin m → Y) → ℝ) : ∑ v, ψ v = mean fun v0 => (∑ v, if S.cls v0 v then ψ v else 0) / S.cc v0 := by
  have : ∀ v0, (∑ v, if S.cls v0 v then ψ v else 0) / S.cc v0 = ∑ v, (if S.cls v v0 then 1 else 0) * (ψ v / S.cc v) := fun v0 => by
    rw [sum_div]; refine sum_congr rfl fun v _ => ?_
    by_cases h : S.cls v0 v
    · simp [h, S.cls_symm h, cc, S.cls_vis h]
    · simp [h, show ¬ S.cls v v0 from fun k => h (S.cls_symm k)]
  simp only [this, mean]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun v _ => ?_
  have p := P_fix (Y := Y) (Subtype.val : {k // ¬ S.vis v k} → Fin m) Subtype.val_injective fun k => v k
  rw [P_eq_sum] at p
  rw [← sum_mul, mul_div_right_comm]
  refine ((mul_div_cancel₀ _ (S.cc_pos v).ne').symm).trans (congrArg (· * (ψ v / S.cc v)) (p.symm.trans ?_))
  congr 1; exact sum_congr rfl fun x _ => by
    simp only [Subtype.forall]; split_ifs with a b b <;> first | rfl | exact absurd a b | exact absurd b a
lemma has_iff {w v n Q f} : S.has w v n Q f ↔ ∀ k, Q k → v k = S.L.val f (S.L.pnt k (w k) (S.L.τ ∘ v) n) :=
  forall₂_congr fun k _ => by rw [pt, S.r_eq, raw, Lay.val, eq_sub_iff_add_eq', eq_comm]
lemma cls_has {w v0 v n f} : (S.cls v0 v ∧ S.has w v n (S.vis v) f) ↔ v = S.L.yS w v0 f := by
  have c : Causal fun y k => if S.L.cell k ∨ S.L.hid (S.L.rho v0) k then v0 k else S.L.val f (S.L.pnt k (w k) (S.L.τ ∘ y) S.L.n0) :=
    fun y y' k h => by
      beta_reduce
      rw [S.L.pnt_ch k _ (S.L.τ ∘ y) (S.L.τ ∘ y') _ fun j hj => congrArg S.L.τ (h j (S.L.ch_lt _ _ hj))]
  have o : ∀ k, ¬ S.vis v0 k ↔ S.L.cell k ∨ S.L.hid (S.L.rho v0) k := fun k => by unfold vis; tauto
  constructor
  · rintro ⟨a, b⟩
    refine c.uniq (funext fun k => ?_) c.fix
    split_ifs with e
    · exact (a k ((o k).2 e)).symm
    · have : S.vis v0 k := not_not.1 fun x => e ((o k).1 x)
      rw [S.has_iff.1 b k (S.cls_vis a ▸ this), S.L.tree_non _ _ _ n S.L.n0 this.1]
  · rintro rfl
    have a : S.cls v0 (S.L.yS w v0 f) := fun k e => by rw [S.L.yS_eq, if_pos ((o k).1 e)]
    refine ⟨a, S.has_iff.2 fun k e => ?_⟩
    rw [S.cls_vis a] at e
    rw [S.L.yS_eq, if_neg fun x => (o k).2 x e, S.L.tree_non _ _ _ n S.L.n0 e.1]; rfl
lemma cls_sum (w v0 n Q) (u : St C Cu Y M) :
    (∑ v, if S.cls v0 v then ∑ z, nn (S.show' w v n z Q u) else 0) / S.cc v0 = nn (S.calls Q u) := by
  rw [div_eq_iff (S.cc_pos v0).ne', nn_calls, sum_mul]
  have : ∀ v, (if S.cls v0 v then ∑ z, nn (S.show' w v n z Q u) else 0) =
      ∑ x, if v = S.L.yS w v0 x.2.1 then (if Q x.2.1 then ‖S.π.un u x‖ ^ 2 else 0) * S.cc v0 else 0 := fun v => by
    simp only [← S.cls_has (n := n)]
    by_cases h : S.cls v0 v
    · simp only [h, if_true, true_and, show_sum, nn_calls, mul_sum, cc, S.cls_vis h]
      exact sum_congr rfl fun x _ => by by_cases Q x.2.1 <;> by_cases S.has w v n (S.vis v0) x.2.1 <;> simp [*, mul_comm]
    · simp [h]
  simp only [this]
  rw [sum_comm]; simp
/-- a world that shows w ρ h after calls with the history h keeps the norm: summed over v, h and z it gives nn u -/
lemma show_iso {H : Type} [Fintype H] (hist : (Fin m → Co) → (Φ →ₗ[K] Y) → H) (w : (Fin m → Co) → H → Fin m → D) (n) (u : St C Cu Y M) :
    ∑ v, ∑ h, ∑ z, nn (S.show' (w (S.L.rho v) h) v n z (fun f => hist (S.L.rho v) f = h) u) = nn u := by
  rw [S.resum]
  refine Eq.trans (congrArg mean (funext fun v0 => ?_)) (mean_const (nn u))
  rw [← calls_norm (π := S.π) (fun _ => hist (S.L.rho v0)) u]
  refine Eq.trans ?_ (sum_congr rfl fun h _ => S.cls_sum (w (S.L.rho v0) h) v0 n _ u)
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  split_ifs with c
  · rw [S.cls_rho c]
  · simp
def hist (r : X × Θ) (a : Ω1) (ρ : Fin m → Co) (f : Φ →ₗ[K] Y) : Fin (S.l + 1) → Pt → Option Y := fun t => S.tb (S.J r t ρ a) f
lemma told_eq (r a v h) : S.told r a v h (fun _ => True) = fun f => S.hist r a (S.L.rho v) f = h := by
  funext f; simp [told, hist, funext_iff]
lemma avg {α : Type} [Fintype α] [Nonempty α] (x : ℝ) : ∑ _a : α, (Fintype.card α : ℝ)⁻¹ * x = x := by
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [this]
lemma avg3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ] {ψ : α → β → γ → ℝ} {x : ℝ}
    (h : ∀ a b c, ψ a b c = x) : (Fintype.card (α × β × γ) : ℝ)⁻¹ * ∑ a, ∑ b, ∑ c, ψ a b c = x := by
  rw [← avg (α := α × β × γ) x]; simp only [h, Fintype.sum_prod_type, ← mul_sum]
lemma smul_mm (β : ℂ) (e : M' → M) (α : M' → ℂ) (u : St C Cu Y M) : β • mm e α u = mm e α (β • u) := by
  funext x; simp [mm, mul_left_comm]
lemma sum_B (ψ : S.wB.G → ℝ) : ∑ g, ψ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, ψ ((n, a, b, v, h), z) := by
  have : ∀ φ : S.Rec × Sp Cu Y → ℝ, ∑ g, φ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, φ ((n, a, b, v, h), z) := fun φ => by
    simp only [Fintype.sum_prod_type]
  exact this ψ
lemma sum_B' (ψ : S.wB'.G → ℝ) : ∑ g, ψ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, ψ (n, a, b, v, h, z) := by
  have : ∀ φ : Non × Ω1 × Ω0 × (Fin m → Y) × (Fin (S.l + 1) → Pt → Option Y) × Sp Cu Y → ℝ, ∑ g, φ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, φ (n, a, b, v, h, z) := fun φ => by
    simp only [Fintype.sum_prod_type]
  exact this ψ
lemma sum_C (ψ : S.wC.G → ℝ) : ∑ g, ψ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, ψ (n, a, b, v, h, z) := by
  have : ∀ φ : Non × Ω1 × Ω0 × (Fin m → Y) × Y × Sp Cu Y → ℝ, ∑ g, φ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, φ (n, a, b, v, h, z) := fun φ => by
    simp only [Fintype.sum_prod_type]
  exact this ψ
lemma sum_sim (ψ : S.sim.G → ℝ) : ∑ g, ψ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, ψ (n, a, b, v, h, z) := by
  have : ∀ φ : Non × Zt × Ω0 × (Fin m → Y) × Y × Sp Cu Y → ℝ, ∑ g, φ g = ∑ n, ∑ a, ∑ b, ∑ v, ∑ h, ∑ z, φ (n, a, b, v, h, z) := fun φ => by
    simp only [Fintype.sum_prod_type]
  exact this ψ
lemma sum_real (ψ : S.real.G → ℝ) : ∑ g, ψ g = ∑ n, ∑ a, ∑ b, ∑ x, ψ (n, a, b, x) := by
  exact (Fintype.sum_prod_type (α₁ := Non) ψ).trans (sum_congr rfl fun n _ => (Fintype.sum_prod_type fun x => ψ (n, x)).trans
    (sum_congr rfl fun a _ => Fintype.sum_prod_type fun x => ψ (n, a, x)))
theorem good_B : S.wB.Good := by
  refine ⟨fun r g u v => by simp only [wB, show_sub, smul_sub], fun r g e α u => by simp only [wB, show_mm, smul_mm], fun r u => ?_⟩
  rw [sum_B]
  simp only [wB, nn_smul, amp_sq, ← mul_sum, told_eq]
  refine avg3 fun n a b => ?_
  exact S.show_iso (S.hist r a) (fun ρ h k => if S.L.hid ρ k then S.L.d0 else
    (S.prover r).dat k ρ a b (S.rep (S.J r (S.st k) ρ a) (h (S.st k)))) n u
theorem good_B' : S.wB'.Good := by
  refine ⟨fun r g u v => by simp only [wB', show_sub, smul_sub], fun r g e α u => by simp only [wB', show_mm, smul_mm], fun r u => ?_⟩
  rw [sum_B']
  simp only [wB', nn_smul, amp_sq, ← mul_sum, told_eq]
  refine avg3 fun n a b => ?_
  exact S.show_iso (S.hist r a) (fun ρ h => S.S0 r.1 ρ ((S.prover r).Z ρ a) ((h (Fin.last _) (S.zp ((S.prover r).Z ρ a))).getD 0) b) n u
theorem good_C : S.wC.Good := by
  refine ⟨fun r g u v => by simp only [wC, show_sub, smul_sub], fun r g e α u => by simp only [wC, show_mm, smul_mm], fun r u => ?_⟩
  rw [sum_C]
  simp only [wC, nn_smul, amp_sq, ← mul_sum]
  refine avg3 fun n a b => ?_
  exact S.show_iso (fun ρ f => f (S.ev (S.zp ((S.prover r).Z ρ a)))) (fun ρ y => S.S0 r.1 ρ ((S.prover r).Z ρ a) y b) n u
theorem good_sim : S.sim.Good := by
  refine ⟨fun r g u v => by simp only [sim, show_sub, smul_sub], fun r g e α u => by simp only [sim, show_mm, smul_mm], fun r u => ?_⟩
  rw [sum_sim]
  simp only [sim, nn_smul, amp_sq, ← mul_sum]
  refine avg3 fun n a b => ?_
  exact S.show_iso (fun _ f => f (S.ev (S.zp a))) (fun ρ y => S.S0 r.1 ρ a y b) n u
lemma tb_rep {J f} : ∀ z ∈ J, S.rep J (S.tb J f) (S.ev z) = f (S.ev z) := fun z hz => by
  have e : ∃ g, S.tb J g = S.tb J f := ⟨f, rfl⟩
  have := congrFun e.choose_spec z
  rw [rep, dif_pos e]; simpa [tb, hz] using this
lemma dat_hist (r n a b v f k) : S.dat r (n, a, b, v, S.hist r a (S.L.rho v) f) k = (S.prover r).dat k (S.L.rho v) a b f :=
  S.dat_early r k _ _ a b _ f (fun _ _ _ => rfl) S.tb_rep
lemma real_iff (r n a b v h f) : (S.told r a v h (fun _ => True) f ∧ S.has (S.dat r (n, a, b, v, h)) v n (fun _ => True) f) ↔
    (v = yR S.L (S.prover r) n a b f ∧ h = S.hist r a (S.L.rho (yR S.L (S.prover r) n a b f)) f) := by
  have c : Causal fun y k => S.L.val f (S.L.pnt k ((S.prover r).dat k (S.L.rho y) a b f) (S.L.τ ∘ y) n) := fun y y' k h => by
    beta_reduce
    rw [S.L.pnt_ch k _ (S.L.τ ∘ y) (S.L.τ ∘ y') _ fun j hj => congrArg S.L.τ (h j (S.L.ch_lt _ _ hj)),
      (S.prover r).causal k _ (S.L.rho y') _ _ _ fun j hj => by unfold Lay.rho; rw [h j hj]]
  rw [told_eq, has_iff]
  constructor
  · rintro ⟨rfl, e⟩
    have : v = yR S.L (S.prover r) n a b f := c.uniq (funext fun k => by rw [e k trivial, dat_hist]) c.fix
    exact ⟨this, by rw [← this]⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, fun k _ => by rw [dat_hist]; exact (congrFun c.fix k).symm⟩
theorem good_real : S.real.Good := by
  refine ⟨fun r g u v => by simp only [real, calls_sub, smul_sub], fun r g e α u => by simp only [real, calls_mm, smul_mm], fun r u => ?_⟩
  rw [sum_real]
  simp only [real, nn_smul, amp_sq, ← mul_sum]
  refine avg3 fun n a b => ?_
  rw [← calls_norm (π := S.π) (fun _ f => (yR S.L (S.prover r) n a b f, S.hist r a (S.L.rho (yR S.L (S.prover r) n a b f)) f)) u]
  refine sum_congr rfl fun ⟨v, h⟩ _ => ?_
  simp only [S.real_iff, Prod.mk.injEq, eq_comm]; rfl
end Zk
end QueryPcd
