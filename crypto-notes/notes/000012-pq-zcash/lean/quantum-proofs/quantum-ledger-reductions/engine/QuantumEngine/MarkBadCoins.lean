import QuantumEngine.ClockPayment
/-! The bound on bad coins for the marks of the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget
open Classical Flags

section cells
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g)
theorem marks_bad (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val} (hS : S.Nonempty) (D : (Pt → Val) → Finset Val)
    (own : ∀ g v, D (Function.update g z v) = D g) {ε : ℝ} (e0 : 0 ≤ ε) (h : ∀ g, ((S ∩ D g).card : ℝ) ≤ ε * S.card)
    (y : Sp A Pt Val) : (1 - pj p) (pj p (pj (fun b => b.2 z ∈ D b.2) y)) = 0 ∧
    ∑ x, (sg.line d hR).w x * ‖mark L z S x (pj p (pj (fun b => b.2 z ∈ D b.2) y))‖ ^ 2
      ≤ ε * ‖pj (fun b => b.2 z ∈ D b.2) y‖ ^ 2 := by
  have hD := pj_proj fun b : Bas A Pt Val => b.2 z ∈ D b.2
  refine ⟨by simp [(pj_proj p).ap], le_trans ?_ (mul_le_mul_of_nonneg_left ((load L sg hR z _).trans ((pj_proj p).le _)) e0)⟩
  rw [mul_sum, capp (X := pj p) (pj_comm _ _)]
  generalize pj p y = y
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((sg.line d hR).pos x).le
  have k : Commute (pj fun b : Bas A Pt Val => b.2 z ∈ D b.2) (At 𝒜.U 𝒜.O 𝒜.q (mT x))† :=
    comm_adj hD.sym (run_comm (fun _ => pj_ctrl (fun g => g z ∈ D g) _) (fun _ => pj_ctrl (fun g => g z ∈ D g) _) _ _)
  rw [mark, (mN_fr L z x _).eq, Module.End.mul_apply, fr_norm (uA 𝒜 _), capp (mN_pjc L z x _),
    ← (uA 𝒜 (mT x)).adj.norm (pj _ _)]
  nth_rw 1 [← hD.ap]
  rw [← capp k]
  exact dens_ctrl z hS D own e0 h _
theorem frame_ge (z : Pt) (m : Matrix Val Val ℂ) (τ : Option (Fin d × Bool)) (u : Sp A Pt Val) :
    ∑ i, ‖L.N z τ i (fr (W 𝒜 τ i) (cell z m) u)‖ ^ 2 ≤ ‖fr ((fw L hR.R0 hR.g0 z).A τ) (cell z m) u‖ ^ 2 := by
  have o := L.N_orth z τ
  have cP : ∀ i, L.N z τ i * cell z m = cell z m * L.N z τ i := fun i =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have e : fr ((fw L hR.R0 hR.g0 z).A τ) (cell z m) u = ∑ i, L.N z τ i (fr (W 𝒜 τ i) (cell z m) u) := by
    nth_rw 1 [show u = ∑ i, L.N z τ i u by rw [← LinearMap.sum_apply, L.N_sum]; rfl]
    rw [map_sum]
    exact sum_congr rfl fun i _ => (mix_fr o (L.N_W z τ) i (cP i) u).trans
      (LinearMap.congr_fun (fr_comm (W_uni τ i) (L.N_W z τ i) (cP i)) u).symm
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (o.sum_le univ _)
  rw [e, map_sum, sum_eq_single j (fun i _ ne => by exact LinearMap.congr_fun (o.orth j i ne.symm) _) (by simp), (o.proj j).ap]
theorem marks_le (z : Pt) (m : Matrix Val Val ℂ) (u : Sp A Pt Val) :
    ∑ x, (sg.line d hR).w x * ‖fr (At 𝒜.U 𝒜.O 𝒜.q (mT x)) (cell z m) (mN L z x u)‖ ^ 2
      ≤ ∑ τ, (fw L hR.R0 hR.g0 z).w τ * ‖fr ((fw L hR.R0 hR.g0 z).A τ) (cell z m) u‖ ^ 2 := by
  refine le_trans ?_ (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (frame_ge L hR z m τ u) ((fw L hR.R0 hR.g0 z).pos τ).le)
  have q : ∀ (t : ℕ) v, ‖pQu L t v‖ ^ 2 ≤ ∑ n : Fin d, ‖pj (fun b : Bas A Pt Val => L.Qu n t b.1) v‖ ^ 2 := fun t v =>
    pj_le_sumS univ _ v fun b ⟨n, k⟩ => ⟨n, mem_univ _, k⟩
  have w : 0 ≤ g / LamG d R g := (div_pos hR.g0 (hR.lam d)).le
  have s : ∀ e : Bool, ∑ t : Fin 𝒜.q, g / LamG d R g * ‖pQu L t (fr (At 𝒜.U 𝒜.O 𝒜.q (mT (some (t, some e)))) (cell z m) u)‖ ^ 2
      ≤ ∑ n : Fin d, g / LamG d R g * ∑ i, ‖L.N z (some (n, e)) i (fr (W 𝒜 (some (n, e)) i) (cell z m) u)‖ ^ 2 := fun e => by
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (((sum_le_sum fun t _ => q _ _).trans_eq sum_comm).trans (sum_le_sum fun n _ => ?_)) w
    rw [Fintype.sum_option]
    cases e <;> exact le_add_of_nonneg_left (sq_nonneg _)
  simp only [← capp (mN_fr L z _ m)]
  rw [Mx_sum, Fintype.sum_option (α := Fin d × Bool), Fintype.sum_prod_type, sum_comm, Fintype.sum_bool, sum_add_distrib,
    sum_add_distrib, ← add_assoc, Fintype.sum_option, mul_add, mul_sum]
  refine add_le_add (add_le_add (le_of_eq ?_) le_rfl) (add_le_add (s true) (s false))
  rw [show L.N z none none = mN L z none from pj_congr fun b => L.none_iff z b.1, show mT (none : Mx 𝒜.q) = 𝒜.q from rfl, At_end]
  rfl
end cells

variable {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {kk : ℕ} {𝒜 : Lay A Pt (Vl K kk Rs)} {d : ℕ} (L : Flags 𝒜 d)
  (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (y : Bas A Pt (Vl K kk Rs) → K)
  (p : Bas A Pt (Vl K kk Rs) → Prop) (z : Pt) (valid : Finset (Fin kk → K))
include hψ
theorem blockCl {p' : Bas A Pt (Vl K kk Rs) → Prop} (hpq : ∀ b, p b → p' b) (y0 : (Pt → Vl K kk Rs) → K)
    (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c) {S : Finset (Vl K kk Rs)} (hS : S.Nonempty)
    (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S) {Ω : Fin kk → K} (hΩ : Ω ∈ valid)
    {ω : Sp A Pt (Vl K kk Rs) →ₗ[ℂ] Reg (Nz K × Unit) (Sp A Pt (Vl K kk Rs))}
    (e : ω = iota0 ψ (fun b => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) fun _ => True) :
    (∀ u, ‖ω† u‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ ‖(1 - pj p') (ω† u)‖ ^ 2 ≤ ‖(1 - iota0 ψ y p ∘ₗ (iota0 ψ y p)†) u‖ ^ 2 ∧
      ∀ m, ‖mark L z S m (ω† u)‖ ^ 2 ≤ ‖markQ L ψ z valid m u‖ ^ 2) ∧
    ∀ χ, ω† (iota0 ψ y p χ) = pj p (pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) χ
      - ((((Fintype.card K : ℝ) - 1)⁻¹ : ℝ) : ℂ) • (1 - pj fun b => y b = (b.2 z).1 ⬝ᵥ Ω + y0 b.2) χ) := by
  subst e
  have hω : ∀ u, ‖iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True) u‖ ^ 2 = ‖u‖ ^ 2 :=
    fun u => by rw [iota0_norm, pj_true fun _ => trivial]; rfl
  have wc := fun u => (adj_bound one_pos.le (fun x => by rw [hω, one_mul]) u).trans_eq (one_mul _)
  have e := LinearMap.congr_fun (iota0_pair hψ y (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) p)
  refine ⟨fun u => ⟨wc u, le_trans (le_of_eq ?_) (((pj_proj p').compl.le _).trans (wc _)), fun m => ?_⟩, e⟩
  · rw [LinearMap.sub_apply 1 (_ ∘ₗ _), map_sub, map_sub, comp_apply, ← comp_apply (_†) (iota0 ψ y p), e,
      ← Module.End.mul_apply (1 - pj p') (pj p * _), ← mul_assoc, sub_mul, pj_mul_of' hpq, one_mul, sub_self, zero_mul,
      LinearMap.zero_apply, sub_zero, Module.End.one_apply]
  · have o := Qop_orth (At_diag (𝒜 := 𝒜) (mT m)) hψ z
    have pa := fr_proj (uA 𝒜 (mT m)) (avgA_proj (A := A) (W := Fin kk → K) (Rs := Rs) z)
    have i : (blk fun _ => mN L z m) ∘ₗ iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True)
        = iota0 ψ (fun b : Bas A Pt (Vl K kk Rs) => (b.2 z).1 ⬝ᵥ Ω + y0 b.2) (fun _ => True) ∘ₗ mN L z m := by
      obtain ⟨r, e⟩ := mN_pj L z m
      rw [e]; exact iota_inter _ _ _
    rw [mark, (mN_fr L z m _).eq, Module.End.mul_apply]
    refine ((fr_proj (uA 𝒜 _) (avg_proj z hS)).le_of pa (by rw [fr_mul (uA 𝒜 _), cell_mul, avgA_avg S hSa]) _).trans ?_
    rw [← adj_inter (mN_proj L z m).sym (blk_sym fun _ => (mN_proj L z m).sym) i,
      ← adj_inter pa.sym (o.proj Ω).sym (Q_inter z (mT m) Ω y0 h0), markQ, Module.End.mul_apply, o.norm_sum]
    refine (adj_bound one_pos.le (fun x => by rw [hω, one_mul]) _).trans ?_
    rw [one_mul]
    exact Finset.single_le_sum (f := fun Ω => ‖Qop (Frames.one (uA 𝒜 (mT m))) ψ z Ω ((blk fun _ => mN L z m) u)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hΩ
theorem frameCl : (sg.line d hR).X0 (iota0 ψ y p) (markQ L ψ z valid) ≼ (iota (fw L hR.R0 hR.g0 z) ψ y p)† ∘ₗ
    (∑ Ω ∈ valid, Qop (fw L hR.R0 hR.g0 z) ψ z Ω) ∘ₗ iota (fw L hR.R0 hR.g0 z) ψ y p := fun χ => by
  have k0 := kappa_pos (K := K)
  have n : ∀ {T : Type} [Fintype T] (f : Frames T (Sp A Pt (Vl K kk Rs))) (Ω : Fin kk → K) (X : Sp A Pt (Vl K kk Rs) →ₗ[ℂ] _),
      ‖Qop f ψ z Ω ((blk fun _ => X) (iota f ψ y p χ))‖ ^ 2 = ∑ γ : Nz K, (∑ t, f.w t * ‖fr (f.A t) (cell z avgA)
        (ph ψ (fun b => γ * ((b.2 z).1 ⬝ᵥ Ω)) (X (ph ψ (fun b => γ * y b) (pj p χ))))‖ ^ 2) / (Fintype.card K - 1) :=
    fun f Ω X => by
      rw [reg_norm, Fintype.sum_prod_type]
      simp only [Qop, iota, blk_ap, col_ap, LinearMap.smul_apply, map_smul, nsmul, Module.End.mul_apply, (ph_uni _).norm,
        fun t => Real.sq_sqrt (div_pos (f.pos t) k0).le, sum_div, div_mul_eq_mul_div]
  have o := Qop_orth (fw_diag L hR.R0 hR.g0 z) hψ z
  rw [Line.ev_X0, ev_conj, (o.sum valid).ev_eq, o.norm_sum]
  simp only [markQ, Module.End.mul_apply, fun m => (Qop_orth (At_diag (𝒜 := 𝒜) m) hψ z).norm_sum, iota0, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun Ω _ => le_trans (le_of_eq ?_) ((sum_le_sum fun γ _ => div_le_div_of_nonneg_right
    (marks_le L sg hR z avgA _) k0.le).trans_eq (n (fw L hR.R0 hR.g0 z) Ω 1).symm)
  simp only [sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => (congrArg _ (n (Frames.one (uA 𝒜 (mT x))) Ω (mN L z x))).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_unique, ph, ← capp (mN_dg L z x _), ← mul_div_assoc]
  exact congrArg (fun r => _ * r / _) (one_mul _)

end QueryEngine.LayerBudget
