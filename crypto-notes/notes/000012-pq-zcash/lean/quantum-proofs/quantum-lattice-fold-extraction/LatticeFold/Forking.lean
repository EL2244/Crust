import LatticeFold.Rate
/-! The forking projectors. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets
variable {𝕊 : Sets} {μ0 : ℝ} {ε : Fin 𝕊.r → ℝ}
namespace Run
variable {A : Type} [Fintype A] (𝔯 : Run 𝕊 μ0 ε A)

theorem _root_.LatticeFold.adj_blk {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (X : ι → F →ₗ[ℂ] F) : (blk X)† = blk fun i => (X i)† := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, blk_ap, LinearMap.adjoint_inner_left]
theorem _root_.LatticeFold.blk_uni {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {X : ι → F →ₗ[ℂ] F} (h : ∀ i, Uni (X i)) : Uni (blk X) :=
  ⟨by rw [adj_blk, blk_mul]; simp only [fun i => (h i).left]; rfl,
    by rw [adj_blk, blk_mul]; simp only [fun i => (h i).right]; rfl⟩
theorem _root_.LatticeFold.proj_iso {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {J : E →ₗ[ℂ] F} (h : J† ∘ₗ J = 1)
    {P : E →ₗ[ℂ] E} (k : Proj P) : Proj (J ∘ₗ P ∘ₗ J†) :=
  ⟨sym_conj' J k.sym, LinearMap.ext fun x => by
    have := fun v => LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, Module.End.one_apply] at this
    simp only [Module.End.mul_apply, LinearMap.comp_apply, this, k.ap]⟩
theorem _root_.LatticeFold.proj_conj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {U P : E →ₗ[ℂ] E} (h : Uni U) (k : Proj P) : Proj (U† * P * U) := by
  simpa only [fr, LinearMap.adjoint_adjoint] using fr_proj h.adj k

/-- The amplitude of the ancillas' starting state. -/
def amp0 (s : 𝕊.O × 𝕊.Ω) : ℝ := if s.1 = 𝕊.o0 then (√((𝔯.𝒜.q + 1) * Fintype.card 𝕊.Ω))⁻¹ else 0
theorem anc_ap (u : 𝔯.S0) (n : 𝔯.N) : 𝔯.anc u n = (𝔯.amp0 n.2 : ℂ) • u := rfl
theorem amp0_sq (s) : 𝔯.amp0 s ^ 2 = if s.1 = 𝕊.o0 then ((𝔯.𝒜.q + 1) * Fintype.card 𝕊.Ω : ℝ)⁻¹ else 0 := by
  unfold amp0; split_ifs
  · rw [inv_pow, Real.sq_sqrt (by positivity)]
  · simp
theorem anc_iso : 𝔯.anc† ∘ₗ 𝔯.anc = 1 := by
  have c : (Fintype.card 𝕊.Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have s : ∑ n : 𝔯.N, 𝔯.amp0 n.2 ^ 2 = 1 := by
    simp only [amp0_sq, Fintype.sum_prod_type, sum_comm (γ := 𝕊.O), sum_ite_eq', mem_univ, if_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  refine LinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, PiLp.inner_apply]
  simp only [anc_ap, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← sum_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← sq, ← Complex.ofReal_pow, s, Complex.ofReal_one, one_mul, Module.End.one_apply]
theorem anc_norm (u : 𝔯.S0) : ‖𝔯.anc u‖ ^ 2 = ‖u‖ ^ 2 := by rw [← ev_gram', anc_iso, ev_one]
theorem diag_ap (p) (ξ : 𝔯.X) (n b) : 𝔯.diag p ξ n b = if p n.2 b then ξ n b else 0 := pj_ap _ _ _
theorem diag_anc (p : 𝔯.Bs → Prop) : (𝔯.diag fun _ => p) ∘ₗ 𝔯.anc = 𝔯.anc ∘ₗ pj p :=
  LinearMap.ext fun x => PiLp.ext fun n => map_smul (pj p) _ x
theorem diag_mul (p q) : 𝔯.diag p * 𝔯.diag q = 𝔯.diag fun s b => p s b ∧ q s b := by
  simp only [diag, blk_mul, pj_mul]
theorem diag_proj (p) : Proj (𝔯.diag p) := blk_proj fun _ => pj_proj _
theorem diag_congr {p q} (h : ∀ s b, p s b ↔ q s b) : 𝔯.diag p = 𝔯.diag q := by
  rw [show p = q from funext₂ fun s b => propext (h s b)]
theorem diag_comm (p q) : 𝔯.diag p * 𝔯.diag q = 𝔯.diag q * 𝔯.diag p := blk_comm fun _ => pj_comm _ _
theorem diag_sum {ι : Type} (t : Finset ι) {p : ι → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop}
    (h : ∀ i ∈ t, ∀ j ∈ t, ∀ s b, p i s b → p j s b → i = j) :
    ∑ i ∈ t, 𝔯.diag (p i) = 𝔯.diag fun s b => ∃ i ∈ t, p i s b := by
  simp only [diag, blk_sum]
  exact congrArg blk (funext fun n => pj_sum t fun i a j b => h i a j b n.2)
theorem diag_true : 𝔯.diag (fun _ _ => True) = 1 := by
  rw [diag, pj_true fun _ => trivial]; rfl
theorem diag_false : 𝔯.diag (fun _ _ => False) = 0 := by
  rw [diag, pj_false fun _ => not_false]; rfl

omit 𝔯 in
theorem get_put (j : Fin 𝕊.k) (v : 𝕊.Val) (s) : get j (put j v s) = s := by simp [Sets.get, put]
omit 𝔯 in
theorem put_put (j : Fin 𝕊.k) (v : 𝕊.Val) (s s') : put j (put j v s) s' = put j v s' := by simp [put]; rfl
omit 𝔯 in
theorem put_get (j : Fin 𝕊.k) (v : 𝕊.Val) : put j v (get j v) = v := by
  obtain ⟨a, b, c⟩ := v; simp [Sets.get, put]; rfl
/-- The basis state with the part (o, ω_j) of the cell z replaced by s. -/
def re (j : Fin 𝕊.k) (z : 𝕊.Pt) (s : 𝕊.O × 𝕊.Ω) (b : 𝔯.Bs) : 𝔯.Bs := (b.1, Function.update b.2 z (put j (b.2 z) s))
theorem get_re (j z s b) : get j ((𝔯.re j z s b).2 z) = s := by simp [re, get_put]
theorem re_re (j z s s' b) : 𝔯.re j z s' (𝔯.re j z s b) = 𝔯.re j z s' b := by simp [re, put_put]
theorem re_get (j z b) : 𝔯.re j z (get j (b.2 z)) b = b := by simp [re, put_get]
theorem swap_ap (j y) (ξ : 𝔯.X) (n b) : 𝔯.swap j y ξ n b
    = ξ (n.1, get j (b.2 (pt (Fin.last _) y))) (𝔯.re j (pt (Fin.last _) y) n.2 b) := rfl
theorem swap_swap (j y) : 𝔯.swap j y * 𝔯.swap j y = 1 := LinearMap.ext fun ξ => PiLp.ext fun n => PiLp.ext fun b => by
  simp only [Module.End.mul_apply, swap_ap, get_re, re_re, re_get, Module.End.one_apply]
theorem swap_sym (j y) : (𝔯.swap j y).IsSymmetric := fun x x' => by
  let s : 𝔯.N × 𝔯.Bs → 𝔯.N × 𝔯.Bs := fun p =>
    ((p.1.1, get j (p.2.2 (pt (Fin.last _) y))), 𝔯.re j (pt (Fin.last _) y) p.1.2 p.2)
  have hs : Function.Involutive s := fun p => by simp only [s, get_re, re_re, re_get]
  simp only [PiLp.inner_apply, swap_ap]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hs.toPerm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.Involutive.coe_toPerm, s, get_re, re_re, re_get]
theorem swap_uni (j y) : Uni (𝔯.swap j y) := by constructor <;> rw [sym_adj (𝔯.swap_sym j y), swap_swap]
theorem swap_diag (j y p) : 𝔯.swap j y * 𝔯.diag p
    = (𝔯.diag fun s b => p (get j (b.2 (pt (Fin.last _) y))) (𝔯.re j (pt (Fin.last _) y) s b)) * 𝔯.swap j y :=
  LinearMap.ext fun ξ => PiLp.ext fun n => PiLp.ext fun b => by
    simp only [Module.End.mul_apply, swap_ap, diag_ap]
theorem diag_swap (j y p) : 𝔯.diag p * 𝔯.swap j y
    = 𝔯.swap j y * 𝔯.diag fun s b => p (get j (b.2 (pt (Fin.last _) y))) (𝔯.re j (pt (Fin.last _) y) s b) := by
  simp only [swap_diag, get_re, re_re, re_get]
theorem plusI_ap (ξ : 𝔯.X) (n) : 𝔯.plusI ξ n = ((𝔯.𝒜.q + 1 : ℂ))⁻¹ • ∑ i, ξ (i, n.2) := rfl
theorem plusI_fix {ξ : 𝔯.X} (h : ∀ i i' s, ξ (i, s) = ξ (i', s)) : 𝔯.plusI ξ = ξ := PiLp.ext fun n => by
  have c : (𝔯.𝒜.q + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero _
  rw [plusI_ap, sum_congr rfl fun i _ => h i n.1 n.2, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  push_cast; rw [inv_mul_cancel₀ c, one_smul]
theorem plusI_proj : Proj 𝔯.plusI := by
  refine ⟨fun x y => ?_, LinearMap.ext fun ξ => 𝔯.plusI_fix fun _ _ _ => rfl⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [plusI_ap, inner_smul_left, inner_smul_right, sum_inner, inner_sum, Fintype.sum_prod_type, map_inv₀, map_add,
    map_natCast, map_one, mul_sum]
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_comm
theorem plusI_diag (p) : 𝔯.diag p * 𝔯.plusI = 𝔯.plusI * 𝔯.diag p := LinearMap.ext fun ξ => PiLp.ext fun n => by
  show pj (p n.2) (_ • ∑ i, ξ (i, n.2)) = _ • ∑ i, pj (p n.2) (ξ (i, n.2))
  rw [map_smul, map_sum]
theorem fwd_uni : Uni 𝔯.fwd := blk_uni fun _ => 𝔯.rest_uni _
theorem fwd_tab (t : 𝕊.O × 𝕊.Ω → (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun s b => t s b.2) * 𝔯.fwd = 𝔯.fwd * 𝔯.diag fun s b => t s b.2 := blk_comm fun n => 𝔯.rest_tab _ (t n.2)
theorem fwd'_uni (j y) : Uni (𝔯.fwd' j y) := ((𝔯.swap_uni j y).mul 𝔯.fwd_uni).mul (𝔯.swap_uni j y)
theorem swap_conj (j y p) (G : 𝔯.X →ₗ[ℂ] 𝔯.X)
    (h : (𝔯.diag fun s b => p (get j (b.2 (pt (Fin.last _) y))) (𝔯.re j (pt (Fin.last _) y) s b)) * G
      = G * 𝔯.diag fun s b => p (get j (b.2 (pt (Fin.last _) y))) (𝔯.re j (pt (Fin.last _) y) s b)) :
    𝔯.diag p * (𝔯.swap j y * G * 𝔯.swap j y) = 𝔯.swap j y * G * 𝔯.swap j y * 𝔯.diag p := by
  rw [mul_assoc _ (𝔯.swap j y) (𝔯.diag p), swap_diag, ← mul_assoc, ← mul_assoc, 𝔯.diag_swap j y p, mul_assoc (𝔯.swap j y), h]
  simp only [mul_assoc]
theorem fwd'_tab (j y) (t : 𝕊.O × 𝕊.Ω → (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun s b => t s b.2) * 𝔯.fwd' j y = 𝔯.fwd' j y * 𝔯.diag fun s b => t s b.2 :=
  𝔯.swap_conj j y _ _ (𝔯.fwd_tab fun s g => t (get j (g (pt (Fin.last _) y)))
    (Function.update g (pt (Fin.last _) y) (put j (g (pt (Fin.last _) y)) s)))
theorem inner_diag (j y p) (G : 𝔯.X →ₗ[ℂ] 𝔯.X) (h : ∀ p, 𝔯.diag p * G = G * 𝔯.diag p) :
    𝔯.diag p * (𝔯.swap j y * G * 𝔯.swap j y) = 𝔯.swap j y * G * 𝔯.swap j y * 𝔯.diag p := 𝔯.swap_conj j y p G (h _)
theorem acc_diag (q p) : 𝔯.diag p * (𝔯.diag q * 𝔯.plusI) = 𝔯.diag q * 𝔯.plusI * 𝔯.diag p :=
  Commute.mul_right (𝔯.diag_comm p q) (𝔯.plusI_diag p)
theorem second_diag (j y p) : 𝔯.second j y * 𝔯.diag p = 𝔯.diag p * 𝔯.second j y :=
  (Commute.mul_right (𝔯.diag_comm p _) (𝔯.inner_diag j y p _ (𝔯.acc_diag _))).symm
theorem second_proj (j y) : Proj (𝔯.second j y) := by
  refine (𝔯.diag_proj _).mul ?_ (𝔯.inner_diag j y _ _ (𝔯.acc_diag _))
  simpa only [sym_adj (𝔯.swap_sym j y)] using
    proj_conj (𝔯.swap_uni j y) ((𝔯.diag_proj _).mul 𝔯.plusI_proj (𝔯.plusI_diag _))
/-- The projectors D and E of a fork. -/
def forkD (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X :=
  𝔯.fwd† ∘ₗ 𝔯.anc ∘ₗ 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) ∘ₗ 𝔯.anc† ∘ₗ 𝔯.fwd
def forkE (j : Fin 𝕊.k) (y : 𝕊.Head) : 𝔯.X →ₗ[ℂ] 𝔯.X := (𝔯.fwd' j y)† * 𝔯.second j y * 𝔯.fwd' j y
theorem Amp_eq (j y) : 𝔯.Amp j y = 𝔯.fwd' j y * amp 𝔯.τ1 𝔯.β1 (𝔯.forkD y) (𝔯.forkE j y) * 𝔯.fwd† := rfl
theorem forkD_eq (y) : 𝔯.forkD y = 𝔯.fwd† * (𝔯.anc ∘ₗ 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) ∘ₗ 𝔯.anc†) * 𝔯.fwd :=
  LinearMap.ext fun _ => rfl
theorem forkD_proj (y) : Proj (𝔯.forkD y) := by
  rw [forkD_eq]; exact proj_conj 𝔯.fwd_uni (proj_iso 𝔯.anc_iso (𝔯.accAt_proj _ _))
theorem forkE_proj (j y) : Proj (𝔯.forkE j y) := proj_conj (𝔯.fwd'_uni j y) (𝔯.second_proj j y)
theorem Amp_uni (j y) : Uni (𝔯.Amp j y) :=
  ((𝔯.fwd'_uni j y).mul (amp_uni (𝔯.forkD_proj y) (𝔯.forkE_proj j y) _ _)).mul 𝔯.fwd_uni.adj
theorem anc_diag (p : 𝔯.Bs → Prop) : 𝔯.anc† ∘ₗ (𝔯.diag fun _ => p) = pj p ∘ₗ 𝔯.anc† := by
  have := congrArg LinearMap.adjoint (𝔯.diag_anc p)
  rwa [LinearMap.adjoint_comp, LinearMap.adjoint_comp, sym_adj (𝔯.diag_proj _).sym, sym_adj (pj_proj _).sym] at this
/-- Amp_j is diagonal in the table. -/
theorem Amp_tab (j y) (t : (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun _ b => t b.2) * 𝔯.Amp j y = 𝔯.Amp j y * 𝔯.diag fun _ b => t b.2 := by
  have a := 𝔯.fwd_tab fun _ => t
  have a' := comm_adj (𝔯.diag_proj _).sym a
  have b := 𝔯.fwd'_tab j y fun _ => t
  refine Commute.mul_right (Commute.mul_right b (amp_comm ?_ ?_ _ _)) a'
  · show _ * 𝔯.forkD y = 𝔯.forkD y * _
    rw [forkD_eq]
    refine Commute.mul_right (Commute.mul_right a' (LinearMap.ext fun x => ?_)) a
    have c := fun v => LinearMap.congr_fun (𝔯.diag_anc fun b => t b.2) v
    have d := fun v => LinearMap.congr_fun (𝔯.anc_diag fun b => t b.2) v
    simp only [LinearMap.comp_apply] at c d
    simp only [Module.End.mul_apply, LinearMap.comp_apply, c, d]
    exact congrArg 𝔯.anc (LinearMap.congr_fun (pj_comm _ _) _)
  · exact Commute.mul_right (Commute.mul_right (comm_adj (𝔯.diag_proj _).sym b) (𝔯.second_diag j y _).symm) b
/-- What E'_j guarantees: the outputs are an accepted proof at y, under the table with the second seed. -/
def Forked (j : Fin 𝕊.k) (y : 𝕊.Head) (s : 𝕊.O × 𝕊.Ω) (b : 𝔯.Bs) : Prop :=
  𝔯.P.cls ((b.2 (pt (Fin.last _) y)).2.2 j) ≠ 𝔯.P.cls s.2 ∧ (𝔯.out b.1).1 = y ∧
    𝔯.good (b.1, Function.update b.2 (pt (Fin.last _) y) (put j (b.2 (pt (Fin.last _) y)) s))
theorem second_forked (j y) : 𝔯.second j y * 𝔯.diag (𝔯.Forked j y) = 𝔯.second j y := by
  rw [second_diag, second, ← mul_assoc (𝔯.swap j y), swap_diag]
  simp only [← mul_assoc]
  rw [diag_mul, diag_mul, diag_mul]
  congr 3
  exact 𝔯.diag_congr fun s b => ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.2, h.2.1⟩, h.1⟩, h.2⟩⟩
theorem fork_proj (j y p) : Proj (𝔯.fork j y p) :=
  proj_conj (𝔯.Amp_uni j y) ((𝔯.second_proj j y).mul (𝔯.diag_proj p) (𝔯.second_diag j y p))
theorem fork_mul (j y p q) : 𝔯.fork j y p * 𝔯.fork j y q = 𝔯.fork j y fun s b => p s b ∧ q s b := by
  have e : 𝔯.second j y * 𝔯.diag p * (𝔯.second j y * 𝔯.diag q) = 𝔯.second j y * 𝔯.diag fun s b => p s b ∧ q s b := by
    rw [mul_assoc, ← mul_assoc (𝔯.diag p), ← second_diag, mul_assoc, diag_mul, ← mul_assoc, (𝔯.second_proj j y).idem]
  rw [fork, fork, fork, ← e]
  simp only [mul_assoc]
  rw [← mul_assoc (𝔯.Amp j y), (𝔯.Amp_uni j y).right, one_mul]
theorem fork_sum {ι : Type} (t : Finset ι) (j y) {p : ι → 𝕊.O × 𝕊.Ω → 𝔯.Bs → Prop}
    (h : ∀ i ∈ t, ∀ i' ∈ t, ∀ s b, p i s b → p i' s b → i = i') :
    ∑ i ∈ t, 𝔯.fork j y (p i) = 𝔯.fork j y fun s b => ∃ i ∈ t, p i s b := by
  simp only [fork, ← sum_mul, ← mul_sum, 𝔯.diag_sum t h]
theorem fork_tab (j y p) (t : (𝕊.Pt → 𝕊.Val) → Prop) :
    (𝔯.diag fun _ b => t b.2) * 𝔯.fork j y p = 𝔯.fork j y p * 𝔯.diag fun _ b => t b.2 :=
  Commute.mul_right (Commute.mul_right (comm_adj (𝔯.diag_proj _).sym (𝔯.Amp_tab j y t))
    (Commute.mul_right (𝔯.second_diag j y _).symm (𝔯.diag_comm _ _))) (𝔯.Amp_tab j y t)
theorem fork_congr (j y) {p q} (t : (𝕊.Pt → 𝕊.Val) → Prop) (h : ∀ s b, 𝔯.Forked j y s b → t b.2 → (p s b ↔ q s b)) :
    𝔯.fork j y p * (𝔯.diag fun _ b => t b.2) = 𝔯.fork j y q * 𝔯.diag fun _ b => t b.2 := by
  have e : ∀ p, 𝔯.fork j y p * (𝔯.diag fun _ b => t b.2) = (𝔯.Amp j y)† * (𝔯.second j y *
      𝔯.diag fun s b => 𝔯.Forked j y s b ∧ p s b ∧ t b.2) * 𝔯.Amp j y := fun p => by
    rw [fork, mul_assoc, ← Amp_tab, ← diag_mul, ← diag_mul, ← mul_assoc (𝔯.second j y), second_forked]
    simp only [mul_assoc]
  rw [e, e, 𝔯.diag_congr (q := fun s b => 𝔯.Forked j y s b ∧ q s b ∧ t b.2) fun s b =>
    and_congr_right fun a => and_congr_left fun c => h s b a c]

/-- The projector P_y on the uniform state of the part (o, ω_j) of a cell. -/
def _root_.LatticeFold.partAvg (j : Fin 𝕊.k) : Matrix 𝕊.Val 𝕊.Val ℂ :=
  Matrix.of fun v v' => if v' = put j v (get j v') then (Fintype.card (𝕊.O × 𝕊.Ω) : ℂ)⁻¹ else 0
omit 𝔯 in
theorem part_sum (j : Fin 𝕊.k) (v : 𝕊.Val) (F : 𝕊.Val → ℂ) :
    ∑ v', partAvg j v v' * F v' = (Fintype.card (𝕊.O × 𝕊.Ω) : ℂ)⁻¹ * ∑ s, F (put j v s) := by
  simp only [partAvg, Matrix.of_apply, ite_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  exact sum_nbij' (get j) (put j v) (by simp) (fun s _ => by simp [get_put]) (fun _ h => (mem_filter.1 h).2.symm)
    (fun s _ => get_put j v s) fun _ h => by rw [← (mem_filter.1 h).2]
omit 𝔯 in
theorem card_ne : (Fintype.card (𝕊.O × 𝕊.Ω) : ℂ) ≠ 0 :=
  haveI : Nonempty 𝕊.O := ⟨𝕊.o0⟩
  Nat.cast_ne_zero.2 Fintype.card_ne_zero
omit 𝔯 in
theorem part_rows (j : Fin 𝕊.k) (v : 𝕊.Val) : ∑ v', partAvg j v v' = 1 := by
  have := part_sum j v fun _ => 1
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at this
  rw [this, inv_mul_cancel₀ card_ne]
theorem part_ap (j z) (x : 𝔯.S0) (b) : (cell z (partAvg j) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0) x b
    = (Fintype.card (𝕊.O × 𝕊.Ω) : ℂ)⁻¹ * ∑ s, x (𝔯.re j z s b) := (cell_ap _ _ _ _).trans (part_sum _ _ _)
theorem re_o (j z s b) : ((𝔯.re j z s b).2 z).2.1 = s.1 := congrArg Prod.fst (𝔯.get_re j z s b)
theorem re_seed (j z s b) : ((𝔯.re j z s b).2 z).2.2 j = s.2 := congrArg Prod.snd (𝔯.get_re j z s b)
include 𝔯 in
theorem part_proj (j z) : Proj (cell z (partAvg j) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0) := by
  refine ⟨cell_sym z fun v v' => ?_, LinearMap.ext fun x => PiLp.ext fun b => ?_⟩
  · have e : ∀ v v' : 𝕊.Val, v' = put j v (get j v') → v = put j v' (get j v) := fun v v' h => by rw [h, put_put, put_get]
    simp only [partAvg, Matrix.of_apply, show v' = put j v (get j v') ↔ v = put j v' (get j v) from ⟨e _ _, e _ _⟩]
    split_ifs <;> simp
  · simp only [Module.End.mul_apply, 𝔯.part_ap, re_re, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ card_ne]

theorem acc_fix {z} {u : 𝔯.S0} (hu : 𝔯.accAt (Fin.last _) z u = u) {p : 𝔯.Bs → Prop}
    (h : ∀ b, 𝔯.good b → pt (Fin.last _) (𝔯.out b.1).1 = z → p b) : pj p u = u := by
  rw [← hu, ← Module.End.mul_apply, accAt, pj_mul_of' fun b k => h b k.1 k.2]
theorem back_fix {z} {u : 𝔯.S0} (hu : 𝔯.accAt (Fin.last _) z u = u) (i) {t : (𝕊.Pt → 𝕊.Val) → Prop}
    (h : ∀ b, 𝔯.good b → pt (Fin.last _) (𝔯.out b.1).1 = z → t b.2) :
    pj (fun b : 𝔯.Bs => t b.2) ((𝔯.rest i)† u) = (𝔯.rest i)† u := by
  rw [← Module.End.mul_apply, comm_adj (pj_proj _).sym (𝔯.rest_tab i t), Module.End.mul_apply, 𝔯.acc_fix hu h]
theorem back_ap (u : 𝔯.S0) (n) : 𝔯.fwd† (𝔯.anc u) n = (𝔯.amp0 n.2 : ℂ) • (𝔯.rest n.1)† u := by
  rw [fwd, adj_blk, blk_ap, anc_ap, map_smul]
/-- The rate on the part (o, ω_j), as the overlap of the rewound state with its swap. -/
theorem swap_rate (j y) {u : 𝔯.S0} (hu : 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) u = u) :
    ev (𝔯.swap j y) (𝔯.fwd† (𝔯.anc u))
      = Fintype.card 𝕊.O * ev (𝔯.rate (Fin.last _) (pt (Fin.last _) y) (partAvg j)) u := by
  have cΩ : (Fintype.card 𝕊.Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have cO : (Fintype.card 𝕊.O : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ ⟨𝕊.o0⟩)
  have cq : (𝔯.𝒜.q + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero _
  have z : ∀ i b, (b.2 (pt (Fin.last _) y)).2.1 ≠ 𝕊.o0 → (𝔯.rest i)† u b = 0 := fun i b k => by
    rw [← 𝔯.back_fix hu i (t := fun g => (g (pt (Fin.last _) y)).2.1 = 𝕊.o0) fun b g e => e ▸ g.1.2.1, pj_ap, if_neg k]
  rw [rate, ev_sandwich (𝔯.accAt_proj _ _).sym, hu, ev, ev, ← Complex.re_ofReal_mul, LinearMap.smul_apply,
    LinearMap.sum_apply, inner_smul_right, inner_sum, PiLp.inner_apply, Fintype.sum_prod_type, mul_sum, mul_sum]
  congr 1; refine sum_congr rfl fun i _ => ?_
  rw [show fr (𝔯.rest i) (cell (pt (Fin.last _) y) (partAvg j)) u
    = 𝔯.rest i ((cell (pt (Fin.last _) y) (partAvg j) : 𝔯.S0 →ₗ[ℂ] 𝔯.S0) ((𝔯.rest i)† u)) from rfl,
    ← LinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp only [PiLp.inner_apply, swap_ap, back_ap, part_ap, PiLp.smul_apply, RCLike.inner_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  by_cases k : (b.2 (pt (Fin.last _) y)).2.1 = 𝕊.o0; swap
  · simp [z i b k]
  by_cases k' : s.1 = 𝕊.o0; swap
  · rw [z i (𝔯.re j _ s b) (by rwa [re_o])]; simp
  have a : (𝔯.amp0 (get j (b.2 (pt (Fin.last _) y))) : ℂ) * 𝔯.amp0 s = ((𝔯.𝒜.q + 1) * Fintype.card 𝕊.Ω : ℂ)⁻¹ := by
    have := 𝔯.amp0_sq s
    rw [if_pos k'] at this
    rw [show 𝔯.amp0 (get j (b.2 (pt (Fin.last _) y))) = 𝔯.amp0 s by simp [amp0, Sets.get, k, k'], ← Complex.ofReal_mul,
      ← sq, this]; push_cast; rfl
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, a, Fintype.card_prod]
  push_cast; field_simp

theorem same_le (j) (z : 𝕊.Pt) (u : 𝔯.S0) :
    ‖(𝔯.diag fun s b => 𝔯.P.ok s.2 ∧ 𝔯.P.cls s.2 = 𝔯.P.cls ((b.2 z).2.2 j)) (𝔯.anc u)‖ ^ 2 ≤ μ0 * ‖u‖ ^ 2 := by
  have cΩ : (0 : ℝ) < Fintype.card 𝕊.Ω := Nat.cast_pos.2 Fintype.card_pos
  rw [reg_norm, reg_norm u, mul_sum]
  simp only [reg_norm (ι := 𝔯.Bs), diag_ap, anc_ap, PiLp.smul_apply]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have : ∀ n : 𝔯.N, ‖if 𝔯.P.ok n.2.2 ∧ 𝔯.P.cls n.2.2 = 𝔯.P.cls ((b.2 z).2.2 j) then (𝔯.amp0 n.2 : ℂ) • u b else 0‖ ^ 2
      = if n.2.1 = 𝕊.o0 then (if 𝔯.P.ok n.2.2 ∧ 𝔯.P.cls n.2.2 = 𝔯.P.cls ((b.2 z).2.2 j) then
        ((𝔯.𝒜.q + 1) * Fintype.card 𝕊.Ω : ℝ)⁻¹ * ‖u b‖ ^ 2 else 0) else 0 := fun n => by
    by_cases k : 𝔯.P.ok n.2.2 ∧ 𝔯.P.cls n.2.2 = 𝔯.P.cls ((b.2 z).2.2 j)
    · rw [if_pos k, if_pos k, nsmul, amp0_sq, ite_mul, zero_mul]
    · simp [k]
  refine le_of_eq_of_le (sum_congr rfl fun n _ => Eq.trans (by congr!) (this n)) ?_
  simp only [Fintype.sum_prod_type, sum_comm (γ := 𝕊.O), sum_ite_eq', mem_univ, if_true]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter]
  have := mul_le_mul_of_nonneg_right (𝔯.P.small (𝔯.P.cls ((b.2 z).2.2 j))) (sq_nonneg ‖u b‖)
  push_cast
  refine le_of_eq_of_le (by field_simp) ((div_le_iff₀ cΩ).2 (this.trans_eq (by ring)))

theorem pt_inj {y y' : 𝕊.Head} (h : pt (Fin.last _) y = pt (Fin.last _) y') : y = y' := by
  have a := congrArg (·.2.1) h
  have b := congrArg (·.2.2) h
  exact Prod.ext a (funext fun i => by simpa [pt, Fin.le_last] using congrFun b i)
theorem accAt_last (y) : 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) = pj fun b => 𝔯.good b ∧ (𝔯.out b.1).1 = y :=
  pj_congr fun _ => and_congr_right fun _ => ⟨pt_inj, fun e => e ▸ rfl⟩

/-- The rate is small unless a second challenge from another class is answered. -/
theorem rate_le (j y) {u : 𝔯.S0} (hu : 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) u = u) :
    Fintype.card 𝕊.O * ev (𝔯.rate (Fin.last _) (pt (Fin.last _) y) (partAvg j)) u
      ≤ μ0 * ‖u‖ ^ 2 + ‖𝔯.forkE j y (𝔯.fwd† (𝔯.anc u))‖ * ‖u‖ := by
  rw [← 𝔯.swap_rate j y hu]
  set ξ := 𝔯.fwd† (𝔯.anc u) with hξ
  set z := pt (Fin.last 𝕊.r) y with hz
  have nξ : ‖ξ‖ = ‖u‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
    rw [hξ, 𝔯.fwd_uni.adj.norm, anc_norm])
  have sw : ∀ x, 𝔯.swap j y (𝔯.swap j y x) = x := fun x => LinearMap.congr_fun (𝔯.swap_swap j y) x
  have nsw : ∀ x, ‖𝔯.swap j y x‖ = ‖x‖ := fun x => (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((𝔯.swap_uni j y).norm x)
  have fξ : 𝔯.fwd ξ = 𝔯.anc u := LinearMap.congr_fun 𝔯.fwd_uni.right _
  have tb : ∀ (t : 𝕊.O × 𝕊.Ω → (𝕊.Pt → 𝕊.Val) → Prop) x, (𝔯.diag fun s b => t s b.2) (𝔯.fwd† x)
      = 𝔯.fwd† ((𝔯.diag fun s b => t s b.2) x) := fun t x =>
    LinearMap.congr_fun (comm_adj (𝔯.diag_proj _).sym (𝔯.fwd_tab t)) x
  have da : ∀ p, (𝔯.diag fun _ => p) (𝔯.anc u) = 𝔯.anc (pj p u) := fun p => LinearMap.congr_fun (𝔯.diag_anc p) u
  have okξ : (𝔯.diag fun _ b => 𝔯.P.ok ((b.2 z).2.2 j)) ξ = ξ := by
    rw [hξ, tb fun _ g => 𝔯.P.ok ((g z).2.2 j), da, 𝔯.acc_fix hu fun b g e => e ▸ g.1.2.2.1 j]
  have hS : 𝔯.forkE j y (𝔯.swap j y ξ) = (𝔯.diag fun s b => 𝔯.P.cls ((b.2 z).2.2 j) ≠ 𝔯.P.cls s.2) (𝔯.swap j y ξ) := by
    have c := fun x => LinearMap.congr_fun (comm_adj (𝔯.diag_proj _).sym
      (𝔯.fwd'_tab j y fun s g => 𝔯.P.cls ((g z).2.2 j) ≠ 𝔯.P.cls s.2)) x
    simp only [Module.End.mul_apply] at c
    have f : (𝔯.fwd' j y)† = 𝔯.swap j y * 𝔯.fwd† * 𝔯.swap j y := by
      rw [fwd', adj_mul, adj_mul, sym_adj (𝔯.swap_sym j y), mul_assoc]
    simp only [forkE, second, Module.End.mul_apply]
    rw [← c, f]
    simp only [fwd', Module.End.mul_apply, sw, fξ]
    rw [𝔯.plusI_fix (ξ := 𝔯.anc u) fun _ _ _ => rfl, da, ← accAt_last, hu]
  set R := 𝔯.diag fun s b => 𝔯.P.ok s.2 ∧ 𝔯.P.ok ((b.2 z).2.2 j) ∧ 𝔯.P.cls s.2 = 𝔯.P.cls ((b.2 z).2.2 j) with hR
  have Rs : ∀ x, R (𝔯.swap j y x) = 𝔯.swap j y (R x) := fun x => by
    rw [← Module.End.mul_apply, hR, diag_swap, Module.End.mul_apply]
    refine congrArg (𝔯.swap j y) (LinearMap.congr_fun (𝔯.diag_congr fun s b => ?_) x)
    rw [← hz, re_seed]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  have split : (𝔯.diag fun _ b => 𝔯.P.ok ((b.2 z).2.2 j)) (𝔯.swap j y ξ) = R (𝔯.swap j y ξ)
      + (𝔯.diag fun _ b => 𝔯.P.ok ((b.2 z).2.2 j)) (𝔯.forkE j y (𝔯.swap j y ξ)) := by
    rw [hS]
    refine PiLp.ext fun n => PiLp.ext fun b => ?_
    have o : ¬ 𝔯.P.ok n.2.2 → 𝔯.swap j y ξ n b = 0 := fun k => by
      rw [swap_ap, ← okξ, diag_ap, if_neg (by rwa [← hz, re_seed])]
    simp only [hR, PiLp.add_apply, diag_ap]
    by_cases a : 𝔯.P.ok n.2.2 <;> by_cases c : 𝔯.P.ok ((b.2 z).2.2 j) <;>
      by_cases d : 𝔯.P.cls n.2.2 = 𝔯.P.cls ((b.2 z).2.2 j) <;> simp [a, c, d, o, eq_comm]
  have Rle : ‖R ξ‖ ^ 2 ≤ μ0 * ‖u‖ ^ 2 := by
    refine le_trans ((𝔯.diag_proj _).le_of (𝔯.diag_proj fun s b => 𝔯.P.ok s.2 ∧ 𝔯.P.cls s.2 = 𝔯.P.cls ((b.2 z).2.2 j))
      ((𝔯.diag_mul _ _).trans (𝔯.diag_congr fun s b => ⟨And.right, fun h => ⟨⟨h.1, h.2.2⟩, h⟩⟩)) ξ) ?_
    rw [hξ, tb fun s g => 𝔯.P.ok s.2 ∧ 𝔯.P.cls s.2 = 𝔯.P.cls ((g z).2.2 j), 𝔯.fwd_uni.adj.norm]
    exact 𝔯.same_le j z u
  have pR : Proj R := 𝔯.diag_proj _
  have e1 : ev (𝔯.swap j y) ξ = (⟪R ξ, 𝔯.swap j y (R ξ)⟫_ℂ).re + (⟪𝔯.forkE j y ξ, 𝔯.swap j y ξ⟫_ℂ).re := by
    rw [ev, ← Rs, pR.sym, pR.ap, (𝔯.forkE_proj j y).sym]
    conv_lhs => rw [← congrArg (⟪·, 𝔯.swap j y ξ⟫_ℂ) okξ, (𝔯.diag_proj _).sym, split, inner_add_right,
      ← (𝔯.diag_proj _).sym ξ (𝔯.forkE j y _), okξ]
    rfl
  have a := re_le (R ξ) (𝔯.swap j y (R ξ))
  have b := re_le (𝔯.forkE j y ξ) (𝔯.swap j y ξ)
  rw [nsw] at a b
  rw [e1, ← nξ] at *
  nlinarith

/-- A pair from one state: an accepted u that overlaps φ fully and seldom answers a second challenge has little weight. -/
theorem pair_bound (j y) {u : 𝔯.S0} (hu : 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) u = u) {t : ℝ} (t0 : 0 ≤ t)
    (hφ : ‖u‖ ^ 2 ≤ ‖⟪u, 𝔯.𝒜.φ⟫_ℂ‖) (ht : ‖𝔯.forkE j y (𝔯.fwd† (𝔯.anc u))‖ ≤ t * ‖u‖) (μ : 0 ≤ μ0) :
    ‖u‖ ^ 2 ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass (pt (Fin.last _) y) * ((μ0 + t) / Fintype.card 𝕊.O) := by
  have cO : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨𝕊.o0⟩)
  have m := 𝔯.mass_nn (pt (Fin.last _) y)
  have a := 𝔯.mass_bound _ _ (𝔯.part_proj j _) (part_rows j) hu
  have b : ev (𝔯.rate (Fin.last _) (pt (Fin.last _) y) (partAvg j)) u ≤ (μ0 + t) / Fintype.card 𝕊.O * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' cO]
    nlinarith [𝔯.rate_le j y hu, mul_le_mul_of_nonneg_right ht (norm_nonneg u)]
  rcases (sq_nonneg ‖u‖).eq_or_lt with z | z
  · rw [← z]; positivity
  refine le_of_mul_le_mul_right ?_ z
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (show 0 ≤ 4 * ((𝔯.𝒜.q : ℝ) + 1) by positivity)) m
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) hφ 2]

include 𝔯 in
theorem μ0_nn : 0 ≤ μ0 := by
  have := (Nat.cast_nonneg _).trans (𝔯.P.small (𝔯.P.cls (Classical.arbitrary _)))
  exact nonneg_of_mul_nonneg_left this (Nat.cast_pos.2 Fintype.card_pos)
/-- The rewound accepting state at y. -/
def rewound (y : 𝕊.Head) : 𝔯.X := 𝔯.fwd† (𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) 𝔯.𝒜.φ))
theorem forkD_back (y) (u : 𝔯.S0) :
    𝔯.forkD y (𝔯.fwd† (𝔯.anc u)) = 𝔯.fwd† (𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) u)) := by
  have a : 𝔯.fwd (𝔯.fwd† (𝔯.anc u)) = 𝔯.anc u := LinearMap.congr_fun 𝔯.fwd_uni.right _
  have b : 𝔯.anc† (𝔯.anc u) = u := LinearMap.congr_fun 𝔯.anc_iso _
  simp only [forkD, LinearMap.comp_apply, a, b]
theorem forkD_rewound (y) : 𝔯.forkD y (𝔯.rewound y) = 𝔯.rewound y := by
  rw [rewound, forkD_back, (𝔯.accAt_proj _ _).ap]
/-- The weight of the rewound state on eigenvalues of DED below t². -/
theorem low_weight (j y) {t : ℝ} (t0 : 0 ≤ t) :
    ∑ i with el (sandwich_sym (𝔯.forkD_proj y) (𝔯.forkE_proj j y)) i < t ^ 2,
      co (sandwich_sym (𝔯.forkD_proj y) (𝔯.forkE_proj j y)) (𝔯.rewound y) i
      ≤ 4 * (𝔯.𝒜.q + 1) * 𝔯.mass (pt (Fin.last _) y) * ((μ0 + t) / Fintype.card 𝕊.O) := by
  have hD := 𝔯.forkD_proj y
  have hS := 𝔯.forkE_proj j y
  set hX := sandwich_sym hD hS
  obtain ⟨G, hG⟩ := exists_fn hX fun σ => ((if σ < t ^ 2 then 1 else 0 : ℝ) : ℂ)
  have cf : ∀ i, ‖((if el hX i < t ^ 2 then 1 else 0 : ℝ) : ℂ)‖ ^ 2 = if el hX i < t ^ 2 then 1 else 0 := fun i => by
    split_ifs <;> simp
  have n1 := hG.norm hX (𝔯.rewound y)
  have n2 := hG.ev hX (𝔯.rewound y)
  simp only [cf] at n1
  obtain ⟨w, hw⟩ := hG.inv hX (LinearMap.range (𝔯.forkD y)) (fun v _ => ⟨_, rfl⟩) _ ⟨_, 𝔯.forkD_rewound y⟩
  set u := 𝔯.accAt (Fin.last _) (pt (Fin.last _) y) (𝔯.anc† (𝔯.fwd w)) with hu
  have e : G (𝔯.rewound y) = 𝔯.fwd† (𝔯.anc u) := hw.symm
  have nu : ‖G (𝔯.rewound y)‖ ^ 2 = ‖u‖ ^ 2 := by rw [e, 𝔯.fwd_uni.adj.norm, anc_norm]
  have pu := (𝔯.accAt_proj (Fin.last _) (pt (Fin.last _) y)).ap (𝔯.anc† (𝔯.fwd w))
  rw [sum_filter]
  simp only [ite_mul, one_mul, zero_mul] at n1 n2
  rw [← n1, nu]
  refine 𝔯.pair_bound j y pu t0 ?_ ?_ 𝔯.μ0_nn
  · have a : 𝔯.fwd (𝔯.fwd† (𝔯.anc u)) = 𝔯.anc u := LinearMap.congr_fun 𝔯.fwd_uni.right _
    have b : 𝔯.anc† (𝔯.anc u) = u := LinearMap.congr_fun 𝔯.anc_iso _
    rw [← nu, n1, ← n2, ev, e, rewound, LinearMap.adjoint_inner_left, a, ← LinearMap.adjoint_inner_right, b,
      (𝔯.accAt_proj _ _).sym, pu, re_symm]
    exact Complex.re_le_norm _
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have d : 𝔯.forkD y (G (𝔯.rewound y)) = G (𝔯.rewound y) := by rw [← hw, hD.ap]
    rw [← e, ← hS.ev_eq, ← d, ← ev_sandwich hD.sym, isFn_self.ev hX, mul_pow, ← nu, ← sum_co hX, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hG.co hX, cf]
    split_ifs with k
    · exact mul_le_mul_of_nonneg_right k.le (mul_nonneg zero_le_one (co_nonneg _ _ _))
    · simp
variable {𝔯}
theorem fork_weight (h : 𝔯.Sane) {τ : ℝ} (τ0 : 0 < τ) (hτ : 𝔯.τ1 = (8 * Fintype.card 𝕊.O * τ) ^ 2)
    (hμ : μ0 ≤ Fintype.card 𝕊.O * τ) (j) :
    ∑ y : 𝕊.Head, ‖(𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
      - 𝔯.fork j y (fun _ _ => True) ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1))‖ ^ 2
      ≤ 9 * 𝔯.a * τ + 𝔯.β1 * ‖pj 𝔯.good 𝔯.𝒜.φ‖ ^ 2 := by
  have cO : (0 : ℝ) < Fintype.card 𝕊.O := Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨𝕊.o0⟩)
  have one : ∀ y : 𝕊.Head, ‖(𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
      - 𝔯.fork j y (fun _ _ => True) ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1))‖ ^ 2
      ≤ 4 * (𝔯.𝒜.q + 1) * (9 * τ) * 𝔯.mass (pt (Fin.last _) y)
        + 𝔯.β1 * ‖pj (fun b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) 𝔯.𝒜.φ‖ ^ 2 := fun y => by
    have v : (𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
        = 𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) 𝔯.𝒜.φ) := by
      rw [accAt_last, start, LinearMap.toSpanSingleton_apply, one_smul]; exact LinearMap.congr_fun (𝔯.diag_anc _) _
    have hD := 𝔯.forkD_proj y
    have hS := 𝔯.forkE_proj j y
    have l := amp_loss h.τ1 h.β1 h.β1' hD hS (𝔯.forkD_rewound y)
    have nx : ‖𝔯.rewound y‖ ^ 2 = ‖𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) 𝔯.𝒜.φ)‖ ^ 2 := 𝔯.fwd_uni.adj.norm _
    have p := (𝔯.fork_proj j y fun _ _ => True).pyth (𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) 𝔯.𝒜.φ))
    have f : ‖𝔯.fork j y (fun _ _ => True) (𝔯.anc (𝔯.accAt (Fin.last _) (pt (Fin.last _) y) 𝔯.𝒜.φ))‖ ^ 2
        = ‖𝔯.forkE j y (amp 𝔯.τ1 𝔯.β1 (𝔯.forkD y) (𝔯.forkE j y) (𝔯.rewound y))‖ ^ 2 := by
      rw [fork, diag_true, mul_one, forkE]
      exact ((𝔯.Amp_uni j y).adj.norm _).trans ((𝔯.fwd'_uni j y).adj.norm _).symm
    have w := 𝔯.low_weight j y (t := 8 * Fintype.card 𝕊.O * τ) (by positivity)
    rw [← hτ, sum_filter] at w
    have m := 𝔯.mass_nn (pt (Fin.last _) y)
    have t9 : (μ0 + 8 * Fintype.card 𝕊.O * τ) / Fintype.card 𝕊.O ≤ 9 * τ := by rw [div_le_iff₀ cO]; linarith
    rw [v, ← accAt_last, ← anc_norm, ← nx, ← sum_co (sandwich_sym hD hS) (𝔯.rewound y), mul_sum]
    refine le_trans (le_of_eq (Eq.trans (by rw [nx, ← f, ← p]; simp) l)) (le_trans (sum_le_sum fun i _ => ?_)
      (sum_add_distrib.trans_le (add_le_add (w.trans ?_) le_rfl)))
    · have b := (amp_spec h.τ1 h.β1 h.β1').2.2 _ (sandwich_el hD hS i).1 (sandwich_el hD hS i).2
      have c := co_nonneg (sandwich_sym hD hS) (𝔯.rewound y) i
      split_ifs with k
      · nlinarith [h.β1, b.1]
      · nlinarith [b.2.2.1 (not_lt.1 k)]
    · nlinarith [mul_le_mul_of_nonneg_left t9 (show 0 ≤ 4 * ((𝔯.𝒜.q : ℝ) + 1) * 𝔯.mass (pt (Fin.last _) y) by positivity)]
  refine (sum_le_sum fun y _ => one y).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have a : ∑ y : 𝕊.Head, 𝔯.mass (pt (Fin.last _) y) ≤ 𝔯.𝒜.q + (𝕊.r + 1) := by
    rw [← sum_image (f := 𝔯.mass) fun y _ y' _ => pt_inj]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => 𝔯.mass_nn z).trans 𝔯.mass_sum
  refine add_le_add ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by rw [Run.a]; ring))
    (mul_le_mul_of_nonneg_left (parts_le (p := fun (y : 𝕊.Head) (b : 𝔯.Bs) => 𝔯.good b ∧ (𝔯.out b.1).1 = y)
      (fun _ _ _ a b => a.2.symm.trans b.2) (fun _ _ a => a.1) _) h.β1.le)
theorem fork_loss (h : 𝔯.Sane) {τ : ℝ} (τ0 : 0 < τ) (hτ : 𝔯.τ1 = (8 * Fintype.card 𝕊.O * τ) ^ 2)
    (hμ : μ0 ≤ Fintype.card 𝕊.O * τ) (j) :
    ∑ y : 𝕊.Head, ‖(𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1)
      - 𝔯.fork j y (fun _ _ => True) ((𝔯.diag fun _ b => 𝔯.good b ∧ (𝔯.out b.1).1 = y) (𝔯.start 1))‖ ^ 2
      ≤ 9 * 𝔯.a * τ + 𝔯.β1 :=
  (fork_weight h τ0 hτ hμ j).trans (add_le_add le_rfl (mul_le_of_le_one_right h.β1.le good_le))
end Run
end LatticeFold
