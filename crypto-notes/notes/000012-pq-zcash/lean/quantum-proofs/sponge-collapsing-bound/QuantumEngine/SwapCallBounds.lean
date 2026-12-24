import QuantumEngine.NullStateReach
/-! The swap K, the calls O and O', and their basic identities. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
variable {X : Type} [Fintype X] [DecidableEq X] {R Q : Finset X} {D C π : Rc X} {ψ χ u : H X} {j t : ℕ} {s : ℕ → Prop} (x : X)
/-- The states ⊥ of the cell x, and the map ⊥ ↦ +. -/
def e0 : H X →ₗ[ℂ] H X := pj fun C => Mt univ univ C ∧ x ∉ rows C
def up : H X →ₗ[ℂ] H X := pj (Mt univ univ) * (r x)† * dg fun C => (((√(Fintype.card X - C.card : ℕ))⁻¹ : ℝ) : ℂ)
/-- K = 1 − 2Q swaps ⊥ and +. -/
def Qx : H X →ₗ[ℂ] H X := ((1 / 2 : ℝ) : ℂ) • ((e0 x - up x) ∘ₗ (e0 x - up x)†)
/-- The call O, with O⊥ = 0, and O' = KOK on rests of size below t. -/
def Oq (ph : X → ℂ) : H X →ₗ[ℂ] H X := dg fun D => if Mt univ univ D then ∑ y, if (x, y) ∈ D then ph y else 0 else 0
def rest (D : Rc X) : Rc X := D.filter fun e => e.1 ≠ x
def Oc (ph : X → ℂ) (t : ℕ) : H X →ₗ[ℂ] H X := pj (fun D => (rest x D).card < t) * cq (Qx x) (Oq x ph)
def Row (u : H X) : Prop := ∀ D, u D ≠ 0 → Mt univ univ D ∧ x ∈ rows D
variable {x} {y : X}
theorem mt_er : Mt (univ.erase x) (univ.erase y) C ↔ Mt univ univ C ∧ x ∉ rows C ∧ y ∉ cols C := by
  simp only [Mt, mem_rows, mem_cols, mem_erase, mem_univ, Prod.forall, Prod.mk.injEq]; grind
theorem mt_er' : Mt (univ.erase x) (univ.erase y) C ↔ (x, y) ∉ C ∧ Mt univ univ (insert (x, y) C) := by
  refine ⟨fun h => ?_, fun h => mt_er.2 (by simpa using (mt_ins h.1).1 h.2)⟩
  have n : (x, y) ∉ C := fun k => (mt_er.1 h).2.1 (mem_rows.2 ⟨y, k⟩)
  exact ⟨n, (mt_ins n).2 (by simpa using mt_er.1 h)⟩
theorem er_card (x : X) : (univ.erase x).card + 1 = Fintype.card X := card_erase_add_one (mem_univ x)
theorem one_y {M : Type} [AddCommMonoid M] (m : Mt univ univ D) (h : (x, y) ∈ D) (f : X → M) :
    ∑ y', (if (x, y') ∈ D then f y' else 0) = f y := by
  rw [sum_eq_single y (fun y' _ n => if_neg fun k => n (congrArg Prod.snd (m.2 (x, y') k (x, y) h (Or.inl rfl)))) (by simp), if_pos h]
theorem Row.norm (h : Row x u) : ∑ y, ‖an (x, y) u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [an_norm, pj_norm]
  rw [sum_comm, reg_norm]
  refine sum_congr rfl fun D _ => ?_
  by_cases z : u D = 0
  · simp [z]
  · convert one_y (h D z).1 (mem_rows.1 (h D z).2).choose_spec fun _ => ‖u D‖ ^ 2
theorem Row.sub (a : Row x u) (b : Row x ψ) : Row x (u - ψ) := fun D z => by
  by_cases c : u D = 0
  exacts [b D fun k => z (by simp [c, k]), a D c]
theorem V_row (x : X) (u : H X) : Row x (V univ univ u) := fun π z => by
  obtain ⟨D, -, k⟩ := exists_ne_zero_of_sum_ne_zero z
  have f := (ite_ne_right_iff.1 k).1.1
  exact ⟨f.1, mem_rows.2 ⟨_, (f.one (mem_univ x)).choose_spec.1⟩⟩
theorem up_row' (u : H X) : Row x (up x u) := fun D z => by
  obtain ⟨y, -, k⟩ := exists_ne_zero_of_sum_ne_zero ((r_adj x _ D).symm.trans_ne (pj_nz z).2)
  exact ⟨(pj_nz z).1, mem_rows.2 ⟨y, (ite_ne_right_iff.1 k).1⟩⟩
theorem an_up (u : H X) (C) : an (x, y) (up x u) C
    = if Mt (univ.erase x) (univ.erase y) C then (((√(Fintype.card X - C.card : ℕ))⁻¹ : ℝ) : ℂ) * u C else 0 := by
  simp only [an_ap, up, Module.End.mul_apply, pj_ap, r_adj, mt_er']
  by_cases a : (x, y) ∈ C
  · simp [a]
  by_cases b : Mt univ univ (insert (x, y) C)
  · rw [if_neg a, if_pos b, if_pos ⟨a, b⟩, one_y b (mem_insert_self _ _), erase_insert a, dg_ap]
  · simp [b]
theorem free_pos (m : Mt univ univ C) (h : x ∉ rows C) : C.card < Fintype.card X :=
  m.card.1 ▸ card_lt_univ_of_notMem h
theorem up_norm (u : H X) : ‖up x u‖ ^ 2 = ‖e0 x u‖ ^ 2 := by
  rw [← (up_row' u).norm, e0, pj_norm]
  simp only [reg_norm (an _ _), an_up, mt_er]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  split_ifs with c
  · have : ((Fintype.card X - C.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := free_pos c.1 c.2; omega)
    simp only [c, true_and, not_false_iff, apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero, ← mem_compl, ← sum_filter,
      filter_univ_mem, sum_const, card_compl, c.1.card.2, nsmul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_sqrt_sq' (Nat.cast_nonneg _), mul_inv_cancel_left₀ this]
  · exact sum_eq_zero fun y _ => by rw [if_neg fun k => c ⟨k.1, k.2.1⟩]; simp
theorem e0_up (u : H X) : e0 x (up x u) = 0 ∧ up x (e0 x u) = up x u := by
  refine ⟨by ext D; exact by_contra fun z => (pj_nz z).1.2 (up_row' u D (pj_nz z).2).2, ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← sq_eq_zero_iff, up_norm, map_sub, e0, (pj_proj _).ap]; simp
theorem N_gram (u : H X) : (e0 x - up x)† ((e0 x - up x) u) = e0 x u + e0 x u := by
  have p : Proj (e0 x) := pj_proj _
  have a : (up x)† (e0 x u) = 0 := ext_inner_left ℂ fun v => by rw [adjoint_inner_right, ← p.sym, (e0_up v).1]; simp
  simp only [map_sub, LinearMap.sub_apply, sym_adj p.sym, p.ap, a, (e0_up u).1,
    show (up x)† (up x u) = _ from LinearMap.congr_fun (gram_eq p up_norm) u]; abel
theorem Qx_proj : Proj (Qx x) := ⟨sym_rsmul (Pos.gram _).sym _, LinearMap.ext fun u => by
  have : ∀ v, (e0 x - up x) (e0 x v) = (e0 x - up x) v := fun v => by
    rw [LinearMap.sub_apply, (e0_up v).2, e0, (pj_proj _).ap]; rfl
  simp only [Qx, Module.End.mul_apply, LinearMap.smul_apply, comp_apply, map_smul, N_gram, map_add, this, smul_smul, ← two_smul ℂ]
  norm_num⟩
theorem K_ap (u : H X) : (1 - 2 * Qx x) u = u - (e0 x - up x) ((e0 x - up x)† u) := by
  rw [Qx, two_mul, ← add_smul]; norm_num
theorem K_val (o : On univ univ s ψ) (n : Nul ψ) : (1 - 2 * Qx x) ψ = ψ - e0 x ψ + up x ψ := by
  have p : Proj (e0 x) := pj_proj _
  have a : (up x)† ψ = 0 := by
    refine ext_inner_left ℂ fun v => ?_
    rw [adjoint_inner_right, up, Module.End.mul_apply, Module.End.mul_apply, (pj_proj _).sym,
      pj_fix_iff.2 fun D z => (o D z).1, adjoint_inner_left, r_ap, n.1, inner_zero_right, inner_zero_right]
  rw [K_ap]
  simp only [map_sub, LinearMap.sub_apply, sym_adj p.sym, a, p.ap, (e0_up ψ).2, map_zero]; abel
theorem On.row (o : On univ univ s ψ) : Row x (ψ - e0 x ψ) := fun D z => by
  have c : ψ D ≠ 0 := fun k => z (by simp [e0, pj_ap, k])
  exact ⟨(o D c).1, by_contra fun k => z (by simp [e0, pj_ap, k, (o D c).1])⟩
theorem an_e0 (u : H X) : an (x, y) (e0 x u) = 0 := by
  ext C; simp [an_ap, e0, pj_ap, rows, -mem_image]
theorem an_V (u : H X) (π) : an (x, y) (V univ univ u) π = ∑ D, if Full (univ.erase x) (univ.erase y) π ∧ D ⊆ insert (x, y) π
    then (wt (Fintype.card X - D.card) : ℂ) * u D else 0 := by
  rw [an_ap, V_ap]
  split_ifs with c
  · simp [Full, mt_er', c]
  · simp only [Full, mt_er', c, card_insert_of_notMem c, card_univ, ← er_card x, not_false_iff, true_and, Nat.add_right_cancel_iff]
theorem V_an (h : Row x u) : V (univ.erase x) (univ.erase y) (an (x, y) u) = an (x, y) (V univ univ u) := by
  ext π
  rw [an_V, V_ap]
  refine ((sum_congr rfl fun C _ => ?_).trans (sum_ins (x, y) _).symm).trans (sum_congr rfl fun D _ => ite_eq_left_iff.2
    fun n => (ite_eq_right_iff.2 fun k => mul_eq_zero_of_right _ (by_contra fun z => ?_)).symm)
  · by_cases c : (x, y) ∈ C
    · simp [an_ap, c]
    · simp only [an_ap, c, if_false, insert_subset_insert_iff c, card_insert_of_notMem c, ← er_card x, Nat.add_sub_add_right]
  · exact (mt_er.1 k.1.1).2.1 (image_subset_image ((subset_insert_iff_of_notMem n).1 k.2) (h D z).2)
theorem V_up (u : H X) : V (univ.erase x) (univ.erase y) (an (x, y) (up x u)) = an (x, y) (V univ univ (e0 x u)) := by
  ext π
  rw [an_V, V_ap]
  refine sum_congr rfl fun D _ => ?_
  by_cases c : Full (univ.erase x) (univ.erase y) π ∧ D ⊆ π
  · have m := mt_er.1 (c.1.1.sub c.2)
    have l := free_pos m.1 m.2.1
    rw [if_pos c, if_pos ⟨c.1, c.2.trans (subset_insert _ _)⟩, an_up, if_pos (c.1.1.sub c.2), e0, pj_ap, if_pos ⟨m.1, m.2.1⟩,
      ← mul_assoc, ← Complex.ofReal_mul, show Fintype.card X - D.card = (univ.erase x).card - D.card + 1 by
        have := er_card x; omega, wt, wt, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_comm (_⁻¹)]
  · rw [if_neg c]
    exact (ite_eq_right_iff.2 fun k => mul_eq_zero_of_right _ (by_contra fun z => c ⟨k.1, (subset_insert_iff_of_notMem
      fun a => (pj_nz z).1.2 (mem_rows.2 ⟨y, a⟩)).1 k.2⟩)).symm
theorem On.an (o : On univ univ s ψ) : On (univ.erase x) (univ.erase y) (fun i => s (i + 1)) (an (x, y) ψ) := fun C z => by
  rw [an_ap] at z; split_ifs at z with c
  exacts [absurd rfl z, ⟨mt_er'.2 ⟨c, (o _ z).1⟩, by simpa [c] using (o _ z).2⟩]
theorem On.up (o : On univ univ s ψ) : On (univ.erase x) (univ.erase y) s (IdealPermModel.an (x, y) (up x ψ)) := fun C z => by
  rw [an_up] at z
  exact ⟨(ite_ne_right_iff.1 z).1, (o C (right_ne_zero_of_mul (ite_ne_right_iff.1 z).2)).2⟩
theorem V_K (o : On univ univ s ψ) : V (univ.erase x) (univ.erase y) (an (x, y) (up x ψ))
    = an (x, y) (V univ univ ψ) - V (univ.erase x) (univ.erase y) (an (x, y) ψ) := by
  have := V_an (y := y) (o.row (x := x))
  rw [map_sub, an_e0, sub_zero] at this
  rw [this, V_up, ← map_sub, ← map_sub, sub_sub_cancel]
theorem er_eq (x y : X) : (univ.erase x).card = (univ.erase y).card := Nat.succ.inj ((er_card x).trans (er_card y).symm)

end QueryEngine.IdealPermModel
