import QuantumEngine.OneEnergyCorollary
import QuantumEngine.CutFunctionCollisions
import QuantumEngine.LinearChargedSum
/-! The read at a later round: local lemmas and the condition SY. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
namespace Nest
variable {I : Type} [Fintype I] {N : Nest E F I} {Gm : ℝ} (h : N.Hyp Gm)
include h
theorem Hyp.round' {x} (m : x ∈ N.sp) (i : I) {R : E →ₗ[ℂ] E} (hR : Proj R) {ε β κ : ℝ} (ε0 : 0 ≤ ε) (β0 : 0 ≤ β)
    {y : E} (hy : ‖y‖ ≤ κ * ‖x.fst‖)
    (α1 : 1 < N.c i ^ 2 * N.ν) (b : ‖N.P i (N.ι i (R x.fst - y))‖ ≤ √ε * ‖R x.fst‖ + β) :
    ‖R x.fst‖ ^ 2 ≤ N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 + N.ν * ε / (N.c i ^ 2 * N.ν - 1) * ‖x.snd i‖ ^ 2
      + 2 * β * ‖x.snd i‖ / N.c i + 2 * (κ * ‖x.fst‖ * (‖x.fst‖ + ‖(1 - N.P i) (x.snd i)‖ / N.c i)) := by
  have c0 : 0 < N.c i := (h.c0 i).lt_of_ne fun e => by rw [← e] at α1; norm_num at α1
  have ν0 := h.ν0
  have e : N.c i * ‖R x.fst‖ ^ 2 = (⟪N.ι i (R x.fst), (1 - N.P i) (x.snd i)⟫_ℂ).re
      + (⟪N.P i (N.ι i (R x.fst)), x.snd i⟫_ℂ).re := by
    rw [(h.pP i).sym, ← Complex.add_re, ← inner_add_right, LinearMap.sub_apply, sub_add_cancel, Module.End.one_apply,
      ← adjoint_inner_right, m.2, re_smul_right, ← hR.ev_eq, ev, hR.sym]
  have a1 := (re_le (N.ι i (R x.fst)) ((1 - N.P i) (x.snd i))).trans (mul_le_mul_of_nonneg_right (h.ι_le i _) (norm_nonneg _))
  have a2 := (re_le _ (x.snd i)).trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))
  have a3 : (⟪N.P i (N.ι i y), x.snd i⟫_ℂ).re ≤ κ * ‖x.fst‖ * (N.c i * ‖x.fst‖ + ‖(1 - N.P i) (x.snd i)‖) := by
    have b1 := re_le (N.ι i y) (-(1 - N.P i) (x.snd i))
    have b2 := mul_le_mul_of_nonneg_left (re_le y x.fst) c0.le
    rw [norm_neg] at b1
    rw [(h.pP i).sym, show N.P i (x.snd i) = x.snd i + -(1 - N.P i) (x.snd i) by simp, inner_add_right, Complex.add_re,
      ← adjoint_inner_right, m.2, re_smul_right]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (by positivity))
    linarith [mul_le_mul_of_nonneg_right (h.ι_le i y) (norm_nonneg ((1 - N.P i) (x.snd i)))]
  rw [map_sub, map_sub, inner_sub_left, Complex.sub_re, sub_le_iff_le_add] at a2
  replace a2 := a2.trans (add_le_add le_rfl a3)
  clear a3 b hy
  generalize κ * ‖x.fst‖ = g at *
  generalize ‖x.fst‖ = f at *
  have q := Real.sq_sqrt ε0
  generalize ‖R x.fst‖ = s at *
  generalize ‖(1 - N.P i) (x.snd i)‖ = a at *
  generalize ‖x.snd i‖ = w at *
  generalize √ε = r at *
  generalize N.c i = c at *
  subst q
  have k1 : (c * s) ^ 2 ≤ (a + r * w) ^ 2 + 2 * (c * β * w) + 2 * (c * g * (c * f + a)) := by
    nlinarith [mul_le_mul_of_nonneg_left (e.trans_le (add_le_add a1 a2)) c0.le, sq_nonneg (c * s - (a + r * w))]
  have d0 : 0 < c ^ 2 * N.ν - 1 := sub_pos.2 α1
  have k2 : 0 ≤ ((c ^ 2 * N.ν - 1) * a - r * w) ^ 2 / (c ^ 2 * N.ν - 1) := by positivity
  refine le_of_mul_le_mul_left (a := c ^ 2) ((mul_pow _ _ _).ge.trans (k1.trans ((le_add_of_nonneg_right k2).trans_eq ?_)))
    (by positivity)
  field_simp; ring
theorem Hyp.cover' {x} (m : x ∈ N.sp) (s : Finset I) (rd : I → Prop) (one : ∀ i j, rd i → rd j → i = j)
    {R : I → E →ₗ[ℂ] E} (hR : ∀ i, Proj (R i)) {ε : I → ℝ} (ε0 : ∀ i, 0 ≤ ε i) {κ : ℝ} (κ0 : 0 ≤ κ) (hκ : 4 * κ ≤ N.e0)
    {y : E} (hy : ‖y‖ ≤ κ * ‖x.fst‖) (low : ev N.H x ≤ ‖x‖ ^ 2)
    (α1 : ∀ i ∈ s, 1 < N.c i ^ 2 * N.ν)
    (G : ∀ i ∈ s, 1 + N.ν * ε i / (N.c i ^ 2 * N.ν - 1) + (if rd i then 1 / (N.c i ^ 2 * N.ν) else 0) ≤ N.G i)
    (b : ∀ i ∈ s, ‖N.P i (N.ι i (R i x.fst - if rd i then y else 0))‖
      ≤ √(ε i) * ‖R i x.fst‖ + if rd i then √(ev N.X0 x.fst) else 0) :
    ∑ i ∈ s, ‖R i x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 ≤ ev N.H x := by
  have ν0 := h.ν0
  have e0 := h.e0
  have X0 := h.pos.nonneg x.fst
  rw [ev_H, prj_fix m, h.ev_form] at low
  have k : ∀ i, (if i ∈ s then ‖R i x.fst‖ ^ 2 else 0) + ‖x.snd i‖ ^ 2
      ≤ (N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 + N.G i * ‖x.snd i‖ ^ 2)
        + if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x‖ ^ 2 else 0 := fun i => by
    by_cases a : i ∈ s
    swap
    · have z2 : 0 ≤ N.ν * ‖(1 - N.P i) (x.snd i)‖ ^ 2 := by positivity
      have z3 : 0 ≤ if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x‖ ^ 2 else 0 := by split_ifs <;> positivity
      rw [if_neg a]; linarith [mul_le_mul_of_nonneg_right (h.G1 i) (sq_nonneg ‖x.snd i‖)]
    have r := h.round' m i (hR i) (ε0 i) (by split_ifs <;> positivity) (κ := if rd i then κ else 0)
      (by split_ifs; exacts [hy, by simp]) (α1 i a) (b i a)
    have g := mul_le_mul_of_nonneg_right (G i a) (sq_nonneg ‖x.snd i‖)
    rw [if_pos a]
    split_ifs at r g ⊢
    · have α := α1 i a
      have c0 : 0 < N.c i := (h.c0 i).lt_of_ne fun e => by rw [← e] at α; norm_num at α
      have t1 : 0 ≤ (N.c i * N.ν * √(ev N.X0 x.fst) - ‖x.snd i‖) ^ 2 / (N.c i ^ 2 * N.ν) := by positivity
      have t2 : (N.c i * N.ν * √(ev N.X0 x.fst) - ‖x.snd i‖) ^ 2 / (N.c i ^ 2 * N.ν) = N.ν * √(ev N.X0 x.fst) ^ 2
          + 1 / (N.c i ^ 2 * N.ν) * ‖x.snd i‖ ^ 2 - 2 * √(ev N.X0 x.fst) * ‖x.snd i‖ / N.c i := by field_simp; ring
      have t3 : ‖x.fst‖ ≤ ‖x‖ := abs_le_of_sq_le_sq' (by rw [pr_sq]; exact le_add_of_nonneg_right (sq_nonneg _))
        (norm_nonneg _) |>.2
      have t4 : ‖(1 - N.P i) (x.snd i)‖ / N.c i ≤ ‖x‖ := by
        refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
        have G0 := fun j => zero_le_one.trans (h.G1 j)
        have := single_le_sum (f := fun j => N.ν * ‖(1 - N.P j) (x.snd j)‖ ^ 2 + N.G j * ‖x.snd j‖ ^ 2)
          (fun j _ => by have := G0 j; positivity) (mem_univ i)
        rw [div_pow, div_le_iff₀ (by positivity)]
        refine (le_mul_of_one_le_left (sq_nonneg _) α.le).trans ?_
        rw [mul_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (by
          linarith [mul_nonneg (G0 i) (sq_nonneg ‖x.snd i‖), mul_nonneg ν0.le X0, mul_nonneg e0 (sq_nonneg ‖x‖)]) (sq_nonneg _)
      have t5 := mul_le_mul (mul_le_mul_of_nonneg_left t3 κ0) (add_le_add t3 t4) (by positivity) (by positivity)
      have t6 := mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖x‖)
      rw [t2, Real.sq_sqrt X0] at t1
      linarith
    · simp only [mul_zero, zero_mul, zero_div] at r; linarith
  have t := sum_le_sum fun i (_ : i ∈ univ) => k i
  have u : (∑ i, if rd i then N.ν * ev N.X0 x.fst + N.e0 * ‖x‖ ^ 2 else 0) ≤ N.ν * ev N.X0 x.fst + N.e0 * ‖x‖ ^ 2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by
      exact_mod_cast card_le_one.2 fun i a j b => one i j (mem_filter.1 a).2 (mem_filter.1 b).2)
  rw [sum_add_distrib, sum_add_distrib, ← reg_norm, sum_ite_mem, univ_inter] at t
  rw [ev_H, prj_fix m, h.ev_form]
  linarith
end Nest

theorem ev_parts {B ι : Type} [Fintype B] [Fintype ι] (s : B → ι) {X : Reg B ℂ →ₗ[ℂ] Reg B ℂ}
    (c : ∀ j, (pj fun b => s b = j) * X = X * pj fun b => s b = j) (x) : ∑ j, ev X (pj (fun b => s b = j) x) = ev X x := by
  simp only [fun j => ev_comm (pj_proj _) (c j)]
  rw [← ev_sum, ← sum_mul, pj_sum univ (p := fun j b => s b = j) fun _ _ _ _ _ a b => a.symm.trans b,
    pj_true (p := fun b => ∃ j ∈ univ, s b = j) fun b => ⟨_, mem_univ _, rfl⟩, one_mul]
section read
variable {A Pt Rs K T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] [Fintype T] {k : ℕ} {f : Frames T (Sp A Pt (Vl K k Rs))} {ψ : AddChar K ℂ}
  (hf : f.Diag) (hψ : ψ ≠ 1) (y : Bas A Pt (Vl K k Rs) → K) {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b) (z : Pt)
  (valid : Finset (Fin k → K)) (Ω : (Pt → Vl K k Rs) → Fin k → K) (hΩ : ∀ c v, Ω (Function.update c z v) = Ω c)
  (y0 : (Pt → Vl K k Rs) → K) (h0 : ∀ c a, y0 (Function.update c z (a, (c z).2)) = y0 c)
  {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
include hf hΩ in
theorem Y_comm (j) : Commute (blk fun _ => pj fun b : Bas A Pt (Vl K k Rs) => Ω b.2 = j) (∑ w ∈ valid, Qop f ψ z w) :=
  Commute.sum_right _ _ _ fun _ _ => blk_comm fun x => Commute.mul_right (Commute.mul_right (pj_dg_comm _ _)
    (fr_comm (f.uni _) (hf.pjc (Ω · = j) _) (pj_cell_comm _ _ _ fun a g v => by rw [hΩ]))) (pj_dg_comm _ _)
include hf hψ hpq hΩ h0 hS hSa
/-- The read lemma for a word that depends on the other cells. -/
theorem read_late (hK : 3 ≤ Fintype.card K) {τ : ℝ} (hτ : 0 < τ) (x) :
    ‖pj (fun b => Ω b.2 ∈ valid ∧ y b = (b.2 z).1 ⬝ᵥ Ω b.2 + y0 b.2) (pj p x)‖ ^ 2
      ≤ ev (Erd f ψ y p z valid (tpar τ).1 (tpar τ).2) x + ev (f.ft (pj q) (cell z (avg S)) (tpar τ).1 (tpar τ).2) (pj p x)
        + (0.03 + 2 / (Fintype.card K - 2)) * ‖pj p x‖ ^ 2 := by
  have t := tpar_spec hτ
  have k3 : (3 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
  have c1 : ∀ j, Commute (pj fun b => Ω b.2 = j) (Erd f ψ y p z valid (tpar τ).1 (tpar τ).2) := fun j =>
    Commute.sub_right (pj_comm _ _) (test_comm (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym)
      (iota_inter y p fun b => Ω b.2 = j) (Y_comm hf z valid Ω hΩ j))
  have c2 := fun j => f.ft_comm (Pi := pj q) (Pb := cell z (avg S)) (pj_proj fun b => Ω b.2 = j).sym (pj_comm _ _)
    (hf.pjc (Ω · = j)) (pj_cell_comm _ _ _ fun a g v => by rw [hΩ]) (tpar τ).1 (tpar τ).2
  rw [← pj_parts (fun b => Ω b.2), ← pj_parts (fun b => Ω b.2) (pj p x), ← ev_parts (fun b : Bas A Pt (Vl K k Rs) => Ω b.2)
    (fun j => (c1 j).eq) x,
    ← ev_parts (fun b : Bas A Pt (Vl K k Rs) => Ω b.2) c2 (pj p x), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← Module.End.mul_apply, pj_mul, show pj (fun b => Ω b.2 = j) (pj p x) = pj p (pj (fun b => Ω b.2 = j) x) from
    LinearMap.congr_fun (pj_comm _ _) x]
  by_cases v : j ∈ valid
  · have := read_test hf hψ y z hK hpq y0 h0 hS hSa v hτ t (pj (fun b => Ω b.2 = j) x)
    rw [((pj_proj _).mul (pj_proj _) (pj_comm _ _)).ev_eq, ev_add, ev_add, ev_smul, ev_sandwich (pj_proj p).sym,
      (pj_proj _).ev_eq] at this
    refine le_trans (le_of_eq ?_) (this.trans (add_le_add (add_le_add le_rfl
      (f.ft_bounds (pj_proj _) (avg_proj z hS) hτ t _).1) le_rfl))
    simp only [← Module.End.mul_apply, pj_mul]
    congr 3; exact pj_congr fun b => by by_cases e : Ω b.2 = j <;> simp [e, v]
  · rw [pj_false (p := fun b => Ω b.2 = j ∧ Ω b.2 ∈ valid ∧ y b = (b.2 z).1 ⬝ᵥ Ω b.2 + y0 b.2) fun b h => v (h.1 ▸ h.2.1), LinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
    exact add_nonneg (add_nonneg ((Erd_pos hf hψ y p z valid t.pos.le).nonneg _) ((f.ft_pos _ _).nonneg _))
      (mul_nonneg (add_nonneg (by norm_num) (div_nonneg two_pos.le (by linarith))) (sq_nonneg _))
/-- The same for the one energy: Tru less V/|K|. -/
theorem tru_late (x) : ‖(f.S (pj q) (cell z (avg S)))† (pj p (pj (fun b => Ω b.2 ∈ valid ∧ y b = (b.2 z).1 ⬝ᵥ Ω b.2 + y0 b.2) x
      - ((1 / Fintype.card K : ℝ) : ℂ) • pj (fun b => Ω b.2 ∈ valid) x))‖ ^ 2
      ≤ ev ((iota f ψ y p)† ∘ₗ (∑ w ∈ valid, Qop f ψ z w) ∘ₗ iota f ψ y p) x := by
  have k0 := kappa_pos (K := K)
  rw [← ev_gram, ← ev_parts (fun b => Ω b.2) (fun j => pull_comm (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym)
    (iota_inter y p _) (Y_comm hf z valid Ω hΩ j)) x, ← ev_parts (fun b => Ω b.2) fun j => by
      rw [f.gram (pj_proj _) (avg_proj z hS)]
      exact Commute.mul_right (Commute.mul_right (pj_comm _ _) (Commute.sum_right _ _ _ fun t _ => Commute.smul_right
        (fr_comm (f.uni _) (hf.pjc (Ω · = j) _) (pj_cell_comm _ _ _ fun a g v => by rw [hΩ])) _)) (pj_comm _ _)]
  refine sum_le_sum fun j _ => ?_
  have x0 := (X_pos (ι := iota f ψ y p) ((Qop_orth hf hψ z).sum valid)).nonneg (pj (fun b => Ω b.2 = j) x)
  rw [ev_gram, ← Module.End.mul_apply (pj _), pj_comm, Module.End.mul_apply]
  by_cases v : j ∈ valid
  swap
  · rw [show pj (fun b : Bas A Pt (Vl K k Rs) => Ω b.2 = j) (_ - _) = 0 by
      ext b; by_cases e : Ω b.2 = j <;> simp [pj_ap, e, v]]
    simpa using x0
  have d := off_dom hf hψ y hpq z y0 h0 hS hSa v (pj (fun b => Ω b.2 = j) x)
  rw [show pj (fun b : Bas A Pt (Vl K k Rs) => Ω b.2 = j) (_ - _) = ((1 / Fintype.card K : ℝ) : ℂ) •
      (∑ γ : Nz K, ph ψ fun b => γ * (y b + ((b.2 z).1 ⬝ᵥ j + y0 b.2))) (pj (fun b => Ω b.2 = j) x) by
    rw [ph_sum hψ, sub_add_cancel]
    ext b; by_cases e : Ω b.2 = j <;> simp [pj_ap, e, v, mul_sub], LinearMap.sum_apply, map_smul, map_smul, nsmul, map_sum,
    map_sum, div_pow, one_pow, one_div_mul_eq_div, div_le_iff₀' (by positivity)]
  have cd : ((univ : Finset (Nz K)).card : ℝ) ≤ Fintype.card K := Nat.cast_le.2 (Fintype.card_subtype_le _)
  rw [inv_mul_le_iff₀ k0] at d
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans
    ((mul_le_mul cd (d.trans (mul_le_mul_of_nonneg_right (sub_le_self _ one_pos.le) x0)) (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq (by ring)))
end read

variable {σ : Sig}
/-- A read at a later round: the round i°, the symbol, Ω*, the offset and Val. These take the place of the fields sym, Oms, y0 and valid of M. -/
structure Late (M : Data σ) where
  io : M.Lab → ℕ
  y : M.U → σ.Bs → σ.K
  Oms : M.Lab → (M.Pl → M.Col) → (ℕ → M.Msg) → (ℕ → σ.Val) → Fin σ.k → σ.K
  y0 : M.Lab → (M.Pl → M.Col) → (ℕ → M.Msg) → (ℕ → σ.Val) → σ.Rs → σ.K
  valid : M.U → Finset (Fin σ.k → σ.K)
namespace Late
variable {M : Data σ} (L : Late M)
/-- V and Tru. -/
def V (u : M.U) (f : M.Pl → M.Col) (b : σ.Bs) : Prop := L.Oms u.2.2 f (M.msg u.1 b) (M.coin u.1 b) ∈ L.valid u
def Eqn (u : M.U) (f : M.Pl → M.Col) (b : σ.Bs) : Prop := L.y u b = (M.coin u.1 b (L.io u.2.2)).1 ⬝ᵥ
  L.Oms u.2.2 f (M.msg u.1 b) (M.coin u.1 b) + L.y0 u.2.2 f (M.msg u.1 b) (M.coin u.1 b) (M.coin u.1 b (L.io u.2.2)).2
/-- The condition for a read at round i°. -/
structure SY : Prop where
  lt : ∀ Z, L.io Z < M.rd Z
  raw : ∀ Z a a' x, (a, x) ∈ M.ok Z (L.io Z) → (a', x) ∈ M.ok Z (L.io Z)
  loc : ∀ Z f m m' ρ ρ', (∀ j ≤ L.io Z, m j = m' j) → (∀ j < L.io Z, ρ j = ρ' j) →
    L.Oms Z f m ρ = L.Oms Z f m' ρ' ∧ L.y0 Z f m ρ = L.y0 Z f m' ρ'
  sy : ∀ u f b, M.has u b → M.good u.2.2 f (M.msg u.1 b) (M.coin u.1 b) →
    M.Om u.2.2 (M.dec u.2.2 f (M.msg u.1 b) (M.coin u.1 b)) = L.Oms u.2.2 f (M.msg u.1 b) (M.coin u.1 b) ∧ L.Eqn u f b
def W (u : M.U) : Prop :=
  ∀ b w, M.has u b → M.Rel u.2.2 u.2.1 w → M.Om u.2.2 w ∉ L.valid u → M.Coll M.hw (M.Brk u b w)
variable {L} (s : L.SY) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include s h
theorem SY.core {u : M.U} (w : L.W u) {tb : Bx M.Pl M.Vv}
    (ent : (M.supply u).ent tb) {b : σ.Bs} (k : b ∈ (M.supply u).s.filter ((M.supply u).full tb)) :
    (M.CoT u tb b ∨ M.CoB u tb b) ∨ (∃ i < M.rd u.2.2, M.Dp u (fun p => M.col (tb p)) i b) ∨
      L.V u (fun p => M.col (tb p)) b ∧ L.Eqn u (fun p => M.col (tb p)) b := by
  obtain ⟨mem, full⟩ := mem_filter.1 k
  have hb : M.has u b := (mem_filter.1 mem).2
  by_contra c
  simp only [not_or, not_exists, not_and, Data.Dp] at c
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
  have g : M.good u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b) := by
    refine ⟨h.check _ _ _ _ hb.1 fun p op => ?_, fun i hi => c3 i hi hb⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (full p op)
    obtain ⟨ω, a, op', rfl⟩ := ent p v hv
    by_contra ne
    obtain ⟨l, hl, d⟩ := (h.chains u).collide a mem op' op fun e => ne (congrArg M.col (hv.trans (congrArg some e)))
    exact c1 ⟨p, op, _, hv, l, hl, d⟩
  have v : M.Om u.2.2 (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)) ∈ L.valid u := by
    by_contra nv; exact c2 (w b _ hb (hb.2 ▸ h.CK _ _ _ _ g) nv)
  exact c4 (show _ ∈ _ from (s.sy u _ b hb g).1 ▸ v) (s.sy u _ b hb g).2
/-- On a block of round i°, Ω* and the offset are read off the cells of lower rounds. -/
theorem SY.block (u : M.U) (f : M.Pl → M.Col) (x : σ.Pt × (Fin (L.io u.2.2 + 1) → M.Msg)) (c : M.lvl x.1 = L.io u.2.2) :
    ∃ (Ω : (σ.Pt → σ.Val) → Fin σ.k → σ.K) (y0 : (σ.Pt → σ.Val) → σ.K), (∀ g v, Ω (Function.update g x.1 v) = Ω g) ∧
      (∀ g a, y0 (Function.update g x.1 (a, (g x.1).2)) = y0 g) ∧ ∀ b, M.blk u _ x b → (L.V u f b ↔ Ω b.2 ∈ L.valid u) ∧
        (L.Eqn u f b ↔ L.y u b = (b.2 x.1).1 ⬝ᵥ Ω b.2 + y0 b.2) := by
  have l := fun g v => s.loc u.2.2 f (fun j => if c : j < L.io u.2.2 + 1 then x.2 ⟨j, c⟩ else x.2 0) _ _ _ (fun _ _ => rfl)
    fun j hj => h.low_upd x.1 g v j (by omega)
  refine ⟨fun g => L.Oms u.2.2 f _ fun j => g (M.low x.1 g j), fun g => L.y0 u.2.2 f _ (fun j => g (M.low x.1 g j)) (g x.1).2,
    fun g v => (l g v).1, fun g a => (congrFun (l g _).2 _).trans (by rw [Function.update_self]), fun b k => ?_⟩
  obtain ⟨z, w⟩ := x
  obtain ⟨a, rfl, rfl⟩ := k
  have e := s.loc u.2.2 f (M.msg u.1 b) (fun j => if c : j < L.io u.2.2 + 1 then pf (M.msg u.1) _ b ⟨j, c⟩ else
    pf (M.msg u.1) (L.io u.2.2 + 1) b 0) (M.coin u.1 b) (fun j => b.2 (M.low (M.pt u.1 (L.io u.2.2) b.1) b.2 j))
    (fun j hj => by rw [dif_pos (by omega)]; rfl) fun j hj => by rw [h.low_pt a.1 (s.lt _) j hj]; rfl
  rw [V, Eqn, e.1, e.2]
  exact ⟨Iff.rfl, Iff.rfl⟩
end Late

end QueryEngine
