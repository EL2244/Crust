import QuantumEngine.SwapCallBounds
import QuantumEngine.AbstractCallLemma
import QuantumEngine.SpongePaths
/-! The call lemma for the call on records; one call against Bad and against I. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
section abs
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {I A A0 T : E →ₗ[ℂ] E} {r : ℝ}
theorem Step.loc (h : Step (T * I) A A0 r) (c : Commute T I) (a : T * A = A) (a' : A * T = A) (b : T * A0 = A0) (b' : A0 * T = A0) :
    Step I A A0 r := by
  have l : ∀ {B}, T * B = B → T * I * B = I * B := fun e => by rw [c.eq, mul_assoc, e]
  have m : ∀ {B}, B * T = B → B * (T * I) = B * I := fun e => by rw [← mul_assoc, e]
  refine ⟨h.r0, h.a, h.a0, ((l b).symm.trans h.c.eq).trans (m b'), ?_, ?_, ?_⟩
  · have := h.out; rwa [mul_assoc, m a', ← mul_assoc, sub_mul, l a, ← sub_mul] at this
  · have := h.back; rwa [l a, mul_assoc, mul_sub, m a', ← mul_sub, ← mul_assoc] at this
  · have := h.stay; rwa [mul_sub, l a, l b, ← mul_sub, mul_assoc, sub_mul, m a', m b', ← sub_mul, ← mul_assoc] at this
theorem bd_conj (t : T * T = 1) (b : Bd T 1) (r0 : 0 ≤ r) {X Y Z : E →ₗ[ℂ] E} (h : Bd (X * Y * Z) r) :
    Bd (T * X * T * (T * Y * T) * (T * Z * T)) r := by
  rw [show T * X * T * (T * Y * T) * (T * Z * T) = T * (X * (T * T) * Y * (T * T) * Z) * T by noncomm_ring, t, mul_one, mul_one]
  exact (b.con h).con' b r0
theorem comm_conj (t : T * T = 1) (h : Commute I A) : Commute (T * I * T) (T * A * T) := by
  show _ = _
  rw [show T * I * T * (T * A * T) = T * (I * (T * T) * A) * T by noncomm_ring,
    show T * A * T * (T * I * T) = T * (A * (T * T) * I) * T by noncomm_ring, t, mul_one, mul_one, h.eq]
theorem Step.conj (t : T * T = 1) (b : Bd T 1) (h : Step I A A0 r) : Step (T * I * T) (T * A * T) (T * A0 * T) r := by
  have e : 1 - T * I * T = T * (1 - I) * T := by rw [mul_sub, sub_mul, mul_one, t]
  exact ⟨h.r0, (b.con h.a).con b, (b.con h.a0).con b, comm_conj t h.c, e ▸ bd_conj t b h.r0 h.out, e ▸ bd_conj t b h.r0 h.back,
    by rw [← sub_mul, ← mul_sub]; exact bd_conj t b (by positivity) h.stay⟩
theorem mean_abs {e u O : E →ₗ[ℂ] E} (se : e.IsSymmetric) (s : A.IsSymmetric) (z : e * O = 0) (z' : O * e = 0)
    (m : u† * (O * u) = A * (e + e)) (g : (e - u)† * (e - u) = e + e) (c : Commute A (e - u)) (n : (e - u) * e = e - u) :
    ((1 / 2 : ℝ) : ℂ) • ((e - u) ∘ₗ (e - u)†) * O * ((1 / 2 : ℝ) : ℂ) • ((e - u) ∘ₗ (e - u)†)
      = A * ((1 / 2 : ℝ) : ℂ) • ((e - u) ∘ₗ (e - u)†) := by
  have cN : (e - u)† * O * (e - u) = A * (e + e) := by
    rw [← m, map_sub, sym_adj se, sub_mul, z, zero_sub, neg_mul, mul_assoc, mul_sub, z', zero_sub, mul_neg, neg_neg]
  generalize e - u = N at *
  simp only [smul_mul_assoc, mul_smul_comm, ← Module.End.mul_eq_comp]
  rw [show N * N† * O * (N * N†) = N * (N† * O * N) * N† by noncomm_ring, cN, ← mul_assoc N, ← c.eq, mul_assoc A, mul_add, n,
    ← two_smul ℂ N, mul_smul_comm, smul_mul_assoc, smul_smul _ (2 : ℂ), mul_assoc]
  norm_num
end abs
theorem dg_bd {B : Type} [Fintype B] {f : B → ℂ} {c : ℝ} (c0 : 0 ≤ c) (h : ∀ b, ‖f b‖ ≤ c) : Bd (dg f) c := (bd_sq c0).2 fun v => by
  rw [reg_norm, reg_norm, mul_sum]
  exact sum_le_sum fun b _ => by
    rw [dg_ap, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h b) 2) (sq_nonneg _)
theorem pj_dg {B : Type} [Fintype B] (p : B → Prop) : pj p = dg fun b => if p b then 1 else 0 := by ext; simp [pj_ap]
theorem pd {B : Type} [Fintype B] (p : B → Prop) (f : B → ℂ) : Commute (pj p) (dg f) := by rw [pj_dg]; exact dg_comm _ _
variable {X : Type} [Fintype X] [DecidableEq X] (x : X) {j : ℕ} {C D : Rc X}
theorem rest_ins (h : x ∉ rows C) (y : X) : rest x C = C ∧ rest x (insert (x, y) C) = C := by
  have a : rest x C = C := filter_true_of_mem fun e he c => h (mem_image.2 ⟨e, he, c⟩)
  exact ⟨a, by rw [rest, filter_insert, if_neg (by simp)]; exact a⟩
theorem Q_comm {T : H X →ₗ[ℂ] H X} (s : T.IsSymmetric) (a : Commute T (e0 x)) (b : Commute T (up x)) : Commute T (Qx x) :=
  Commute.smul_right (Commute.mul_right (a.sub_right b) (comm_adj s (a.sub_right b))) _
theorem rest_up (f : Rc X → ℂ) : Commute (dg fun D => f (rest x D)) (up x) := by
    ext u D
    simp only [up, Module.End.mul_apply, pj_ap, r_adj, dg_ap, rest, filter_erase, mul_ite, mul_zero, mul_sum]
    refine if_congr Iff.rfl (sum_congr rfl fun y _ => ?_) rfl
    rw [erase_eq_of_notMem (s := filter _ D) (by simp), mul_left_comm]
theorem rest_Q {f : Rc X → ℂ} (h : ∀ D, starRingEnd ℂ (f D) = f D) : Commute (dg fun D => f (rest x D)) (Qx x) :=
  Q_comm x (dg_sym fun _ => h _) (pd _ _).symm (rest_up x f)
theorem rest_pj (p : Rc X → Prop) : Commute (pj fun D => p (rest x D)) (Qx x) := by
  rw [pj_dg]; exact rest_Q x (f := fun D => if p D then 1 else 0) fun D => by split_ifs <;> simp
theorem Q_thin {p : Rc X → Prop} {σ : ℝ} (σ0 : 0 ≤ σ) (a : ∀ D, p D → x ∈ rows D) (h : ∀ C, Mt univ univ C → x ∉ rows C →
    ∃ A : Finset X, (A.card : ℝ) ≤ σ * (Fintype.card X - C.card : ℕ) ∧ ∀ y, y ∉ cols C → p (insert (x, y) C) → y ∈ A) :
    Bd (pj p * Qx x) √(σ / 2) := (bd_sq (Real.sqrt_nonneg _)).2 fun v => by
  have k : ∀ u, ‖pj p (up x u)‖ ^ 2 ≤ σ * ‖u‖ ^ 2 := fun u => by
    rw [← Row.norm (x := x) fun D z => up_row' u D (pj_nz z).2, reg_norm u, mul_sum]
    simp only [reg_norm (an _ _)]
    rw [sum_comm]
    refine sum_le_sum fun C _ => ?_
    have e : ∀ y, an (x, y) (pj p (up x u)) C = if p (insert (x, y) C) then an (x, y) (up x u) C else 0 := fun y => by
      simp only [an_ap, pj_ap]; split_ifs <;> rfl
    simp only [e, an_up, mt_er]
    by_cases c : Mt univ univ C ∧ x ∉ rows C
    · have n : (0 : ℝ) < (Fintype.card X - C.card : ℕ) := Nat.cast_pos.2 (by have := free_pos c.1 c.2; omega)
      obtain ⟨A, a1, a2⟩ := h C c.1 c.2
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((div_le_iff₀ n).2 ((Nat.cast_le.2 (card_le_card
        (s := univ.filter fun y => y ∉ cols C ∧ p (insert (x, y) C)) fun y hy =>
          a2 y (mem_filter.1 hy).2.1 (mem_filter.1 hy).2.2)).trans a1)) (sq_nonneg _))
      rw [div_mul_eq_mul_div, mul_div_assoc, ← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases d : y ∈ cols C <;> by_cases d' : p (insert (x, y) C) <;>
        simp [c, d, d', mul_pow, div_eq_inv_mul, Real.sq_sqrt n.le, -Nat.cast_nonneg]
    · exact (sum_eq_zero fun y _ => by rw [if_neg fun k : _ ∧ _ ∧ _ => c ⟨k.1, k.2.1⟩]; simp).trans_le (by positivity)
  have n : ‖(e0 x - up x)† v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    have := (Qx_proj (x := x)).le v
    rw [← (Qx_proj (x := x)).ev_eq, Qx, ev_smul, ev_gram] at this; linarith
  rw [Real.sq_sqrt (by positivity), Module.End.mul_apply, Qx, LinearMap.smul_apply, map_smul, nsmul, comp_apply]
  generalize (e0 x - up x)† v = w at n
  rw [LinearMap.sub_apply, map_sub, e0, ← Module.End.mul_apply (pj p), pj_mul, pj_false (p := fun D => p D ∧ _) fun D k => k.2.2 (a D k.1),
    LinearMap.zero_apply, zero_sub, norm_neg]
  nlinarith [k w, mul_le_mul_of_nonneg_left n σ0]
variable (ph : X → ℝ) (j)
/-- The call on rests of size below j, and half its mean. -/
def Oj : H X →ₗ[ℂ] H X := pj (fun D => (rest x D).card < j) * Oq x fun y => ph y
def th (C : Rc X) : ℝ := if C.card < j then (∑ y, if y ∈ cols C then 0 else ph y) / (Fintype.card X - C.card : ℕ) else 0
def Aj : H X →ₗ[ℂ] H X := dg fun D => ((1 / 2 * th j ph (rest x D) : ℝ) : ℂ)
theorem Oc_eq : Oc x (fun y => ph y) j = cq (Qx x) (Oj x j ph) := by
  have c : Commute (pj fun D => (rest x D).card < j) (1 - 2 * Qx x) := by
    rw [two_mul]; exact (Commute.one_right _).sub_right ((rest_pj x (·.card < j)).add_right (rest_pj x (·.card < j)))
  rw [Oc, cq, cq, Oj, ← mul_assoc, ← mul_assoc, c.eq, mul_assoc (1 - _)]
theorem dg_Oj (p : Rc X → Prop) : Commute (pj p) (Oj x j ph) := Commute.mul_right (pj_comm _ _) (pd _ _)
theorem pj_Oj {p : Rc X → Prop} (h : ∀ D, Mt univ univ D → x ∈ rows D → (rest x D).card < j → p D) : pj p * Oj x j ph = Oj x j ph := by
  ext u D
  simp only [Oj, Oq, Module.End.mul_apply, pj_ap, dg_ap]
  split_ifs with a b c d e <;> try simp
  exact Or.inl (sum_eq_zero fun y _ => if_neg fun k => a (h D e (mem_rows.2 ⟨y, k⟩) d))
theorem up_mean : (up x)† * (Oj x j ph * up x) = Aj x j ph * (e0 x + e0 x) := by
  ext u C
  have a : ∀ y, an (x, y) (pj (Mt univ univ) (Oj x j ph (up x u))) C = if C.card < j then ph y * an (x, y) (up x u) C else 0 :=
    fun y => by
    by_cases k : Mt (univ.erase x) (univ.erase y) C
    · simp only [an_ap, Oj, Oq, Module.End.mul_apply, pj_ap, dg_ap, mt_er'.1 k, if_true, if_false,
        (rest_ins x (mt_er.1 k).2.1 y).2, one_y (mt_er'.1 k).2 (mem_insert_self _ _)]
    · rw [an_up, if_neg k, mul_zero, ite_self, an_ap, pj_ap]
      split_ifs with b d
      exacts [rfl, absurd (mt_er'.2 ⟨b, d⟩) k, rfl]
  nth_rw 1 [up]
  rw [adj_mul, adj_mul, adjoint_adjoint, sym_adj (dg_sym fun _ => Complex.conj_ofReal _), sym_adj (pj_proj _).sym]
  simp only [Module.End.mul_apply, dg_ap, r_ap, sum_ap, a, an_up, mt_er, Aj, LinearMap.add_apply, PiLp.add_apply, e0, pj_ap]
  by_cases c : Mt univ univ C ∧ x ∉ rows C
  swap; · rw [if_neg c, sum_eq_zero fun y _ => by rw [if_neg fun k : _ ∧ _ ∧ _ => c ⟨k.1, k.2.1⟩]; simp]; simp
  rw [if_pos c, (rest_ins x c.2 x).1, th]
  split_ifs
  swap; · simp
  rw [div_eq_inv_mul (∑ y, _), ← inv_sqrt_sq' (Nat.cast_nonneg _), mul_sum, mul_sum, mul_sum, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases d : y ∈ cols C
  · simp [d]
  · rw [if_pos ⟨c.1, c.2, d⟩, if_neg d]; push_cast; ring
variable {ph j} (p1 : ∀ y, |ph y| ≤ 1) (p0 : ∑ y, ph y = 0) (hj : 4096 * j ≤ Fintype.card X)
include p1 p0 hj
theorem Aj_bd : Bd (Aj x j ph) (1 / 8190) := dg_bd (by norm_num) fun D => by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos one_half_pos, th]
  generalize rest x D = C
  split_ifs with c
  swap; · norm_num
  have a : (∑ y, if y ∈ cols C then 0 else ph y) = -∑ y ∈ cols C, ph y := by
    rw [eq_neg_iff_add_eq_zero, ← p0, ← univ_inter (cols C), ← sum_ite_mem, univ_inter, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split_ifs <;> simp [p0]
  have b : |∑ y ∈ cols C, ph y| ≤ C.card := (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun y _ => p1 y).trans (by
    rw [nsmul_one]; exact_mod_cast card_image_le))
  have d : (4095 * C.card + 1 : ℝ) ≤ (Fintype.card X - C.card : ℕ) := by exact_mod_cast (by omega)
  have e : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  rw [a, abs_div, abs_neg, Nat.abs_cast, ← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith
omit p0 hj in
theorem Oj_bd : Bd (Oj x j ph) 1 := (proj_bd (pj_proj _)).con (dg_bd one_pos.le fun D => by
    split_ifs with m
    · by_cases c : ∃ y, (x, y) ∈ D
      · rw [one_y m c.choose_spec]; simpa using p1 _
      · rw [sum_eq_zero fun y _ => if_neg fun k => c ⟨y, k⟩]; simp
    · simp)
omit p1 p0 hj in
theorem row_thin : Bd (pj (fun D => x ∈ rows D) * Qx x) √(1 / 2) := Q_thin x one_pos.le (fun _ h => h) fun C m _ =>
  ⟨(cols C)ᶜ, by rw [one_mul, ← m.card.2, card_compl], fun y a _ => mem_compl.2 a⟩
omit p1 p0 hj in
theorem Q_mean : Qx x * Oj x j ph * Qx x = Aj x j ph * Qx x := by
  have pe : Proj (e0 x) := pj_proj _
  have z : e0 x * Oj x j ph = 0 := by
    rw [← pj_Oj x j ph (p := fun D => x ∈ rows D) fun _ _ h _ => h, ← mul_assoc, show e0 x * pj (fun D => x ∈ rows D) = 0 from
      (pj_mul _ _).trans (pj_false fun D k => k.1.2 k.2), zero_mul]
  have co : Commute (e0 x) (Oj x j ph) := dg_Oj x j ph _
  have ce : Commute (e0 x) (Aj x j ph) := pd _ _
  have cu : Commute (Aj x j ph) (up x) := rest_up x fun C => ((1 / 2 * th j ph C : ℝ) : ℂ)
  have s : (Aj x j ph).IsSymmetric := dg_sym fun _ => Complex.conj_ofReal _
  have g : (e0 x - up x)† * (e0 x - up x) = e0 x + e0 x := LinearMap.ext fun u => by
    rw [Module.End.mul_apply, N_gram, LinearMap.add_apply]
  have n : (e0 x - up x) * e0 x = e0 x - up x := by
    rw [sub_mul, pe.idem, show up x * e0 x = up x from LinearMap.ext fun v => by rw [Module.End.mul_apply, (e0_up v).2]]
  rw [Qx]
  exact mean_abs pe.sym s z (co.eq.symm.trans z) (up_mean x j ph) g (ce.symm.sub_right cu) n
theorem qry : Qry (Qx x) (Oj x j ph) (Aj x j ph) (Oj x j ph - Aj x j ph) (1 + 1 / 8190) := by
  have c : Commute (Aj x j ph) (Qx x) := rest_Q x (f := fun C => ((1 / 2 * th j ph C : ℝ) : ℂ)) fun _ => Complex.conj_ofReal _
  have o := Oj_bd x (j := j) p1
  have t := row_thin x
  have e := pj_Oj x j ph (p := fun D => x ∈ rows D) fun _ _ h _ => h
  have d := dg_Oj x j ph fun D => x ∈ rows D
  have p := pj_proj fun D => x ∈ rows D
  have q := Qx_proj (x := x)
  have a := Aj_bd x p1 p0 hj
  have m := Q_mean x (j := j) (ph := ph)
  generalize Qx x = Q, Oj x j ph = O, Aj x j ph = A, pj (fun D => x ∈ rows D) = P at *
  refine ⟨q, o, a.mono (by norm_num), o.sub a, by norm_num, ?_, ?_, m, c.symm⟩
  · have := t.adj (Real.sqrt_nonneg _)
    rw [adj_mul, sym_adj q.sym, sym_adj p.sym] at this
    rw [← e, ← mul_assoc]; exact this.con' o (Real.sqrt_nonneg _)
  · rw [← e, d.eq, mul_assoc]; exact o.con t
/-- F classifies records, and all but ϱn values of the cell keep the class of the rest. -/
theorem call_fwd {τ : Type} (F : Rc X → τ) {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) [∀ C, DecidablePred fun y => F (insert (x, y) C) ≠ F C]
    (h : ∀ C, C.card < j → ((univ.filter fun y => F (insert (x, y) C) ≠ F C).card : ℝ) ≤ ϱ * Fintype.card X) :
    ∃ A0, ∀ G : τ → Prop, Commute (pj fun D => G (F D)) A0 ∧
      ((∀ C D, C ⊆ D → G (F C) → G (F D) → F D = F C) → Step (pj fun D => G (F D)) (Oc x (fun y => ph y) j) A0 √(3.003 * ϱ)) ∧
      ((∀ C D, C ⊆ D → G (F C) → G (F D)) →
        Bd (pj (fun D => G (F D)) * Oc x (fun y => ph y) j * (1 - pj fun D => G (F D))) √(3.003 * ϱ)) := by
  have q := qry x p1 p0 hj
  have t : Thin (Qx x) (Oj x j ph) (Aj x j ph) (Oj x j ph - Aj x j ph) (pj fun D => (rest x D).card < j ∧ F D ≠ F (rest x D))
      √(4096 / 4095 * ϱ / 2) := by
    have := (Q_thin x (p := fun D => (rest x D).card < j ∧ F D ≠ F (rest x D)) (σ := 4096 / 4095 * ϱ) (by positivity)
      (fun D k => by_contra fun n => k.2 (by rw [(rest_ins x n x).1])) fun C m n => by
        by_cases c : C.card < j
        · have d : (4095 * Fintype.card X : ℝ) ≤ 4096 * (Fintype.card X - C.card : ℕ) := by exact_mod_cast (by omega)
          exact ⟨_, (h C c).trans (by nlinarith), fun y _ k => mem_filter.2 ⟨mem_univ _, by
            simpa only [(rest_ins x n y).2] using k.2⟩⟩
        · exact ⟨∅, by rw [card_empty, Nat.cast_zero]; positivity, fun y _ k => absurd ((rest_ins x n y).2 ▸ k.1) c⟩).adj
      (Real.sqrt_nonneg _)
    rw [adj_mul, sym_adj (Qx_proj (x := x)).sym, sym_adj (pj_proj _).sym] at this
    exact ⟨pj_proj _, Real.sqrt_nonneg _, this, dg_Oj _ _ _ _, pd _ _, (dg_Oj _ _ _ _).sub_right (pd _ _), rfl⟩
  have r1 : √(4096 / 4095 * ϱ / 2) * √(4 * (1 + 1 / 8190) ^ 2 + 2) ≤ √(3.003 * ϱ) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [Oc_eq]
  generalize hS : (pj fun D => (rest x D).card < j ∧ F D ≠ F (rest x D)) = S at t
  set T : H X →ₗ[ℂ] H X := pj fun D => (rest x D).card < j with hT
  have cS : ∀ p, Commute (pj p) S := fun p => hS ▸ pj_comm _ _
  have tO : T * Oj x j ph = Oj x j ph := pj_Oj x j ph fun _ _ _ h => h
  have cA : Commute T (cq (Qx x) (Oj x j ph)) := cq_comm (rest_pj x (·.card < j)) (dg_Oj _ _ _ _)
  have a : T * cq (Qx x) (Oj x j ph) = cq (Qx x) (Oj x j ph) := by rw [← Oc_eq, Oc, ← mul_assoc, (pj_proj _).idem]
  have b : T * cq0 (Qx x) (Oj x j ph) S = cq0 (Qx x) (Oj x j ph) S := by
    rw [cq0, mul_add, ← mul_assoc, ← mul_assoc, ((Commute.one_right T).sub_right (cS _)).eq, mul_assoc _ T, a, ← mul_assoc,
      (cS _).eq, mul_assoc S, tO]
  have b' : cq0 (Qx x) (Oj x j ph) S * T = cq0 (Qx x) (Oj x j ph) S :=
    (cq0_comm (cS _) (dg_Oj _ _ _ _) (cS _) (rest_pj x (·.card < j)) (dg_Oj _ _ _ _) rfl).eq.symm.trans b
  refine ⟨cq0 (Qx x) (Oj x j ph) S, fun G => ?_⟩
  have c1 := rest_pj x fun C => C.card < j ∧ G (F C)
  have e : (pj fun D => (rest x D).card < j ∧ G (F D)) * (1 - S) = (pj fun D => (rest x D).card < j ∧ G (F (rest x D))) * (1 - S) := by
    rw [← hS, ← pj_not, pj_mul, pj_mul]
    exact pj_congr fun D => and_congr_left fun k => and_congr_right fun l => by rw [not_not.1 (not_and.1 k l)]
  have cT : Commute T (pj fun D => G (F D)) := pj_comm _ _
  refine ⟨?_, fun g => Step.loc (T := T) ?_ cT a (cA.eq.symm.trans a) b b', fun g => Bd.mono ?_ r1⟩
  · have := (cq0_comm (cS _) (dg_Oj _ _ _ _) (cS _) c1 (dg_Oj x j ph _) e).eq
    rwa [← pj_mul, ← mul_assoc, b', cT.eq, mul_assoc, b] at this
  · rw [pj_mul]
    exact step q t (pj_proj _) (pj_proj _) (cS _) (dg_Oj _ _ _ _) (cS _) c1 (dg_Oj _ _ _ _) (pj_comm _ _) e (by
      rw [← hS, pj_mul, pj_mul]; exact pj_false fun D k => k.1.2.2 (g _ _ (filter_subset _ _) k.2.2 k.1.1.2))
      (Aj_bd x p1 p0 hj) (by norm_num) r1 (by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith)
  · have := enter q t (pj_proj _) (pj_proj _) (cS _) (dg_Oj _ _ _ _) (cS _) c1 (dg_Oj _ _ _ _) (pj_comm _ _) e
      (pj_mul_of' fun D k => ⟨k.1, g _ _ (filter_subset _ _) k.2⟩)
    rwa [← pj_mul, mul_assoc, mul_sub, ← mul_assoc _ T, ← cA.eq, a, ← mul_sub, ← mul_assoc, cT.eq, mul_assoc _ T, a] at this
theorem call_inv {τ : Type} (F : Rc X → τ) {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) [∀ C, DecidablePred fun y => F (insert (y, x) C) ≠ F C]
    (h : ∀ C, C.card < j → ((univ.filter fun y => F (insert (y, x) C) ≠ F C).card : ℝ) ≤ ϱ * Fintype.card X) :
    ∃ A0, ∀ G : τ → Prop, Commute (pj fun D => G (F D)) A0 ∧ ((∀ C D, C ⊆ D → G (F C) → G (F D) → F D = F C) →
      Step (pj fun D => G (F D)) (tr * Oc x (fun y => ph y) j * tr) A0 √(3.003 * ϱ)) ∧ ((∀ C D, C ⊆ D → G (F C) → G (F D)) →
        Bd (pj (fun D => G (F D)) * (tr * Oc x (fun y => ph y) j * tr) * (1 - pj fun D => G (F D))) √(3.003 * ϱ)) := by
  obtain ⟨A0, a⟩ := call_fwd x p1 p0 hj (fun D => F (tp D)) ϱ0 fun C c => by
    convert h (tp C) (tp_card C ▸ c) using 4 with y
    rw [show tp (insert (x, y) C) = insert (y, x) (tp C) from map_insert _ _ _]
  have t : (tr * tr : H X →ₗ[ℂ] H X) = 1 := LinearMap.ext tr_tr
  have b : Bd (tr : H X →ₗ[ℂ] H X) 1 := (bd_sq one_pos.le).2 fun v => by rw [tr_norm]; simp
  refine ⟨tr * A0 * tr, fun G => ?_⟩
  have e : (pj fun D => G (F D)) = tr * (pj fun D => G (F (tp D))) * tr := by
    ext u D
    have ta : ∀ (ψ : H X) D, tr ψ D = ψ (tp D) := fun _ _ => rfl
    simp only [Module.End.mul_apply, ta, pj_ap, tp_tp]
  have s : ∀ {C D : Rc X}, C ⊆ D → tp C ⊆ tp D := map_subset_map.2
  rw [e]
  exact ⟨comm_conj t (a G).1, fun g => ((a G).2.1 fun C D k => g _ _ (s k)).conj t b, fun g => by
    rw [show 1 - tr * (pj fun D => G (F (tp D))) * tr = tr * (1 - pj fun D => G (F (tp D))) * tr by rw [mul_sub, sub_mul, mul_one, t]]
    exact bd_conj t b (Real.sqrt_nonneg _) ((a G).2.2 fun C D k => g _ _ (s k))⟩
/-- The call in direction b (true: inverse). -/
def Ob (b : Bool) (x : X) (ph : X → ℝ) (j : ℕ) : H X →ₗ[ℂ] H X :=
  if b then tr * Oc x (fun y => ph y) j * tr else Oc x (fun y => ph y) j
variable {I Dg : Type} {S : Spg X I Dg} {p pc pc' : ℝ} (f : S.Flat p pc) (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p) (j1 : 1 ≤ j)
include f c j1
/-- Call j moves Bad by at most √(3.003 j (p + p_c)); p_c' is p_c or 0. -/
theorem bad_call (b : Bool) : Bd (pj S.Bad * Ob b x ph j * (1 - pj S.Bad)) √(3.003 * (j * (p + pc'))) := by
  have := f.p0; have := f.c0
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have z : 0 ≤ j * (p + pc') := by rcases c with rfl | ⟨rfl, -⟩ <;> positivity
  have k : ∀ (e : X → X × X) C, (¬ S.Bad C → ((univ.filter fun y => S.Bad (insert (e y) C)).card : ℝ) ≤ j * (p + pc') * Fintype.card X) →
      ((univ.filter fun y => S.Bad (insert (e y) C) ≠ S.Bad C).card : ℝ) ≤ j * (p + pc') * Fintype.card X := fun e C h => by
    by_cases d : S.Bad C
    · rw [filter_false_of_mem fun y _ n => n (propext (iff_of_true (d.mono (subset_insert _ _)) d))]; simp; positivity
    · exact le_trans (Nat.cast_le.2 (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, by_contra fun n =>
        (mem_filter.1 hy).2 (propext (iff_of_false n d))⟩)) (h d)
  cases b
  · obtain ⟨_, a⟩ := call_fwd x p1 p0 hj S.Bad z fun C l => k (fun y => (x, y)) C fun n => (Spg.bad_fwd f l n x).trans
      (mul_le_mul_of_nonneg_right (by rcases c with rfl | ⟨rfl, c, -⟩ <;> split_ifs <;> push_cast <;> nlinarith) (Nat.cast_nonneg _))
    exact (a fun q => q).2.2 fun _ _ => Spg.Bad.mono
  · obtain ⟨_, a⟩ := call_inv x p1 p0 hj S.Bad z fun C l => k (fun y => (y, x)) C fun n => (Spg.bad_inv f l n x).trans
      (mul_le_mul_of_nonneg_right (by rcases c with rfl | ⟨rfl, c, _⟩ <;> split_ifs <;> push_cast <;> nlinarith) (Nat.cast_nonneg _))
    exact (a fun q => q).2.2 fun _ _ => Spg.Bad.mono
/-- I: one path for each digest. -/
def Spg.Uq (S : Spg X I Dg) {k : ℕ} (d : Fin k → Dg) (T : Set (List (X × X))) : Prop :=
  ∀ i, ∃ l, ∀ l', l' ∈ T ∧ S.cut (S.en l') = d i ↔ l' = l
theorem ty_call {k : ℕ} (k1 : 1 ≤ k) (d : Fin k → Dg) (b : Bool) : ∃ A0, (∀ G : _ → Prop, Commute (pj fun D => G (S.Ty d D)) A0) ∧
    Step (pj fun D => S.Uq d (S.Ty d D)) (Ob b x ph j) A0 √(3.003 * (k * p + j * pc')) := by
  have := f.p0; have := f.c0
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast j1
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have z : 0 ≤ k * p + j * pc' := by rcases c with rfl | ⟨rfl, -⟩ <;> positivity
  have g : ∀ C D, C ⊆ D → S.Uq d (S.Ty d C) → S.Uq d (S.Ty d D) → S.Ty d D = S.Ty d C := fun C D s a a' =>
    (Spg.Ty_mono s).antisymm' fun l m => by
      obtain ⟨i, e⟩ := m.2
      obtain ⟨u, hu⟩ := a i
      obtain ⟨v, hv⟩ := a' i
      have := (hu u).2 rfl
      exact ((hv l).1 ⟨m, e⟩).trans ((hv u).1 ⟨Spg.Ty_mono s this.1, this.2⟩).symm ▸ this.1
  cases b
  · obtain ⟨A0, a⟩ := call_fwd x p1 p0 hj (S.Ty d) z fun C l => (Spg.ty_fwd f l x).trans
      (mul_le_mul_of_nonneg_right (by rcases c with rfl | ⟨rfl, c, -⟩ <;> split_ifs <;> push_cast <;> nlinarith) (Nat.cast_nonneg _))
    exact ⟨A0, fun G => (a G).1, (a _).2.1 g⟩
  · obtain ⟨A0, a⟩ := call_inv x p1 p0 hj (S.Ty d) z fun C l => (Spg.ty_inv f l x).trans
      (mul_le_mul_of_nonneg_right (by rcases c with rfl | ⟨rfl, c, _⟩ <;> split_ifs <;> push_cast <;> nlinarith) (Nat.cast_nonneg _))
    exact ⟨A0, fun G => (a G).1, (a _).2.1 g⟩

end QueryEngine.IdealPermModel
