import QuantumEngine.RecordGram
/-! Reach, mixed sizes, and nearness to harmonic vectors. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical
theorem gapfn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (p : Pos A)
    {l : ℝ} (g : ∀ x, l * ev A x ≤ ‖A x‖ ^ 2) : ∃ P, Proj P ∧ (∀ K : Submodule ℂ E, (∀ v ∈ K, A v ∈ K) → ∀ v ∈ K, P v ∈ K) ∧
      ∀ f, ev A (P f) = 0 ∧ l * ‖f - P f‖ ^ 2 ≤ ev A f := by
  obtain ⟨P, h⟩ := exists_fn p.sym fun σ => ((if σ = 0 then 1 else 0 : ℝ) : ℂ)
  have q : Proj P := ⟨fn_sym p.sym h, ext_eig p.sym fun σ v hv => by
    rw [Module.End.mul_apply, h σ v hv, map_smul, h σ v hv]; by_cases c : σ = 0 <;> simp [c]⟩
  refine ⟨P, q, h.inv p.sym, fun f => ?_⟩
  rw [show ‖f - P f‖ ^ 2 = ‖f‖ ^ 2 - ‖P f‖ ^ 2 from eq_sub_of_add_eq' (q.pyth f)]
  simp only [(isFn_self (X := A)).ev (g := fun σ => σ) p.sym, h.co p.sym, ← sum_co p.sym, ← sum_sub_distrib, mul_sum]
  refine ⟨sum_eq_zero fun i _ => by split_ifs with c <;> simp [c], sum_le_sum fun i _ => ?_⟩
  have a := g (eb p.sym i)
  have b : 0 ≤ el p.sym i := el_eq p.sym i ▸ p.nonneg _
  rw [← el_eq, eb_eig, nsmul, eb_norm, mul_one, sq] at a
  split_ifs with c
  · simp [c]
  · simpa using mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right a (b.lt_of_ne' c)) (co_nonneg p.sym f i)
variable {X : Type} [Fintype X] [DecidableEq X] {R Q : Finset X} {D C π : Rc X} {ψ χ : H X} {j : ℕ} {s : ℕ → Prop}
theorem adj_an (e : X × X) (φ : H X) (D) : (an e)† φ D = if e ∈ D then φ (D.erase e) else 0 := by
  refine congrArg (· D) (ext_inner_right ℂ (y := WithLp.toLp 2 fun D => if e ∈ D then φ (D.erase e) else 0) fun v => ?_)
  simp only [adjoint_inner_left, PiLp.inner_apply, RCLike.inner_apply', an_ap, apply_ite (starRingEnd ℂ), map_zero, ite_mul,
    zero_mul, sum_ins e, mul_ite, mul_zero]
  exact sum_congr rfl fun C _ => if_ctx_congr Iff.rfl (fun _ => rfl) fun c => by rw [erase_insert c]
theorem an_norm (e : X × X) (φ : H X) : ‖an e φ‖ ^ 2 = ‖pj (e ∈ ·) φ‖ ^ 2 := by
  rw [pj_norm, reg_norm]
  refine ((sum_congr rfl fun C _ => ?_).trans (sum_ins e fun D => ‖φ D‖ ^ 2).symm).trans (sum_congr rfl fun _ _ => by congr)
  rw [an_ap]; split_ifs <;> simp
theorem an_all (h : ∀ D, ψ D ≠ 0 → D.card ≤ j) : ∑ e, ‖an e ψ‖ ^ 2 ≤ j * ‖ψ‖ ^ 2 := by
  simp only [an_norm, pj_norm]
  rw [sum_comm, reg_norm, mul_sum]
  refine sum_le_sum fun D _ => ?_
  by_cases z : ψ D = 0
  · simp [z]
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h D z)) (sq_nonneg ‖ψ D‖)
theorem an_pj (e : X × X) (s : ℕ → Prop) (ψ : H X) :
    an e (pj (fun D => s D.card) ψ) = pj (fun D => s (D.card + 1)) (an e ψ) := by
  ext C; by_cases c : e ∈ C <;> simp [an_ap, pj_ap, c]
theorem Nul.pj (n : Nul ψ) (s : ℕ → Prop) : Nul (pj (fun D => s D.card) ψ) :=
  ⟨fun x => by simp only [an_pj, ← map_sum, n.1, map_zero], fun y => by simp only [an_pj, ← map_sum, n.2, map_zero]⟩
theorem Nul.add (n : Nul ψ) (m : Nul χ) : Nul (ψ + χ) :=
  ⟨fun x => by simp only [map_add, sum_add_distrib, n.1, m.1, add_zero], fun x => by
    simp only [map_add, sum_add_distrib, n.2, m.2, add_zero]⟩
theorem Nul.smul (n : Nul ψ) (c : ℂ) : Nul (c • ψ) :=
  ⟨fun x => by simp only [map_smul, ← smul_sum, n.1, smul_zero], fun x => by simp only [map_smul, ← smul_sum, n.2, smul_zero]⟩
def OnS (R Q : Finset X) (s : ℕ → Prop) : Submodule ℂ (H X) := LinearMap.eqLocus (pj fun D => Mt R Q D ∧ s D.card) 1
theorem on_iff : On R Q s ψ ↔ ψ ∈ OnS R Q s := pj_fix_iff.symm
theorem On.mono {s' : ℕ → Prop} (o : On R Q s ψ) (h : ∀ i, s i → s' i) : On R Q s' ψ := fun D z => (o D z).imp_right (h _)
theorem On.add (a : On R Q s ψ) (b : On R Q s χ) : On R Q s (ψ + χ) := on_iff.2 (add_mem (on_iff.1 a) (on_iff.1 b))
theorem On.sub (a : On R Q s ψ) (b : On R Q s χ) : On R Q s (ψ - χ) := on_iff.2 (sub_mem (on_iff.1 a) (on_iff.1 b))
theorem On.smul (a : On R Q s ψ) (c : ℂ) : On R Q s (c • ψ) := on_iff.2 (Submodule.smul_mem _ c (on_iff.1 a))
theorem pj_nz {B : Type} [Fintype B] {q : B → Prop} {x : Reg B ℂ} {b : B} (h : pj q x b ≠ 0) : q b ∧ x b ≠ 0 := by
  rw [pj_ap] at h; split_ifs at h with c; exacts [⟨c, h⟩, absurd rfl h]
theorem On.pj (a : On R Q s ψ) (s' : ℕ → Prop) : On R Q (fun i => s i ∧ s' i) (pj (fun D => s' D.card) ψ) := fun D z =>
  ⟨(a D (pj_nz z).2).1, (a D (pj_nz z).2).2, (pj_nz z).1⟩
/-- Rows and columns swapped. -/
def tp (D : Rc X) : Rc X := D.map (Equiv.prodComm X X).toEmbedding
def tr : H X →ₗ[ℂ] H X where
  toFun ψ := WithLp.toLp 2 fun D => ψ (tp D)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mem_tp {e : X × X} : e ∈ tp D ↔ e.swap ∈ D := mem_map_equiv
theorem tp_tp (D : Rc X) : tp (tp D) = D := by ext e; simp [mem_tp]
theorem tp_card (D : Rc X) : (tp D).card = D.card := card_map _
theorem tr_tr (ψ : H X) : tr (tr ψ) = ψ := by ext D; exact congrArg ψ (tp_tp D)
theorem tp_sum {M : Type} [AddCommMonoid M] (f : Rc X → M) : ∑ D, f (tp D) = ∑ D, f D :=
  Equiv.sum_comp (Function.Involutive.toPerm tp tp_tp) f
theorem tr_norm (ψ : H X) : ‖tr ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by rw [reg_norm, reg_norm]; exact tp_sum fun D => ‖ψ D‖ ^ 2
theorem mt_tp : Mt R Q (tp D) ↔ Mt Q R D := by
  simp only [Mt, mem_tp, Prod.forall, Prod.swap, Prod.mk.injEq]; grind
theorem an_tr (x y : X) (ψ : H X) : an (x, y) (tr ψ) = tr (an (y, x) ψ) := by
  ext C; exact if_congr (mem_tp (e := (y, x))).symm rfl (congrArg ψ (map_insert _ _ _))
theorem On.tr (o : On R Q s ψ) : On Q R s (tr ψ) := fun D z => ⟨mt_tp.1 (o _ z).1, tp_card D ▸ (o _ z).2⟩
theorem Nul.tr (n : Nul ψ) : Nul (tr ψ) :=
  ⟨fun x => by simp only [an_tr, ← map_sum, n.2, map_zero], fun x => by simp only [an_tr, ← map_sum, n.1, map_zero]⟩
theorem V_tr (e : R.card = Q.card) (ψ : H X) : V R Q (tr ψ) = tr (V Q R ψ) := by
  ext π
  refine (sum_congr rfl fun D _ => ?_).trans (tp_sum _)
  exact if_congr (and_congr (and_congr mt_tp.symm (by rw [tp_card, e])) map_subset_map.symm) (by rw [tp_card, e]; rfl) rfl
theorem wt_pos (m : ℕ) : 0 < wt m := by unfold wt; positivity
def r (x : X) : H X →ₗ[ℂ] H X := ∑ y, an (x, y)
theorem r_ap (x : X) (ψ : H X) : r x ψ = ∑ y, an (x, y) ψ := LinearMap.sum_apply _ _ _
theorem r_adj (x : X) (φ : H X) (D) : (r x)† φ D = ∑ y, if (x, y) ∈ D then φ (D.erase (x, y)) else 0 := by
  simp only [r, map_sum, LinearMap.sum_apply, sum_ap, adj_an]
theorem up_row (R Q : Finset X) (j : ℕ) (x : X) (φ : H X) : ∃ φ', On R Q (· + 1 = j) φ' ∧
    V R Q (pj (fun D => Mt R Q D ∧ D.card = j) ((r x)† φ)) = V R Q φ' := by
  refine ⟨((wt (R.card - j) / wt (R.card - (j - 1)) : ℝ) : ℂ) • pj (fun C => (Mt R Q C ∧ C.card + 1 = j) ∧ x ∈ R ∧ x ∉ rows C) φ,
    On.smul (fun D z => (pj_nz z).1.1) _, ?_⟩
  ext π
  simp only [V_ap]
  by_cases f : Full R Q π
  swap; · simp [f]
  rw [sum_congr rfl (g := fun D => ∑ y, if (x, y) ∈ D then (if D ⊆ π ∧ D.card = j then
    (wt (R.card - j) : ℂ) * φ (D.erase (x, y)) else 0) else 0) fun D _ => by
      by_cases a : D ⊆ π <;> by_cases b : D.card = j <;> simp [f, a, b, pj_ap, r_adj, mul_sum, f.1.sub], sum_comm]
  simp only [sum_ins]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  by_cases c : C ⊆ π ∧ (Mt R Q C ∧ C.card + 1 = j) ∧ x ∈ R ∧ x ∉ rows C
  · obtain ⟨y, a, b⟩ := f.one c.2.2.1
    have n : (x, y) ∉ C := fun k => c.2.2.2 (mem_rows.2 ⟨y, k⟩)
    rw [sum_eq_single y (fun y' _ ne => by
      rw [if_neg fun k : _ ⊆ π ∧ _ => ne (b _ (k.1 (mem_insert_self _ _))), ite_self]) (by simp), if_neg n,
      if_pos ⟨insert_subset a c.1, (card_insert_of_notMem n).trans c.2.1.2⟩, if_pos ⟨f, c.1⟩, erase_insert n, PiLp.smul_apply,
      pj_ap, if_pos c.2, ← c.2.1.2, Nat.add_sub_cancel, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ (wt_pos _).ne']
  · rw [sum_eq_zero fun y _ => ite_eq_left_iff.2 fun n => if_neg fun k => c ⟨(subset_insert _ _).trans k.1,
      ⟨((mt_ins n).1 (f.1.sub k.1)).1, (card_insert_of_notMem n).symm.trans k.2⟩, ((mt_ins n).1 (f.1.sub k.1)).2.1⟩]
    refine (ite_eq_right_iff.2 fun k => ?_).symm
    rw [PiLp.smul_apply, pj_ap, if_neg fun d => c ⟨k.2, d⟩]; simp
theorem tr_sym : (tr : H X →ₗ[ℂ] H X).IsSymmetric := fun a b => by
  simp only [PiLp.inner_apply]
  rw [← tp_sum]; exact sum_congr rfl fun D _ => congrArg (⟪a ·, _⟫_ℂ) (tp_tp D)
theorem split (e : R.card = Q.card) (o : On R Q (· = j) χ) : ∃ γ φ, On R Q (· = j) γ ∧ Nul (χ - γ) ∧
    (∀ u, On R Q (· = j) u → Nul u → ⟪γ, u⟫_ℂ = 0) ∧ On R Q (· + 1 = j) φ ∧ V R Q γ = V R Q φ := by
  let K : Submodule ℂ (H X) :=
    { carrier := {γ | On R Q (· = j) γ ∧ (∀ u, On R Q (· = j) u → Nul u → ⟪γ, u⟫_ℂ = 0) ∧
        ∃ φ, On R Q (· + 1 = j) φ ∧ V R Q γ = V R Q φ}
      add_mem' := fun ⟨a, b, φ, c, d⟩ ⟨a', b', φ', c', d'⟩ => ⟨a.add a', fun u p q => by
        rw [inner_add_left, b u p q, b' u p q, add_zero], _, c.add c', by rw [map_add, map_add, d, d']⟩
      zero_mem' := ⟨fun _ z => absurd rfl z, fun _ _ _ => inner_zero_left _, 0, fun _ z => absurd rfl z, rfl⟩
      smul_mem' := fun t _ ⟨a, b, φ, c, d⟩ => ⟨a.smul t, fun u p q => by rw [inner_smul_left, b u p q, mul_zero], _, c.smul t,
        by rw [map_smul, map_smul, d]⟩ }
  obtain ⟨γ, ⟨a, b, φ, c, d⟩, v, hv, rfl⟩ := K.exists_add_mem_mem_orthogonal χ
  have ov := o.sub a
  have k : ∀ {R Q : Finset X} {u} x φ, On R Q (· = j) u →
      ⟪pj (fun D => Mt R Q D ∧ D.card = j) ((r x)† φ), u⟫_ℂ = ⟪φ, ∑ y, an (x, y) u⟫_ℂ := fun x φ p => by
    rw [(pj_proj _).sym, pj_fix_iff.2 p, adjoint_inner_left, r_ap]
  refine ⟨γ, φ, a, ?_, b, c, d⟩
  rw [add_sub_cancel_left] at ov ⊢
  refine ⟨fun x => inner_self_eq_zero.1 ((k x _ ov).symm.trans (hv _ ⟨fun D z => (pj_nz z).1, fun u p q => by
    rw [k x _ p, q.1, inner_zero_right], up_row R Q j x _⟩)), fun y => ?_⟩
  obtain ⟨φ', c', d'⟩ := up_row Q R j y (∑ x, an (y, x) (tr v))
  have := (k y _ ov.tr).symm.trans ((tr_sym _ _).symm.trans (hv _ ⟨On.tr fun D z => (pj_nz z).1, fun u p q => by
    rw [tr_sym, k y _ p.tr, q.tr.1, inner_zero_right], _, c'.tr, by rw [V_tr e, V_tr e, d']⟩))
  rw [inner_self_eq_zero] at this
  simpa only [an_tr, ← map_sum, tr_tr, map_zero] using congrArg tr this
theorem cutp (j : ℕ) (ψ : H X) : ψ = pj (fun D => D.card = j) ψ + pj (fun D => ¬ D.card = j) ψ := by rw [pj_not]; simp
/-- Harmonic vectors describe every state that records of their size describe. -/
theorem reach (e : R.card = Q.card) (j : ℕ) : ∀ χ, On R Q (· < j) χ → ∃ ψ, On R Q (· < j) ψ ∧ Nul ψ ∧ V R Q ψ = V R Q χ := by
  induction j with
  | zero => exact fun χ o => ⟨0, fun _ z => absurd rfl z, ⟨by simp, by simp⟩, congrArg _ (by
      ext D; exact (by_contra fun z => Nat.not_lt_zero _ (o D z).2 : χ D = 0).symm)⟩
  | succ j ih =>
    intro χ o
    have t := (o.pj (· = j)).mono fun _ a => a.2
    obtain ⟨γ, φ, a, b, -, c, d⟩ := split e t
    obtain ⟨ψ, p, q, w⟩ := ih _ ((c.mono (by omega)).add ((o.pj (¬ · = j)).mono (by omega)))
    refine ⟨_, ((t.sub a).mono (by omega)).add (p.mono (by omega)), b.add q, ?_⟩
    rw [map_add, w, map_add, map_sub, d, ← add_assoc, sub_add_cancel, ← map_add, ← cutp]
/-- |ψ|² ≤ |Vψ|² ≤ (1 + ε)|ψ|². -/
theorem iso (e : R.card = Q.card) {t : ℕ} (h : 2 * t < R.card) (j : ℕ) (l : j ≤ t + 1) : ∀ ψ, On R Q (· < j) ψ → Nul ψ →
    ‖ψ‖ ^ 2 ≤ ‖V R Q ψ‖ ^ 2 ∧ ‖V R Q ψ‖ ^ 2 ≤ (1 + t / (R.card - 2 * t)) * ‖ψ‖ ^ 2 := by
  induction j with
  | zero => intro ψ o _; rw [show ψ = 0 by ext D; exact by_contra fun z => Nat.not_lt_zero _ (o D z).2]; simp
  | succ j ih =>
    intro ψ o n
    have t1 := (o.pj (· = j)).mono fun _ a => a.2
    have t2 : On R Q (· < j) _ := (o.pj (¬ · = j)).mono (by omega)
    have a := ih (by omega) _ t2 (n.pj (¬ · = j))
    have b := gform e t1 (n.pj (· = j)) (by omega) fun _ => True
    have c := (pj_proj fun D : Rc X => D.card = j).pyth ψ
    have d : (j : ℝ) / (R.card - 2 * j) ≤ t / (R.card - 2 * t) := by
      have : (2 * t : ℝ) < R.card := by exact_mod_cast h
      have : (j : ℝ) ≤ t := by exact_mod_cast (by omega : j ≤ t)
      exact div_le_div₀ (by positivity) this (by linarith) (by linarith)
    rw [pj_true fun _ => trivial, Module.End.one_apply, nsq] at b
    rw [← pj_not] at c
    rw [show V R Q ψ = _ from (congrArg _ ((cutp j ψ).trans (add_comm _ _))).trans (map_add _ _ _), nadd,
      orth e t1 (n.pj (· = j)) t2, ← c]
    have := mul_le_mul_of_nonneg_right d (sq_nonneg ‖pj (fun D : Rc X => D.card = j) ψ‖)
    constructor <;> simp only [Complex.zero_re] <;> linarith [a.1, a.2, b.1, b.2]
theorem r_supp (o : On R Q (· = j) ψ) {x : X} (z : r x ψ C ≠ 0) : Mt R Q C ∧ C.card + 1 = j ∧ x ∈ R ∧ x ∉ rows C := by
  rw [r_ap, sum_ap] at z
  obtain ⟨y, -, k⟩ := exists_ne_zero_of_sum_ne_zero z
  rw [an_ap] at k; split_ifs at k with c
  exacts [absurd rfl k, ⟨((mt_ins c).1 (o _ k).1).1, (card_insert_of_notMem c).symm.trans (o _ k).2, ((mt_ins c).1 (o _ k).1).2.1⟩]
theorem an_A (g : H X) (x y : X) (C) : an (x, y) (pj (fun D => Mt R Q D ∧ D.card = j) (∑ x, (r x)† (r x g))) C
    = if (Mt R Q C ∧ C.card + 1 = j) ∧ (x ∈ R ∧ x ∉ rows C) ∧ y ∈ Q ∧ y ∉ cols C then
      r x g C + ∑ e ∈ C, an (x, y) (r e.1 g) (C.erase e) else 0 := by
  rw [an_ap]
  by_cases c : (x, y) ∈ C
  · rw [if_pos c, if_neg fun k => k.2.1.2 (mem_rows.2 ⟨y, c⟩)]
  rw [if_neg c, pj_ap]
  refine @if_congr _ _ _ (_) (_) _ _ _ _ (by rw [mt_ins c, card_insert_of_notMem c]; tauto) ?_ rfl
  simp only [sum_ap, r_adj]
  rw [← Fintype.sum_prod_type' fun a b => if (a, b) ∈ insert (x, y) C then r a g ((insert (x, y) C).erase (a, b)) else 0]
  simp only [Prod.mk.eta, ← sum_filter, filter_univ_mem, sum_insert c, erase_insert c]
  exact congrArg _ (sum_congr rfl fun e he => by
    rw [an_ap, if_neg fun k => c (mem_of_mem_erase k), erase_insert_of_ne fun k : (x, y) = e => c (k ▸ he)])
theorem an_r (o : On R Q (· = j) ψ) {x y : X} {e : X × X} (z : an (x, y) (r e.1 ψ) (C.erase e) ≠ 0) :
    (x ∈ R ∧ x ∉ rows C) ∧ y ∈ Q ∧ (y = e.2 ∨ y ∉ cols C) := by
  rw [an_ap] at z; split_ifs at z with c
  · exact absurd rfl z
  obtain ⟨a, -, -, b⟩ := r_supp o z
  have := ((mt_ins c).1 a).2
  simp only [mem_rows, mem_cols, mem_insert, mem_erase, Ne, Prod.ext_iff] at *; grind
theorem near_row (R Q : Finset X) (j : ℕ) : ∃ P, Proj P ∧ ∀ f, On R Q (· = j) f → On R Q (· = j) (P f) ∧
    (∀ x, ∑ y, an (x, y) (P f) = 0) ∧ ((∀ y, ∑ x, an (x, y) f = 0) → ∀ y, ∑ x, an (x, y) (P f) = 0) ∧
    (Q.card - 2 * j + 2) * ‖f - P f‖ ^ 2 ≤ ∑ x, ‖∑ y, an (x, y) f‖ ^ 2 := by
  have pm := pj_proj fun D => Mt R Q D ∧ D.card = j
  have ea : ∀ f, ev (pj (fun D => Mt R Q D ∧ D.card = j) * (∑ x, (r x)† ∘ₗ r x) * pj fun D => Mt R Q D ∧ D.card = j) f
      = ∑ x, ‖r x (pj (fun D => Mt R Q D ∧ D.card = j) f)‖ ^ 2 := fun f => by simp only [ev_sandwich pm.sym, ev_sum, ev_gram']
  obtain ⟨P, p, i, k⟩ := gapfn ((show Pos (∑ x : X, (r x)† ∘ₗ r x) from Pos.sum univ fun x _ => pos_gram' (r x)).sandwich pm.sym)
      (l := Q.card - 2 * j + 2) fun f => by
    have o : On R Q (· = j) (pj (fun D => Mt R Q D ∧ D.card = j) f) := fun D z => (pj_nz z).1
    simp only [ea, Module.End.mul_apply, LinearMap.sum_apply, comp_apply]
    generalize pj (fun D => Mt R Q D ∧ D.card = j) f = g at o
    rcases j with _ | j
    · rw [sum_eq_zero fun x _ => by rw [show r x g = 0 by ext C; exact by_contra fun z => nomatch (r_supp o z).2.1]; simp]
      simp
    rw [← pm.ev_eq, ev, sum_inner, sum_congr rfl (g := fun x => ⟪r x g, ((Q.card - j : ℝ) : ℂ) • r x g + ∑ e : X × X,
      (an e)† (r x (r e.1 g) - an (x, e.2) (r e.1 g))⟫_ℂ) fun x _ => ?_]
    · simp only [inner_add_right, inner_sum, adjoint_inner_right, inner_sub_right, sum_add_distrib, sum_sub_distrib,
        Fintype.sum_prod_type, ← sum_inner, ← r_ap, Complex.add_re, Complex.sub_re, Complex.re_sum, re_smul_right, nsq, ← mul_sum]
      have a : 0 ≤ ∑ x, ∑ x', (⟪r x' (r x g), r x (r x' g)⟫_ℂ).re := sum_nonneg fun x _ => sum_nonneg fun x' _ => by
        rw [show r x' (r x g) = r x (r x' g) by simp only [r_ap, map_sum, an_comm (x', _)]; exact sum_comm, nsq]; positivity
      have b := sum_le_sum fun x (_ : x ∈ univ) => an_all (ψ := r x g) (j := j) fun D z => by have := (r_supp o z).2.1; omega
      have c := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun x' (_ : x' ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) =>
        show 2 * (⟪an (x', y) (r x g), an (x, y) (r x' g)⟫_ℂ).re ≤ ‖an (x', y) (r x g)‖ ^ 2 + ‖an (x, y) (r x' g)‖ ^ 2 by
          linarith [nsub (an (x', y) (r x g)) (an (x, y) (r x' g)), sq_nonneg ‖an (x', y) (r x g) - an (x, y) (r x' g)‖]
      simp only [Fintype.sum_prod_type, ← mul_sum, sum_add_distrib] at b c
      rw [sum_comm (f := fun x x' => ∑ y, ‖an (x, y) (r x' g)‖ ^ 2)] at c
      push_cast; linarith
    rw [adjoint_inner_left]
    refine sum_congr rfl fun C _ => ?_
    by_cases z : r x g C = 0
    · simp [z]
    obtain ⟨m, c, d⟩ := r_supp o z
    congr 1
    rw [r_ap x (pj _ _), sum_ap, PiLp.add_apply, sum_ap]
    simp only [an_A, m, c, d, true_and, not_false_iff, ← mem_sdiff, adj_an, ← sum_filter, filter_univ_mem, sum_add_distrib,
      sum_const, card_sdiff_of_subset m.lines.2, nsmul_eq_mul, Nat.cast_sub (card_le_card m.lines.2)]
    rw [m.card.2, Nat.succ.inj c, sum_comm]
    refine congrArg₂ _ (by simp) (sum_congr rfl fun e he => ?_)
    rw [PiLp.sub_apply, r_ap x, sum_ap, ← sum_erase_eq_sub (mem_univ e.2)]
    exact sum_subset (fun y hy => mem_erase.2 ⟨fun k => (mem_sdiff.1 hy).2 (k ▸ mem_image_of_mem _ he), mem_univ _⟩)
      fun y a b => by_contra fun k => b (mem_sdiff.2 ⟨(an_r o k).2.1, (an_r o k).2.2.resolve_left (mem_erase.1 a).1⟩)
  refine ⟨P, p, fun f o => ?_⟩
  have o' : On R Q (· = j) (P f) := on_iff.2 (i _ (fun v _ => pm.ap _) f (on_iff.1 o))
  have k := k f
  rw [ea, ea, pj_fix_iff.2 o, pj_fix_iff.2 o', sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at k
  refine ⟨o', fun x => by simpa [r_ap] using k.1 x (mem_univ x), fun n y => ?_, by simpa only [r_ap] using k.2⟩
  have := (i (OnS R Q (· = j) ⊓ ⨅ y, LinearMap.ker (∑ x, an (x, y))) (fun g hg => ⟨pm.ap _, ?_⟩) f ⟨on_iff.1 o, by simpa using n⟩).2
  · exact (by simpa using this : ∀ y, ∑ x, an (x, y) (P f) = 0) y
  have o := on_iff.2 hg.1
  have n : ∀ y, ∑ x, an (x, y) g = 0 := by simpa using hg.2
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Module.End.mul_apply, LinearMap.sum_apply, comp_apply,
    pj_fix_iff.2 o]
  intro y; ext C
  simp only [sum_ap, an_A]
  by_cases c : (Mt R Q C ∧ C.card + 1 = j) ∧ y ∈ Q ∧ y ∉ cols C
  swap; · exact sum_eq_zero fun x _ => if_neg fun k => c ⟨k.1, k.2.2⟩
  rw [sum_congr rfl (g := fun x => r x g C + ∑ e ∈ C, an (x, y) (r e.1 g) (C.erase e)) fun x _ => ite_eq_left_iff.2 fun k => by
    rw [show r x g C = 0 from by_contra fun z => k ⟨c.1, (r_supp o z).2.2, c.2⟩, zero_add]
    exact (sum_eq_zero fun e _ => by_contra fun z => k ⟨c.1, (an_r (C := C) (e := e) o z).1, c.2⟩).symm, sum_add_distrib, sum_comm]
  simp only [← sum_ap]
  rw [show ∑ x, r x g = 0 by simp only [r_ap]; rw [sum_comm]; simp [n], sum_eq_zero fun e _ => by
    rw [show ∑ x, an (x, y) (r e.1 g) = 0 by
      simp only [r_ap, map_sum, an_comm (_, y)]; rw [sum_comm]; simp only [← map_sum, n, map_zero, sum_const_zero]]; rfl]
  simp
/-- In rows and columns: small line sums put χ near a harmonic vector. -/
theorem near (e : R.card = Q.card) (l : (0 : ℝ) ≤ R.card - 2 * j + 2) (o : On R Q (· = j) χ) : ∃ v, On R Q (· = j) v ∧ Nul v ∧
    (R.card - 2 * j + 2) * ‖χ - v‖ ^ 2 ≤ ∑ x, ‖∑ y, an (x, y) χ‖ ^ 2 + ∑ y, ‖∑ x, an (x, y) χ‖ ^ 2 := by
  obtain ⟨P, p, a⟩ := near_row R Q j
  obtain ⟨P', -, b⟩ := near_row Q R j
  obtain ⟨b1, b2, -, b4⟩ := b _ o.tr
  obtain ⟨c1, c2, c3, -⟩ := a _ b1.tr
  refine ⟨_, c1, ⟨c2, c3 fun y => by simp only [an_tr, ← map_sum, b2, map_zero]⟩, ?_⟩
  have a4 := (a _ o).2.2.2
  simp only [an_tr, ← map_sum, tr_norm] at b4
  rw [← tr_norm, map_sub, tr_tr] at b4
  have k := mul_le_mul_of_nonneg_left (p.le (χ - tr (P' (tr χ)))) l
  rw [← p.pyth, map_sub, p.ap, ← map_sub, show (1 - P) (χ - P (tr (P' (tr χ)))) = χ - P χ by simp [p.ap]]
  rw [← e] at a4; linarith

end QueryEngine.IdealPermModel
