import QuantumEngine.EngineModelCover
/-! The entry lemma of the engine: messages pinched at entry. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
section pinch
variable {B ι S D : Type} [Fintype B]
theorem pinch_congr {α β : Type} [Fintype α] [Fintype β] (T : Reg B ℂ →ₗ[ℂ] Reg B ℂ) (f : B → α) (g : B → β)
    (h : ∀ b b', f b = f b' ↔ g b = g b') (x : Reg B ℂ) :
    ∑ a, ev T (pj (fun b => f b = a) x) = ∑ c, ev T (pj (fun b => g b = c) x) := by
  have e : ∀ {γ : Type} (f : B → γ) (a : γ), pj (fun b => f b = a) x
      = ∑ ω ∈ univ.filter fun ω => f ω = a, pj (fun b => b = ω) x := fun f a => by
    rw [← LinearMap.sum_apply, pj_sum _ (p := fun ω b => b = ω) fun _ _ _ _ _ h k => h.symm.trans k]
    congr 1; exact pj_congr fun b => by simp
  simp only [e f, e g]
  exact part_sum (T := ev T) (ev_zero' T) _ f g h
variable [Fintype ι] [Fintype S] {c : ℝ} {p : ι → B → Prop} {dig : ι → D} {v : ι → S → B → Prop}
  {T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ}
theorem diagG_diff (hc : 0 < c) (x : Reg B ℂ) : c * (diagG c p dig v T).diff x
    = ∑ i, ev (T i) (pj (p i) x) - ∑ i, ∑ m, ev (T i) (pj (v i m) (pj (p i) x)) := by
  simp only [diagG, pick, Game.diff, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply,
    LinearMap.smul_apply, map_smul, ev_vsmul, inv_sqrt_sq' hc.le, ← Finset.mul_sum, ← mul_sub, Finset.sum_sub_distrib]
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
end pinch

namespace Data
variable (M : Data σ)
/-- The predicate of Π_u M_Z, and that of Π_β M_Z for a site of round i. -/
def occ (u : M.U) (b : σ.Bs) : Prop := M.has u b ∧ M.lab u.1 b = u.2.2
def at' (i : ℕ) (z : σ.Pt) (Z : M.Lab) (b : σ.Bs) : Prop := M.lvl z = i ∧ M.site z Z b ∧ M.lab z b = Z
/-- The chain m_i, m_(i−1), … under the point z of round i, and its digests. -/
def dn (i : ℕ) (z : σ.Pt) (b : σ.Bs) (l : ℕ) : M.Msg := M.msg (M.fst z) b (i - l)
def dnDig (z : σ.Pt) : (j : ℕ) → (Fin j → M.Msg) → M.Dg
  | 0, _ => M.dig z
  | j + 1, w => M.up (w (Fin.last j))
end Data

namespace Ops
variable {M : Data σ} (P : Ops M) (cm : ℕ → ℝ) (n : ℕ)
/-- Entry game (i, j): pick one of n forms, measure its point of round i, the reading and j links;
the register holds the next link; the second stage runs Test with chance c_β/c_i. -/
def entry (i j : ℕ) : Game σ.Hs σ.Hs M.Msg M.Dg :=
  diagG (ι := σ.Pt × M.Lab × (Fin j → M.Msg)) n (fun x b => M.at' i x.1 x.2.1 b ∧ pf (M.dn i x.1) j b = x.2.2)
    (fun x => M.dnDig x.1 j x.2.2) (fun x m b => M.dn i x.1 b j = m)
    fun x => ((P.c x.2.1 i / cm i : ℝ) : ℂ) • P.FT x.1 x.2.1
/-- Γ. -/
def Gam (φ : σ.Hs) : ℝ := ∑ u, ev (P.Fs u) (pj (M.occ u) φ)
def aa (φ : σ.Hs) (i j : ℕ) : ℝ := ∑ z, ∑ Z, P.c Z i * ∑ w : Fin j → M.Msg,
  ev (P.FT z Z) (pj (fun b => pf (M.dn i z) j b = w) (pj (M.at' i z Z) φ))
variable {P cm n} (o : P.Ok cm) {r t lb : ℕ} (h : M.Hyp r n t lb)
include h in
theorem occ_count (b : σ.Bs) : ((univ.filter fun u => M.occ u b).card : ℝ) ≤ n := by
  refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn (fun u => u.1) (fun u hu => ?_) fun u hu u' hu' e => ?_)
    (h.count b))
  · have hu := (mem_filter.1 (mem_coe.1 hu)).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, hu.2 ▸ hu.1.1⟩)
  · have a := (mem_filter.1 (mem_coe.1 hu)).2
    have a' := (mem_filter.1 (mem_coe.1 hu')).2
    have e : u.1 = u'.1 := e
    exact Prod.ext e (Prod.ext (by rw [← a.1.2, ← a'.1.2, e]) (by rw [← a.2, ← a'.2, e]))
include o h
theorem Ok.entry_valid {i j : ℕ} (ji : j ≤ i) : (P.entry cm n i j).Valid (if j = 0 then M.hd else M.h) := by
  refine diagG_valid (Nat.cast_nonneg _) (fun b => ?_) (fun _ _ _ _ a a' => a.symm.trans a') (fun x b k => ⟨_, ?_, rfl⟩)
    (fun x => (o.pos _ _).smul (div_nonneg (o.c0 _ _) (o.cm0 i).le)) fun x y => ?_
  · refine Nat.cast_le.2 (le_trans (Finset.card_le_card_of_injOn (fun x => M.fst x.1) (fun x hx => ?_)
      fun x hx x' hx' e => ?_) (h.count b))
    · have a : M.at' i x.1 x.2.1 b ∧ pf (M.dn i x.1) j b = x.2.2 := by simpa using hx
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [← h.lab_fst, a.1.2.2]; exact a.1.2.1.1⟩)
    · have a : M.at' i x.1 x.2.1 b ∧ pf (M.dn i x.1) j b = x.2.2 := by simpa using hx
      have a' : M.at' i x'.1 x'.2.1 b ∧ pf (M.dn i x'.1) j b = x'.2.2 := by simpa using hx'
      have e : M.fst x.1 = M.fst x'.1 := e
      have e1 : x.1 = x'.1 := by
        rw [← (h.only _ _ _ a.1.2.1.1 a.1.2.1.2).2, ← (h.only _ _ _ a'.1.2.1.1 a'.1.2.1.2).2, a.1.1, a'.1.1, e]
      exact Prod.ext e1 (Prod.ext (by rw [← a.1.2.2, ← a'.1.2.2, e1]) (by rw [← a.2, ← a'.2, e1]))
  · obtain ⟨⟨l, s, -⟩, w⟩ := k
    have q := h.only _ _ _ s.1 s.2
    rw [l] at q
    cases j with
    | zero => exact (h.dg _ _ _ s.1 i q.1).trans (congrArg M.dig q.2)
    | succ j =>
      have := h.chain _ _ _ s.1 (i - (j + 1)) (by omega)
      rw [show i - (j + 1) + 1 = i - j by omega] at this
      rw [← w]; exact this
  · rw [ev_smul]
    exact (mul_le_of_le_one_left ((o.pos _ _).nonneg y) ((div_le_one (o.cm0 i)).2 (o.cm _ _))).trans (o.le _ _ y)
omit h in
theorem Ok.entry_diff (n0 : 0 < n) (φ : σ.Hs) (i j : ℕ) :
    P.aa φ i j - P.aa φ i (j + 1) = n * (cm i * (P.entry cm n i j).diff φ) := by
  rw [mul_left_comm, entry, diagG_diff (by exact_mod_cast n0), mul_sub]
  have c : ∀ a b : ℝ, cm i * (a / cm i * b) = a * b := fun a b => by have := (o.cm0 i).ne'; field_simp
  simp only [Fintype.sum_prod_type, ev_smul, Finset.mul_sum, c, aa]
  congr 1
  · simp only [← Module.End.mul_apply, pj_mul, and_comm]
  · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun Z _ => ?_
    simp only [← Finset.mul_sum]
    rw [pinch_congr _ _ (fun b => (pf (M.dn i z) j b, M.dn i z b j)) fun b b' => by
      simp only [Prod.ext_iff, funext_iff, pf, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last],
      Fintype.sum_prod_type]
    simp only [← Module.End.mul_apply, pj_mul, Prod.ext_iff]
    congr 1
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun m _ => by
      congr 2; exact pj_congr fun b => by tauto
omit h in
theorem Ok.aa_zero (φ : σ.Hs) : ∑ i ∈ range r, P.aa φ i 0
    ≤ ∑ z, ∑ Z, P.c Z (M.lvl z) * ev (P.FT z Z) (pj (fun b => M.site z Z b ∧ M.lab z b = Z) φ) := by
  simp only [aa]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [Finset.sum_congr rfl (g := fun i => if M.lvl z = i then
    P.c Z (M.lvl z) * ev (P.FT z Z) (pj (fun b => M.site z Z b ∧ M.lab z b = Z) φ) else 0) fun i _ => ?_,
    Finset.sum_ite_eq]
  · split_ifs; exacts [le_rfl, mul_nonneg (o.c0 _ _) ((o.pos _ _).nonneg _)]
  · rw [Fintype.sum_unique, pj_true fun b => Subsingleton.elim _ _, Module.End.one_apply]
    split_ifs with c
    · rw [pj_congr (p := M.at' i z Z) fun b => and_iff_right c, c]
    · rw [pj_false (p := M.at' i z Z) fun b k => c k.1]; simp
theorem Ok.Gam_le (φ : σ.Hs) : P.Gam φ ≤ ∑ i ∈ range r, P.aa φ i (i + 1) := by
  have e : ∀ u : M.U, ev (P.Fs u) (pj (M.occ u) φ) = ∑ i ∈ range r, P.c u.2.2 i * ∑ x : σ.Pt × (Fin (i + 1) → M.Msg),
      ev (P.FT x.1 u.2.2) (pj (fun b => i < M.rd u.2.2 ∧ M.blk u i x b ∧ M.occ u b) φ) := fun u => by
    rw [Fs, ev_sum, ← Finset.sum_subset (range_subset_range.2 (h.rd_le u.2.2)) fun i _ hi => by
      simp [mt mem_range.2 hi, pj_false]]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [ev_smul, ev_F, ← Module.End.mul_apply, pj_mul, mem_range.1 hi, true_and]
  simp only [Gam, e]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  rw [aa, Finset.sum_comm, ← (Equiv.prodAssoc σ.Pt M.Msg M.Lab).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [Equiv.prodAssoc_apply, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pinch_congr _ _ (pf (M.msg (M.fst z)) (i + 1)) fun b b' => ?_]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (M.fst z, w 0) (fun y _ ne => by
      rw [pj_false fun b k => ne (Prod.ext ((h.shown _ _ _ k.2.1.1.1 i k.1).2.1.symm.trans (congrArg M.fst k.2.1.2.1))
        (k.2.1.1.2.symm.trans (congrFun k.2.1.2.2 0)))]; simp) (by simp), ← Module.End.mul_apply, pj_mul]
    congr 2
    refine pj_congr fun b => ⟨fun k => ⟨k.2.1.2.2, ?_⟩, fun ⟨w', l, s, Z'⟩ => ?_⟩
    · have s := h.shown _ _ _ k.2.1.1.1 i k.1
      rw [show M.pt (M.fst z) i b.1 = z from k.2.1.2.1] at s
      exact ⟨s.2.2, ⟨k.2.1.1.1, s.1⟩, (h.lab_fst z b).trans k.2.2.2⟩
    · have q := h.only _ _ _ s.1 s.2
      rw [l] at q
      have hs : M.has (M.fst z, w 0, Z) b := ⟨s.1, congrFun w' 0⟩
      exact ⟨q.1, ⟨hs, q.2, w'⟩, hs, (h.lab_fst z b).symm.trans Z'⟩
  · simp only [funext_iff, pf, Data.dn]
    refine ⟨fun k l => ?_, fun k l => k ⟨i - l, by omega⟩⟩
    have := k ⟨i - l, by omega⟩
    rwa [show i - (i - l.1) = l by omega] at this
/-- The entry lemma, with signed advantages. -/
theorem Ok.entry_le (n0 : 0 < n) (φ : σ.Hs) : P.Gam φ
    ≤ ∑ z, ∑ Z, P.c Z (M.lvl z) * ev (P.FT z Z) (pj (fun b => M.site z Z b ∧ M.lab z b = Z) φ)
      - n * ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), (P.entry cm n i j).diff φ := by
  have a := o.Gam_le h φ
  have b := o.aa_zero (r := r) φ
  have c : ∑ i ∈ range r, P.aa φ i 0 - ∑ i ∈ range r, P.aa φ i (i + 1)
      = n * ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), (P.entry cm n i j).diff φ := by
    simp only [Finset.mul_sum, ← o.entry_diff n0, Finset.sum_range_sub', Finset.sum_sub_distrib (s := range r)]
  linarith
end Ops

end QueryEngine
