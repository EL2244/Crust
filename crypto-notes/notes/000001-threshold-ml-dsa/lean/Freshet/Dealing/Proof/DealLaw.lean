import Freshet.Dealing.Statement.Lazy
import Freshet.Dealing.Proof.Packed
import Freshet.Dealing.Proof.Tests
import RangeKeys.Proof.Through
/-! # The law of one honest deal

The lazy game draws what an honest dealer sends with no reference to its secrets. These are the facts that make each of
its draws the image of the real dealer's coins under a bijection: a polynomial of degree `f` is fixed by its value at 0
and its values at the `f` corrupt parties (`poly_throughC`), and so is a row (`rowThrough_eval`); a packed polynomial is
fixed by its slots and its values at the corrupt parties (`packedAt_through`). -/
open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace Freshet.Dealing
open Common Classical

variable {G : Setting}

/-- The points of `throughC`: 0 and the corrupt parties' points. -/
def ptsC (G : Setting) : Finset Fq := insert 0 (G.C.image fun c => (((c : ℕ) + 1 : ℕ) : Fq))

theorem pt_ne_zero (hG : G.Valid) (c : Party G) : (((c : ℕ) + 1 : ℕ) : Fq) ≠ 0 := by
  intro h
  obtain ⟨_, hN, _⟩ := hG
  have hq := q_gt
  have hc := c.isLt
  have := natCast_inj_of_lt (a := (c : ℕ) + 1) (b := 0) (by omega) (by omega) (by simpa using h)
  omega

theorem pt_inj (hG : G.Valid) : Function.Injective fun c : Party G => (((c : ℕ) + 1 : ℕ) : Fq) := by
  intro a b e
  obtain ⟨_, hN, _⟩ := hG
  have hq := q_gt
  have ha := a.isLt; have hb := b.isLt
  have := natCast_inj_of_lt (by omega) (by omega) e
  exact Fin.ext (by simpa using this)

theorem ptsC_eq : ptsC G = insert 0 (G.C.image fun c : Party G => (((c : ℕ) + 1 : ℕ) : Fq)) := by
  unfold ptsC; congr 1; ext x; simp

theorem zero_notMem (hG : G.Valid) : (0 : Fq) ∉ G.C.image fun c : Party G => (((c : ℕ) + 1 : ℕ) : Fq) := by
  simp only [mem_image, not_exists, not_and]
  exact fun c _ h => pt_ne_zero hG c h

theorem ptsC_card (hG : G.Valid) : (ptsC G).card = G.f + 1 := by
  rw [ptsC_eq, card_insert_of_notMem (zero_notMem hG), card_image_of_injective _ (pt_inj hG), hG.2.2.1]

/-- The Lagrange weight of a point of `ptsC` at `z`. -/
def lagC (G : Setting) (p z : Fq) : Fq := ∏ p' ∈ (ptsC G).erase p, (z - p') / (p - p')

/-- **Lagrange's identity on `ptsC`**, for the monomials of degree at most `f`. -/
theorem lagC_pow (hG : G.Valid) (j : ℕ) (hj : j ≤ G.f) (z : Fq) :
    lagC G 0 z * 0 ^ j + ∑ c : G.C, lagC G (((c.1 : ℕ) + 1 : ℕ) : Fq) z * (((c.1 : ℕ) + 1 : ℕ) : Fq) ^ j = z ^ j := by
  have h := sum_lag_of_degree (ptsC G) (X ^ j) (by
    rw [degree_X_pow, ptsC_card hG]; exact_mod_cast Nat.lt_succ_of_le hj) z
  simp only [eval_pow, eval_X] at h
  change ∑ p ∈ ptsC G, lagC G p z * p ^ j = z ^ j at h
  rw [← h, ptsC_eq, sum_insert (zero_notMem hG), sum_image (fun a _ b _ e => pt_inj hG e)]
  congr 1
  exact (sum_coe_sort G.C (fun c : Party G => lagC G (((c : ℕ) + 1 : ℕ) : Fq) z * (((c : ℕ) + 1 : ℕ) : Fq) ^ j))

theorem throughC_eq {M} (v : M) (u : G.C → M) (l : Party G) [AddCommGroup M] [Module Fq M] :
    throughC (G := G) v u l = lagC G 0 (((l : ℕ) + 1 : ℕ) : Fq) • v +
      ∑ c : G.C, lagC G (((c.1 : ℕ) + 1 : ℕ) : Fq) (((l : ℕ) + 1 : ℕ) : Fq) • u c := rfl

/-- **A polynomial of degree `f` goes through its value at 0 and its values at the corrupt parties.** -/
theorem poly_throughC (hG : G.Valid) {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (coef : Fin G.f → M)
    (l : Party G) : throughC v (fun c : G.C => poly v coef c.1) l = poly v coef l := by
  rw [throughC_eq]
  set z : Fq := (((l : ℕ) + 1 : ℕ) : Fq)
  unfold poly
  simp only [smul_add, sum_add_distrib, Finset.smul_sum, smul_smul]
  have h0 := lagC_pow hG 0 (Nat.zero_le _) z
  simp only [pow_zero, mul_one] at h0
  have hk : ∀ k : Fin G.f, ∑ c : G.C, lagC G (((c.1 : ℕ) + 1 : ℕ) : Fq) z * (((c.1 : ℕ) + 1 : ℕ) : Fq) ^ ((k : ℕ) + 1) =
      z ^ ((k : ℕ) + 1) := fun k => by
    have := lagC_pow hG ((k : ℕ) + 1) (by omega) z
    simpa [zero_pow (Nat.succ_ne_zero _)] using this
  rw [← add_assoc, ← Finset.sum_smul, ← add_smul, h0, one_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, hk k]
/-! ## Coefficients and corrupt points -/
/-- An enumeration of the corrupt parties, from `Setting.Valid`'s `#C = f`. -/
def corruptE (hG : G.Valid) : Fin G.f ↪ Party G :=
  ⟨fun k => ((G.C.equivFin.symm (Fin.cast hG.2.2.1.symm k)) : Party G), fun a b e => by
    have := Subtype.ext e
    simpa using this⟩
theorem corruptE_mem (hG : G.Valid) (k : Fin G.f) : corruptE hG k ∈ G.C := (G.C.equivFin.symm _).2
theorem corruptE_onto (hG : G.Valid) (c : G.C) : ∃ k, corruptE hG k = c.1 :=
  ⟨Fin.cast hG.2.2.1 (G.C.equivFin c), by
    show ((G.C.equivFin.symm (Fin.cast hG.2.2.1.symm (Fin.cast hG.2.2.1 (G.C.equivFin c)))) : Party G) = c
    simp⟩

/-- The polynomial with the coefficients of `RangeKeys.coefOf` takes the given values at the enumerated corrupt parties. -/
theorem poly_coefOf_at (hG : G.Valid) {M : Type} [AddCommGroup M] [Module Fq M] (v : M) (u : Fin G.f → M) (k : Fin G.f) :
    poly v (RangeKeys.coefOf (G := G.toSetting) (corruptE hG) v u) (corruptE hG k) = u k := by
  have h := RangeKeys.through_coef (G := G.toSetting) (E := corruptE hG) hG.2.1 v u (corruptE hG k)
  rw [RangeKeys.through_at (G := G.toSetting) (E := corruptE hG) hG.2.1] at h
  exact h

/-- **The coefficients of a polynomial of degree `f` with a given value at 0 are in one-to-one correspondence with its
values at the corrupt parties.** -/
theorem poly_corrupt_bijective (hG : G.Valid) {M : Type} [AddCommGroup M] [Module Fq M] [Finite M] (v : M) :
    Function.Bijective fun coef : Fin G.f → M => fun c : G.C => poly v coef c.1 := by
  set E := corruptE hG
  have hb := RangeKeys.coefOf_bijective (G := G.toSetting) (E := E) hG.2.1 v (M := M)
  -- the map to the values at the enumeration is the inverse of `coefOf`
  have left : ∀ u, (fun k => poly v (RangeKeys.coefOf (G := G.toSetting) E v u) (E k)) = u :=
    fun u => funext fun k => poly_coefOf_at hG v u k
  have inj : Function.Injective fun coef : Fin G.f → M => fun k => poly v coef (E k) := by
    intro a b e
    obtain ⟨u, rfl⟩ := hb.2 a
    obtain ⟨u', rfl⟩ := hb.2 b
    simp only [left] at e
    rw [e]
  have injC : Function.Injective fun coef : Fin G.f → M => fun c : G.C => poly v coef c.1 := by
    intro a b e
    exact inj (funext fun k => congrFun e ⟨E k, corruptE_mem hG k⟩)
  refine ⟨injC, fun w => ?_⟩
  obtain ⟨coef, hc⟩ := hb.2 (fun k => w ⟨E k, corruptE_mem hG k⟩) |>.imp fun coef h => h
  refine ⟨RangeKeys.coefOf (G := G.toSetting) E v (fun k => w ⟨E k, corruptE_mem hG k⟩), funext fun c => ?_⟩
  obtain ⟨k, hk⟩ := corruptE_onto hG c
  have : c = ⟨E k, corruptE_mem hG k⟩ := Subtype.ext hk.symm
  subst this
  exact poly_coefOf_at hG v _ k
/-! ## Rows -/
theorem rowPoly_coeff (r : Row G) (τ : Fin (G.f + 1)) : (rowPoly r).coeff τ = r τ := by
  unfold rowPoly
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single τ]
  · simp
  · intro σ _ hσ
    rw [if_neg (fun e => hσ (Fin.ext e.symm))]
  · simp

theorem x_ne_zero (hG : G.Valid) (c : Party G) : G.x c ≠ 0 := by
  unfold Setting.x
  intro h
  exact pt_ne_zero hG c ((algebraMap Fq G.F).injective (h.trans (map_zero _).symm))

/-- The nodes of `rowThrough`: 0 and the corrupt parties' points in the lock's field. -/
def rowNodes (G : Setting) : Finset (Option G.C) := insert none (univ.image some)
def rowNode (o : Option G.C) : G.F := o.elim 0 fun c => G.x c.1

theorem rowNodes_card (hG : G.Valid) : (rowNodes G).card = G.f + 1 := by
  unfold rowNodes
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _), card_univ,
    Fintype.card_coe, hG.2.2.1]

theorem rowNode_injOn (hG : G.Valid) : Set.InjOn (rowNode (G := G)) (rowNodes G) := by
  rintro (_ | a) _ (_ | b) _ e
  · rfl
  · exact absurd e.symm (x_ne_zero hG b.1)
  · exact absurd e (x_ne_zero hG a.1)
  · simp only [rowNode, Option.elim] at e
    exact congrArg some (Subtype.ext (x_inj hG e))

/-- **A row is the row through its value at 0 and its values at the corrupt parties.** -/
theorem rowThrough_eval (hG : G.Valid) (r : Row G) :
    rowThrough (G := G) (Locks.evalRow r 0) (fun c => Locks.evalRow r (G.x c.1)) = r := by
  funext τ
  have e := Lagrange.eq_interpolate (s := rowNodes G) (v := rowNode (G := G)) (f := rowPoly r) (rowNode_injOn hG)
    (by rw [rowNodes_card hG]; exact rowPoly_degree r)
  have hv : (fun o : Option G.C => (rowPoly r).eval (rowNode o)) =
      fun o => o.elim (Locks.evalRow r 0) fun c => Locks.evalRow r (G.x c.1) := by
    funext o; cases o <;> simp [rowNode, eval_rowPoly]
  rw [hv] at e
  unfold rowThrough
  change (Lagrange.interpolate (rowNodes G) rowNode _).coeff τ = r τ
  rw [← e, rowPoly_coeff]
/-- The row through a value at 0 and values at the corrupt parties takes these values. -/
theorem evalRow_rowThrough (hG : G.Valid) (r0 : G.F) (u : G.C → G.F) :
    Locks.evalRow (rowThrough (G := G) r0 u) 0 = r0 ∧ ∀ c : G.C, Locks.evalRow (rowThrough (G := G) r0 u) (G.x c.1) = u c := by
  set P := Lagrange.interpolate (rowNodes G) (rowNode (G := G)) fun o => o.elim r0 u
  have hdeg : P.degree < (G.f + 1 : ℕ) := by
    rw [← rowNodes_card hG]; exact Lagrange.degree_interpolate_lt _ (rowNode_injOn hG)
  have hrow : rowThrough (G := G) r0 u = ofPoly P := rfl
  have at_node : ∀ o ∈ rowNodes G, P.eval (rowNode o) = o.elim r0 u := fun o ho =>
    Lagrange.eval_interpolate_at_node _ (rowNode_injOn hG) ho
  rw [hrow]
  refine ⟨?_, fun c => ?_⟩
  · rw [evalRow_ofPoly P hdeg]; exact at_node none (by simp [rowNodes])
  · rw [evalRow_ofPoly P hdeg]; exact at_node (some c) (by simp [rowNodes])

/-- **Rows correspond one to one to their value at 0 with their values at the corrupt parties.** -/
theorem row_bijective (hG : G.Valid) :
    Function.Bijective fun r : Row G => (Locks.evalRow r 0, fun c : G.C => Locks.evalRow r (G.x c.1)) := by
  refine ⟨fun r r' e => ?_, fun w => ⟨rowThrough w.1 w.2, ?_⟩⟩
  · have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [← rowThrough_eval hG r, ← rowThrough_eval hG r', e1, e2]
  · obtain ⟨h0, hc⟩ := evalRow_rowThrough hG w.1 w.2
    exact Prod.ext h0 (funext hc)
/-! ## Packed masks -/
/-- The polynomial of a packed mask. -/
def Pm (G : Setting) (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) : Fq[X] :=
  ∑ u : Fin G.ν, C (m.1 u) * Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u) +
    ∑ k : Fin G.f, C (m.2 k) * Lagrange.basis (givenPts G) id (extraq k)

theorem packedAt_eq_eval (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) (l : Party G) :
    packedAt m l = (Pm G m).eval (Views.ptq (St := G.views) l) := by
  unfold packedAt Pm lagGiven
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [eval_mul, eval_C, eval_basis_id, mul_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_basis_id, mul_comm]

theorem Pm_degree (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) : (Pm G m).degree < (givenPts G).card := by
  rw [← mem_degreeLT]
  unfold Pm
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun u _ => ?_) (Submodule.sum_mem _ fun k _ => ?_)
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (basis_mem_degreeLT _ (slotq_mem u))
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (basis_mem_degreeLT _ (extraq_mem k))

theorem Pm_at_slot (hG : G.Valid) (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) (u0 : Fin G.ν) :
    (Pm G m).eval (Views.slotq (St := G.views) u0) = m.1 u0 := by
  unfold Pm
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  have hinj : Set.InjOn id (givenPts G : Set Fq) := Set.injOn_id _
  have h1 : ∀ u : Fin G.ν, (C (m.1 u) * Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u)).eval
      (Views.slotq (St := G.views) u0) = if u = u0 then m.1 u else 0 := by
    intro u
    rw [eval_mul, eval_C]
    by_cases h : u = u0
    · subst h; rw [if_pos rfl]
      have := Lagrange.eval_basis_self (v := id) hinj (slotq_mem u)
      simp only [id] at this; rw [this, mul_one]
    · rw [if_neg h]
      have hne : Views.slotq (St := G.views) u ≠ Views.slotq (St := G.views) u0 := fun e => h (slotq_inj hG e)
      have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) hne (slotq_mem u0)
      simp only [id] at this; rw [this, mul_zero]
  have h2 : ∀ k : Fin G.f, (C (m.2 k) * Lagrange.basis (givenPts G) id (extraq k)).eval (Views.slotq (St := G.views) u0) = 0 := by
    intro k
    rw [eval_mul, eval_C]
    have hne : extraq k ≠ Views.slotq (St := G.views) u0 := fun e => slotq_ne_extraq hG u0 k e.symm
    have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) hne (slotq_mem u0)
    simp only [id] at this; rw [this, mul_zero]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]

theorem Pm_at_extra (hG : G.Valid) (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) (k0 : Fin G.f) :
    (Pm G m).eval (extraq k0) = m.2 k0 := by
  unfold Pm
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  have hinj : Set.InjOn id (givenPts G : Set Fq) := Set.injOn_id _
  have h1 : ∀ u : Fin G.ν, (C (m.1 u) * Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u)).eval
      (extraq k0) = 0 := by
    intro u
    rw [eval_mul, eval_C]
    have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) (slotq_ne_extraq hG u k0) (extraq_mem k0)
    simp only [id] at this; rw [this, mul_zero]
  have h2 : ∀ k : Fin G.f, (C (m.2 k) * Lagrange.basis (givenPts G) id (extraq k)).eval (extraq k0) =
      if k = k0 then m.2 k else 0 := by
    intro k
    rw [eval_mul, eval_C]
    by_cases h : k = k0
    · subst h; rw [if_pos rfl]
      have := Lagrange.eval_basis_self (v := id) hinj (extraq_mem k)
      simp only [id] at this; rw [this, mul_one]
    · rw [if_neg h]
      have hne : extraq k ≠ extraq k0 := fun e => h (extraq_inj hG e)
      have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) hne (extraq_mem k0)
      simp only [id] at this; rw [this, mul_zero]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, zero_add]

/-- **A packed mask goes through its slots and its values at the corrupt parties.** -/
theorem packedAt_through (hG : G.Valid) (m : (Fin G.ν → Fq) × (Fin G.f → Fq)) (l : Party G) :
    packedThroughC (G := G) m.1 (fun c => packedAt m c.1) l = packedAt m l := by
  have hdeg : (Pm G m).degree < (Views.basePts G.views).card := by
    rw [basePts_card hG, ← givenPts_card hG]; exact Pm_degree m
  have hslot_inj : ∀ x ∈ (univ : Finset (Fin G.views.ν)), ∀ y ∈ (univ : Finset (Fin G.views.ν)),
      Views.slotq (St := G.views) x = Views.slotq (St := G.views) y → x = y := fun x _ y _ h => slotq_inj hG h
  have hpt_inj : ∀ x ∈ G.views.C, ∀ y ∈ G.views.C, Views.ptq (St := G.views) x = Views.ptq (St := G.views) y → x = y :=
    fun x _ y _ h => ptq_inj hG h
  have hdisj : Disjoint ((univ : Finset (Fin G.views.ν)).image (Views.slotq (St := G.views)))
      (G.views.C.image (Views.ptq (St := G.views))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hp'
    exact ptq_ne_slotq hG c u hc
  rw [packedAt_eq_eval m l, ← sum_lag_of_degree _ _ hdeg]
  unfold packedThroughC Views.basePts
  rw [Finset.sum_union hdisj, Finset.sum_image hslot_inj, Finset.sum_image hpt_inj, ← Finset.sum_coe_sort G.views.C]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    unfold Views.lagq Views.basePts
    congr 1
    exact (Pm_at_slot hG m u).symm
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold Views.lagq Views.basePts
    congr 1
    exact packedAt_eq_eval m c.1

/-- **For fixed slots, the extra values of a packed mask correspond one to one to its values at the corrupt parties.** -/
theorem packedMask_bijective (hG : G.Valid) (sl : Fin G.ν → Fq) :
    Function.Bijective fun ex : Fin G.f → Fq => fun c : G.C => packedAt (sl, ex) c.1 := by
  have inj : Function.Injective fun ex : Fin G.f → Fq => fun c : G.C => packedAt (sl, ex) c.1 := by
    intro ex ex' h
    funext k
    have hD : Pm G (sl, ex) - Pm G (sl, ex') = 0 := by
      apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (s := Views.basePts G.views)
      · rw [basePts_card hG, ← givenPts_card hG]
        exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (Pm_degree _) (Pm_degree _))
      · intro x hx
        unfold Views.basePts at hx
        rcases Finset.mem_union.1 hx with h1 | h2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
          have e1 := Pm_at_slot hG (sl, ex) u
          have e2 := Pm_at_slot hG (sl, ex') u
          rw [eval_sub]
          exact sub_eq_zero.2 (e1.trans e2.symm)
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h2
          have := congrFun h ⟨c, hc⟩
          simp only at this
          have e1 := packedAt_eq_eval (sl, ex) c
          have e2 := packedAt_eq_eval (sl, ex') c
          rw [eval_sub]
          exact sub_eq_zero.2 (e1.symm.trans (this.trans e2))
    have := congrArg (fun P => P.eval (extraq k)) hD
    simp only [eval_sub, eval_zero, Pm_at_extra hG] at this
    exact sub_eq_zero.1 this
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  simp [Fintype.card_fun, hG.2.2.1]
end Freshet.Dealing
