import Freshet.Dealing.Statement.Claims
/-! # Packed shares have the distribution of the views game (`PackedFits`)

A packed sharing of degree `e = f + ν - 1` is given by its values at the `ν` slots and at `f` extra points. With `f`
corrupt parties, the slots and the corrupt points are again `e + 1` distinct points, so interpolation through them gives
back the same polynomial (`Views.shareOf`), and the corrupt parties' shares determine the extra values: the map from the
extra values to the corrupt shares is a bijection, which takes the uniform distribution to the uniform
distribution. -/
open Finset Polynomial
open scoped BigOperators
namespace Freshet.Dealing
open Common Classical

/-! ## Lagrange's basis in the form of the statements -/
theorem eval_basis_id (S : Finset Fq) (p z : Fq) :
    (Lagrange.basis S id p).eval z = ∏ p' ∈ S.erase p, (z - p') / (p - p') := by
  unfold Lagrange.basis
  rw [eval_prod]
  refine Finset.prod_congr rfl fun p' _ => ?_
  simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

/-- A polynomial of degree below `#S` is the sum over `S` of its values times Lagrange's basis. -/
theorem sum_lag_of_degree (S : Finset Fq) (P : Fq[X]) (hP : P.degree < S.card) (z : Fq) :
    ∑ p ∈ S, (∏ p' ∈ S.erase p, (z - p') / (p - p')) * P.eval p = P.eval z := by
  have h := Lagrange.eq_interpolate (s := S) (v := id) (f := P) (Set.injOn_id _) hP
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finset_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [eval_mul, eval_C, eval_basis_id]
  simp [mul_comm]

theorem basis_mem_degreeLT (S : Finset Fq) {p : Fq} (hp : p ∈ S) :
    Lagrange.basis S id p ∈ degreeLT Fq S.card := by
  rw [mem_degreeLT, Lagrange.degree_basis (Set.injOn_id _) hp]
  have : 0 < S.card := Finset.card_pos.2 ⟨p, hp⟩
  exact_mod_cast Nat.sub_lt this Nat.one_pos

/-! ## The points are apart -/
theorem q_gt : (128 : ℕ) < Common.q := by decide

theorem natCast_inj_of_lt {a b : ℕ} (ha : a < Common.q) (hb : b < Common.q) (h : (a : Fq) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem neg_natCast_ne {a b : ℕ} (h0 : 0 < a + b) (hq : a + b < Common.q) : -((a : ℕ) : Fq) ≠ ((b : ℕ) : Fq) := by
  intro h
  have h' : ((a + b : ℕ) : Fq) = 0 := by push_cast; rw [← h]; ring
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact absurd (Nat.le_of_dvd h0 h') (not_le.2 hq)

variable {G : Setting}

theorem slotq_inj (hG : G.Valid) : Function.Injective (Views.slotq (St := G.views)) := by
  intro u u' h
  unfold Views.slotq at h
  have h2 : (((u : ℕ) + 1 : ℕ) : Fq) = (((u' : ℕ) + 1 : ℕ) : Fq) := neg_injective h
  have hq := q_gt
  have hu := u.isLt; have hu' := u'.isLt
  have hν : G.views.ν ≤ 5 := hG.2.2.2.2.2.1
  have := natCast_inj_of_lt (by omega) (by omega) h2
  exact Fin.ext (by omega)

theorem extraq_inj (hG : G.Valid) : Function.Injective (extraq (G := G)) := by
  intro k k' h
  unfold extraq at h
  have h2 := neg_injective h
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := hG
  have hk := k.isLt; have hk' := k'.isLt
  have := natCast_inj_of_lt (by omega) (by omega) h2
  exact Fin.ext (by omega)

theorem slotq_ne_extraq (hG : G.Valid) (u : Fin G.ν) (k : Fin G.f) :
    Views.slotq (St := G.views) u ≠ extraq k := by
  intro h
  unfold Views.slotq extraq at h
  have h2 := neg_injective h
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := hG
  have hu := u.isLt; have hk := k.isLt
  have := natCast_inj_of_lt (by change _ < Common.q; omega) (by omega) h2
  change (u : ℕ) + 1 = G.ν + 1 + k at this
  omega

theorem ptq_ne_slotq (hG : G.Valid) (l : Party G) (u : Fin G.ν) :
    Views.ptq (St := G.views) l ≠ Views.slotq (St := G.views) u := by
  intro h
  unfold Views.ptq Views.slotq at h
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := hG
  have hu := u.isLt; have hl := l.isLt
  exact neg_natCast_ne (a := (u : ℕ) + 1) (b := (l : ℕ) + 1) (by omega)
    (by change _ < Common.q; change (u : ℕ) < G.ν at hu; change (l : ℕ) < G.N at hl; omega) h.symm

theorem ptq_inj (hG : G.Valid) : Function.Injective (Views.ptq (St := G.views)) := by
  intro l l' h
  unfold Views.ptq at h
  obtain ⟨_, hN, _⟩ := hG
  have hq := q_gt
  have hl := l.isLt; have hl' := l'.isLt
  have := natCast_inj_of_lt (by change _ < Common.q; change (l : ℕ) < G.N at hl; omega)
    (by change _ < Common.q; change (l' : ℕ) < G.N at hl'; omega) h
  exact Fin.ext (by omega)

theorem givenPts_card (hG : G.Valid) : (givenPts G).card = G.ν + G.f := by
  unfold givenPts
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (slotq_inj hG),
    Finset.card_image_of_injective _ (extraq_inj hG), Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin]
  · rfl
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨u, rfl⟩ := hp; obtain ⟨k, hk⟩ := hp'
    exact slotq_ne_extraq hG u k hk.symm

theorem basePts_card (hG : G.Valid) : (Views.basePts G.views).card = G.ν + G.f := by
  unfold Views.basePts
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (slotq_inj hG),
    Finset.card_image_of_injective _ (ptq_inj hG), Finset.card_univ, Fintype.card_fin]
  · change G.ν + G.C.card = _; rw [hG.2.2.1]
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hp'
    obtain ⟨u, rfl⟩ := hp; obtain ⟨c, _, hc⟩ := hp'
    exact ptq_ne_slotq hG c u hc

/-! ## The polynomial of one coordinate -/
/-- The polynomial of coordinate `idx` of a packed sharing. -/
noncomputable def Pg (G : Setting) (v : Vec 5 Fq) (ex : Fin G.f → Share G) (idx : Fin (G.views.Gp * 256)) : Fq[X] :=
  ∑ u : Fin G.ν, C (Views.slotVal (St := G.views) v idx.divNat u idx.modNat) *
      Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u) +
    ∑ k : Fin G.f, C (ex k idx) * Lagrange.basis (givenPts G) id (extraq k)

theorem slotq_mem (u : Fin G.ν) : Views.slotq (St := G.views) u ∈ givenPts G := by
  unfold givenPts; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
theorem extraq_mem (k : Fin G.f) : extraq k ∈ givenPts G := by
  unfold givenPts; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem share_eq_eval (v : Vec 5 Fq) (ex : Fin G.f → Share G) (l : Party G) (idx : Fin (G.views.Gp * 256)) :
    Packed.share v ex l idx = (Pg G v ex idx).eval (Views.ptq (St := G.views) l) := by
  unfold Packed.share Pg lagGiven
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [eval_mul, eval_C, eval_basis_id, mul_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, eval_basis_id, mul_comm]

theorem Pg_degree (hG : G.Valid) (v : Vec 5 Fq) (ex : Fin G.f → Share G) (idx : Fin (G.views.Gp * 256)) :
    (Pg G v ex idx).degree < (givenPts G).card := by
  rw [← mem_degreeLT]
  unfold Pg
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun u _ => ?_) (Submodule.sum_mem _ fun k _ => ?_)
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (basis_mem_degreeLT _ (slotq_mem u))
  · rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (basis_mem_degreeLT _ (extraq_mem k))

theorem Pg_at_slot (hG : G.Valid) (v : Vec 5 Fq) (ex : Fin G.f → Share G) (idx : Fin (G.views.Gp * 256))
    (u0 : Fin G.ν) :
    (Pg G v ex idx).eval (Views.slotq (St := G.views) u0) = Views.slotVal (St := G.views) v idx.divNat u0 idx.modNat := by
  unfold Pg
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  have hinj : Set.InjOn id (givenPts G : Set Fq) := Set.injOn_id _
  have h1 : ∀ u : Fin G.ν, (C (Views.slotVal (St := G.views) v idx.divNat u idx.modNat) *
      Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u)).eval (Views.slotq (St := G.views) u0) =
      if u = u0 then Views.slotVal (St := G.views) v idx.divNat u idx.modNat else 0 := by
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
  have h2 : ∀ k : Fin G.f, (C (ex k idx) * Lagrange.basis (givenPts G) id (extraq k)).eval (Views.slotq (St := G.views) u0) = 0 := by
    intro k
    rw [eval_mul, eval_C]
    have hne : extraq k ≠ Views.slotq (St := G.views) u0 := fun e => slotq_ne_extraq hG u0 k e.symm
    have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) hne (slotq_mem u0)
    simp only [id] at this; rw [this, mul_zero]
  simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, add_zero]

theorem Pg_at_extra (hG : G.Valid) (v : Vec 5 Fq) (ex : Fin G.f → Share G) (idx : Fin (G.views.Gp * 256))
    (k0 : Fin G.f) : (Pg G v ex idx).eval (extraq k0) = ex k0 idx := by
  unfold Pg
  rw [eval_add, eval_finset_sum, eval_finset_sum]
  have hinj : Set.InjOn id (givenPts G : Set Fq) := Set.injOn_id _
  have h1 : ∀ u : Fin G.ν, (C (Views.slotVal (St := G.views) v idx.divNat u idx.modNat) *
      Lagrange.basis (givenPts G) id (Views.slotq (St := G.views) u)).eval (extraq k0) = 0 := by
    intro u
    rw [eval_mul, eval_C]
    have := Lagrange.eval_basis_of_ne (v := id) (s := givenPts G) (slotq_ne_extraq hG u k0) (extraq_mem k0)
    simp only [id] at this; rw [this, mul_zero]
  have h2 : ∀ k : Fin G.f, (C (ex k idx) * Lagrange.basis (givenPts G) id (extraq k)).eval (extraq k0) =
      if k = k0 then ex k idx else 0 := by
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


/-! ## The claim -/
theorem packed_eq_shareOf (hG : G.Valid) (v : Vec 5 Fq) (ex : Fin G.f → Share G) (l : Party G) :
    Packed.share v ex l = Views.shareOf (St := G.views) v (fun c => Packed.share v ex c.1) l := by
  funext idx
  have hdeg : (Pg G v ex idx).degree < (Views.basePts G.views).card := by
    rw [basePts_card hG, ← givenPts_card hG]; exact Pg_degree hG v ex idx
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
  rw [share_eq_eval v ex l idx, ← sum_lag_of_degree _ _ hdeg]
  unfold Views.shareOf Views.basePts
  rw [Finset.sum_union hdisj, Finset.sum_image hslot_inj, Finset.sum_image hpt_inj, ← Finset.sum_coe_sort G.views.C]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    unfold Views.lagq Views.basePts
    congr 1
    exact Pg_at_slot hG v ex idx u
  · refine Finset.sum_congr rfl fun c _ => ?_
    unfold Views.lagq Views.basePts
    congr 1
    exact (share_eq_eval v ex c.1 idx).symm

theorem packed_injective (hG : G.Valid) (v : Vec 5 Fq) :
    Function.Injective (fun ex (c : G.C) => Packed.share v ex c.1) := by
  intro ex ex' h
  funext k idx
  have hD : Pg G v ex idx - Pg G v ex' idx = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (s := Views.basePts G.views)
    · rw [basePts_card hG, ← givenPts_card hG]
      exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (Pg_degree hG v ex idx) (Pg_degree hG v ex' idx))
    · intro x hx
      unfold Views.basePts at hx
      rcases Finset.mem_union.1 hx with h1 | h2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
        have e1 := Pg_at_slot hG v ex idx u
        have e2 := Pg_at_slot hG v ex' idx u
        rw [eval_sub]
        exact sub_eq_zero.2 (e1.trans e2.symm)
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h2
        have e1 := share_eq_eval v ex c idx
        have e2 := share_eq_eval v ex' c idx
        have := congrFun (congrFun h ⟨c, hc⟩) idx
        simp only at this
        rw [eval_sub]
        exact sub_eq_zero.2 (e1.symm.trans (this.trans e2))
  have := congrArg (fun P => P.eval (extraq k)) hD
  simp only [eval_sub, eval_zero, Pg_at_extra hG] at this
  exact sub_eq_zero.1 this

theorem map_uniform_of_bijective {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β) (hf : Function.Bijective f) : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [tsum_eq_single a]
  · simp [Fintype.card_of_bijective hf]
  · intro a' ha'
    rw [if_neg (fun e => ha' (hf.1 e.symm))]

theorem packedFits : PackedFits := by
  intro G hG v
  refine ⟨fun ex l => packed_eq_shareOf hG v ex l, map_uniform_of_bijective _ ?_⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨packed_injective hG v, ?_⟩
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hG.2.2.1]

end Freshet.Dealing
