import LowerBounds.Votes.Statement.Linear
/-! The entropy of a linear value is its rank, and `(n - T) V` vectors that the public data keeps independent. -/
noncomputable section
namespace LowerBounds.Votes.Linear
open Classical Finset LowerBounds.Entropy Module

theorem uniform_isProb (Ω : Type) [Fintype Ω] [Nonempty Ω] : IsProb (uniform Ω) :=
  ⟨fun _ => by unfold uniform; positivity, by simp [uniform]⟩

section Rank
variable {F U X : Type} [Field F] [Fintype F] [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup X] [Module F X]

theorem log_card_pos : 0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast Fintype.one_lt_card)

/-- The entropy of a linear image of a uniform vector is its rank times the logarithm of the size of the field. -/
theorem H_linear (A : U →ₗ[F] X) :
    H (uniform U) A = finrank F (LinearMap.range A) * Real.log (Fintype.card F) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have fib : ∀ u, pa (uniform U) A u = ((Fintype.card F : ℝ) ^ finrank F (LinearMap.range A))⁻¹ := fun u => by
    have h1 : #(univ.filter fun u' => A u' = A u) = Fintype.card (LinearMap.ker A) := by
      rw [Fintype.card_subtype]
      refine card_bij' (fun u' _ => u' - u) (fun k _ => k + u) (fun a ha => ?_) (fun a ha => ?_) (by simp) (by simp)
      · simp only [mem_filter, mem_univ, true_and] at ha ⊢
        simp [LinearMap.mem_ker, ha]
      · simp only [mem_filter, mem_univ, true_and, LinearMap.mem_ker] at ha ⊢
        simp [ha]
    have h2 : Fintype.card (LinearMap.ker A) = Fintype.card F ^ finrank F (LinearMap.ker A) :=
      Module.card_eq_pow_finrank
    have h3 : Fintype.card U = Fintype.card F ^ finrank F U := Module.card_eq_pow_finrank
    have h4 := LinearMap.finrank_range_add_finrank_ker A
    simp only [pa, mass, uniform, sum_const, h1, h2, h3, ← h4, nsmul_eq_mul]
    push_cast
    rw [pow_add]
    field_simp
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [H, fib, uniform, Real.log_inv, Real.log_pow, neg_neg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- A linear form that the values `Y` do not fix keeps its whole entropy beside them. -/
theorem Hc_linear (x : U →ₗ[F] F) (Y : U →ₗ[F] X) (u : U) (h1 : Y u = 0) (h2 : x u ≠ 0) :
    Hc (uniform U) x Y = Real.log (Fintype.card F) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (x.prod Y)
  have e2 := LinearMap.finrank_range_add_finrank_ker Y
  have e3 := LinearMap.finrank_range_add_finrank_ker (x.domRestrict (LinearMap.ker Y))
  have e4 : LinearMap.range (x.domRestrict (LinearMap.ker Y)) = ⊤ := by
    rw [eq_top_iff]
    intro t _
    exact ⟨(t / x u) • ⟨u, h1⟩, by simp [h2]⟩
  have e5 : finrank F (LinearMap.ker (x.domRestrict (LinearMap.ker Y))) = finrank F (LinearMap.ker (x.prod Y)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, LinearMap.ker_prod,
      inf_comm]
  rw [e4, finrank_top, finrank_self, e5] at e3
  have e6 : finrank F (LinearMap.range (x.prod Y)) = finrank F (LinearMap.range Y) + 1 := by omega
  have e7 := H_linear (x.prod Y)
  rw [e6] at e7
  have e8 : (fun ω => (x ω, Y ω)) = ⇑(x.prod Y) := rfl
  rw [Hc, e8, e7, H_linear]
  push_cast
  ring
end Rank

variable {F X Y : Type} [Field F] [Fintype F] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {n m r V : ℕ} (S : Scheme F X Y n m r V)

/-- What is seen, as a linear map. -/
def Scheme.seenMap (Q : Finset (Fin n)) (v : Fin V) :
    Coins F n m r →ₗ[F] X × (Fin V → F) × (Fin n → Fin V → Y) :=
  S.pub.prod ((LinearMap.pi fun v' => if v' < v then S.seed v' else 0).prod
    (LinearMap.pi fun i => LinearMap.pi fun v' => if i ∈ Q ∧ v' ≤ v then S.vote i v' else 0))

omit [Fintype F] in
theorem seen_eq (Q : Finset (Fin n)) (v : Fin V) : S.seen Q v = S.seenMap Q v := by
  funext u
  refine Prod.ext rfl (Prod.ext (funext fun v' => ?_) (funext fun i => funext fun v' => ?_))
  · by_cases h : v' < v <;> simp [Scheme.seen, Scheme.seenMap, h]
  · by_cases h : i ∈ Q ∧ v' ≤ v <;> simp only [Scheme.seen, Scheme.seenMap, h] <;> simp [h]

/-- Nothing of `u` shows in what is seen. -/
def Scheme.Quiet (Q : Finset (Fin n)) (v : Fin V) (u : Coins F n m r) : Prop :=
  S.pub u = 0 ∧ (∀ v' < v, S.seed v' u = 0) ∧ ∀ i ∈ Q, ∀ v' ≤ v, S.vote i v' u = 0

omit [Fintype F] in
theorem quiet_iff (Q : Finset (Fin n)) (v : Fin V) (u : Coins F n m r) : S.seenMap Q v u = 0 ↔ S.Quiet Q v u := by
  rw [← seen_eq]
  simp [Scheme.seen, Scheme.Quiet, funext_iff, Prod.ext_iff]
  exact fun _ _ => ⟨fun h i hi v' hv => h i v' hi hv, fun h i v' hi hv => h i hi v' hv⟩

omit [Fintype F] in
theorem Scheme.Opens.quiet {T : ℕ} (h : S.Opens T) {Q : Finset (Fin n)} (hQ : #Q = T) {v : Fin V} {u : Coins F n m r}
    (hu : S.Quiet Q v u) : S.seed v u = 0 := by
  have := h Q v hQ u 0 (by rw [seen_eq, (quiet_iff S Q v u).2 hu, map_zero])
  simpa using this

theorem Scheme.Fresh.quiet {T : ℕ} (h : S.Fresh T) {B : Finset (Fin n)} (hB : #B = T - 1) (v : Fin V) :
    ∃ u, S.Quiet B v u ∧ S.seed v u ≠ 0 := by
  by_contra hn
  push Not at hn
  have hd : Det (S.seed v) (S.seen B v) := fun u u' e => by
    rw [seen_eq] at e
    have := hn (u - u') ((quiet_iff S B v _).1 (by rw [map_sub, e, sub_self]))
    rwa [map_sub, sub_eq_zero] at this
  have := h B v hB
  rw [Hc_eq_zero_of_det (uniform_isProb _) hd] at this
  exact (log_card_pos (F := F)).ne this

omit [Fintype F] in
theorem Scheme.OnlyVotes.zero (h : S.OnlyVotes) {u : Coins F n m r} (h1 : S.pub u = 0) {i : Fin n} (h2 : u.1 i = 0)
    (v : Fin V) : S.vote i v u = 0 := by
  have := h i v u 0 (by simp [h1, h2])
  simpa using this

/-- The part of `u` that lies in the key `j`. -/
def part (j : Fin n) (u : Coins F n m r) : Coins F n m r := (Pi.single j (u.1 j), 0)

theorem rank_bound {T : ℕ} (h1 : 1 ≤ T) (hT : T ≤ n) (hv : S.OnlyVotes) (ho : S.Opens T) (hf : S.Fresh T) :
    (n - T) * V ≤ finrank F (LinearMap.range S.pub) := by
  obtain ⟨B, -, hB⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := T - 1) (by simp; omega)
  have hC : #(univ \ B) = n - T + 1 := by rw [card_univ_sdiff, Fintype.card_fin]; omega
  obtain ⟨j0, hj0⟩ := card_pos.1 (show 0 < #(univ \ B) by omega)
  set D := (univ \ B).erase j0 with hD
  have hDc : #D = n - T := by rw [hD, card_erase_of_mem hj0]; omega
  have quorum : ∀ j, j ∉ B → #(insert j B) = T := fun j hj => by rw [card_insert_of_notMem hj]; omega
  choose u hu hu' using hf.quiet S hB
  have li : LinearIndependent F fun p : D × Fin V => S.pub.rangeRestrict (part p.1 (u p.2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    set y : Coins F n m r := ∑ p : D × Fin V, c p • part p.1 (u p.2) with hy
    have y0 : S.pub y = 0 := by
      have := congrArg Subtype.val hc
      simpa [hy, map_sum] using this
    have y1 : ∀ i, y.1 i = ∑ p : D × Fin V, c p • (Pi.single (p.1 : Fin n) ((u p.2).1 p.1) : Fin n → Fin m → F) i :=
      fun i => by simp [hy, part, Prod.fst_sum, Finset.sum_apply]
    have y2 : ∀ i, i ∉ D → y.1 i = 0 := fun i hi => by
      rw [y1]
      refine sum_eq_zero fun p _ => ?_
      rw [Pi.single_eq_of_ne (fun e : i = p.1 => hi (by rw [e]; exact p.1.2)), smul_zero]
    have yB : ∀ i ∈ insert j0 B, ∀ v, S.vote i v y = 0 := fun i hi v => hv.zero S y0 (y2 i fun h => by
      rcases mem_insert.1 hi with rfl | hi
      · simp [hD] at h
      · simp [hD, hi] at h) v
    have ys : ∀ v, S.seed v y = 0 := fun v => by
      induction v using WellFoundedLT.induction with
      | _ v ih => exact ho.quiet S (quorum j0 (mem_sdiff.1 hj0).2) ⟨y0, ih, fun i hi v' _ => yB i hi v'⟩
    rintro ⟨j, v⟩
    have hjB : (j : Fin n) ∉ B := (mem_sdiff.1 (mem_of_mem_erase j.2)).2
    induction v using WellFoundedLT.induction with
    | _ v ih =>
    set z : Coins F n m r := ∑ v', c (j, v') • u v' with hz
    have zero : ∀ {W : Type} [AddCommGroup W] [Module F W] (L : Coins F n m r →ₗ[F] W),
        (∀ v', v ≤ v' → L (u v') = 0) → L z = 0 := fun L hL => by
      rw [hz, map_sum]
      refine sum_eq_zero fun v' _ => ?_
      rcases lt_or_ge v' v with h | h
      · rw [ih v' h, zero_smul, map_zero]
      · rw [map_smul, hL v' h, smul_zero]
    have z0 : S.pub (z - y) = 0 := by rw [map_sub, y0, zero _ fun v' _ => (hu v').1, sub_self]
    have zj : (z - y).1 j = 0 := by
      rw [Prod.fst_sub, Pi.sub_apply, y1, Fintype.sum_prod_type, sum_eq_single j, sub_eq_zero]
      · simp [hz, Prod.fst_sum, Finset.sum_apply]
      · intro j' _ hj'
        refine sum_eq_zero fun v' _ => ?_
        rw [Pi.single_eq_of_ne (fun e => hj' (Subtype.ext e).symm), smul_zero]
      · simp
    have key : S.seed v (z - y) = 0 := ho.quiet S (quorum j hjB) ⟨z0, fun v' h => by
      rw [map_sub, ys, zero _ fun w hw => (hu w).2.1 v' (h.trans_le hw), sub_self], fun i hi v' h => by
      rcases mem_insert.1 hi with rfl | hi
      · exact hv.zero S z0 zj v'
      · rw [map_sub, yB i (mem_insert_of_mem hi), zero _ fun w hw => (hu w).2.2 i hi v' (h.trans hw), sub_self]⟩
    rw [map_sub, ys, sub_zero, hz, map_sum, sum_eq_single v, map_smul, smul_eq_mul, mul_eq_zero] at key
    · exact key.resolve_right (hu' v)
    · intro w _ hw
      rcases lt_or_gt_of_ne hw with h | h
      · rw [ih w h, zero_smul, map_zero]
      · rw [map_smul, (hu w).2.1 v h, smul_zero]
    · simp
  simpa [hDc] using li.fintype_card_le_finrank

theorem claim_holds : Claim := by
  intro F X Y _ _ _ _ _ _ n m r V T S h1 hT hv ho hf
  rw [H_linear]
  refine mul_le_mul_of_nonneg_right ?_ log_card_pos.le
  have := rank_bound S h1 hT hv ho hf
  rw [← Nat.cast_sub hT]
  exact_mod_cast this

theorem bytes_holds : ClaimBytes := by
  intro F X Y _ _ _ _ _ _ m r S hq hv ho hf
  have := claim_holds F X Y 25 m r 4000 17 S (by norm_num) (by norm_num) hv ho hf
  rw [hq] at this
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  refine le_trans (le_of_eq ?_) this
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

end LowerBounds.Votes.Linear
