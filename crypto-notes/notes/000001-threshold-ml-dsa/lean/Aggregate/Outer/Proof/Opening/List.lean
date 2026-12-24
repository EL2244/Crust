import Aggregate.Outer.Proof.Opening.Defs

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace ListProof

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_map_eq {ι : Type} (P : E[X]) {D : ℕ} (hP : P.natDegree ≤ D) (s : Finset ι)
    (hs : D < s.card) (node : ι → K) (hnode : Set.InjOn node s) (v : ι → K)
    (hv : ∀ i ∈ s, P.eval (algebraMap K E (node i)) = algebraMap K E (v i)) :
    ∃ V : K[X], V.natDegree ≤ D ∧ V.map (algebraMap K E) = P := by
  obtain ⟨s', hs's, hcard⟩ := Finset.exists_subset_card_eq (s := s) (n := D + 1) hs
  have hinj' : Set.InjOn node s' := hnode.mono (by exact_mod_cast hs's)
  set V := Lagrange.interpolate s' node v with hVdef
  have hVdeg : V.natDegree ≤ D := by
    have hlt := Lagrange.degree_interpolate_lt (s := s') (v := node) v hinj'
    rw [hcard] at hlt
    by_cases hV0 : V = 0
    · rw [hV0, natDegree_zero]; exact Nat.zero_le _
    · rw [degree_eq_natDegree hV0] at hlt
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
  refine ⟨V, hVdeg, ?_⟩
  have hφ : Function.Injective (algebraMap K E) := (algebraMap K E).injective
  have himg : (s'.image fun i => algebraMap K E (node i)).card = D + 1 := by
    rw [Finset.card_image_of_injOn, hcard]
    intro i hi j hj hij
    exact hinj' hi hj (hφ hij)
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (s'.image fun i => algebraMap K E (node i))
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [eval_map, eval₂_at_apply, hVdef, Lagrange.eval_interpolate_at_node v hinj' hi]
    exact (hv i (hs's hi)).symm
  · rw [himg]
    exact Nat.lt_succ_of_le (max_le ((natDegree_map_le).trans hVdeg) hP)

theorem eval_eq_of_map {V : K[X]} {P : E[X]} (h : V.map (algebraMap K E) = P) (z w : K)
    (hz : P.eval (algebraMap K E z) = algebraMap K E w) : V.eval z = w := by
  apply (algebraMap K E).injective
  rw [← hz, ← h, eval_map, eval₂_at_apply]

theorem div_mod_aux {n t j : ℕ} (hj : j < 2 ^ n) :
    (t * 2 ^ n + j) / 2 ^ n = t ∧ (t * 2 ^ n + j) % 2 ^ n = j := by
  have hp : 0 < 2 ^ n := by positivity
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem table_core {n k rate A ncols : ℕ} {cm : ℕ → K} {f : ℕ → ℕ → K} (hk2 : k ≤ 2 ^ n)
    (hAD : 2 ^ n - 1 + k < A - 1) (hdepth : n + rate ≤ 27)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) (hz : ∀ x t, ncols ≤ t → f x t = 0)
    (W : Fin (cols k) → E[X]) (hdeg : ∀ t, (W t).natDegree ≤ 2 ^ n - 1 + k)
    (S : Set (Fin (2 ^ (n + rate)))) (hS : A - 1 ≤ S.ncard)
    (hSW : ∀ x ∈ S, ∀ t : Fin (cols k),
      (W t).eval (algebraMap K E (cm x)) = algebraMap K E (f x t)) :
    ∃ T : ℕ → K, (∀ y, 2 ^ (n + k) ≤ y → T y = 0) ∧
      (∃ o : ℕ → ℕ → K, A - 1 ≤ Set.ncard {x : Fin (2 ^ (n + rate)) | ∀ t < 2 ^ k,
        enc n (fun j => T (t * 2 ^ n + j)) (cm x) + above n k (o t) (cm x) = f x t}) ∧
      (∀ y, ncols * 2 ^ n ≤ y → T y = 0) ∧ ∀ y, tableOf n W y = algebraMap K E (T y) := by
  have hNle : 2 ^ (n + rate) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hdepth
  have hcols : cols k = 2 ^ k := cols_eq k
  have hSinj : Set.InjOn (fun x : Fin (2 ^ (n + rate)) => cm x) (S.toFinset : Set _) := by
    intro x _ y _ hxy
    exact Fin.ext (hcm (show (x : ℕ) < 2 ^ 27 from lt_of_lt_of_le x.2 hNle)
      (show (y : ℕ) < 2 ^ 27 from lt_of_lt_of_le y.2 hNle) hxy)
  have hScard : 2 ^ n - 1 + k < S.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']; omega
  have hex : ∀ t : Fin (cols k), ∃ V : K[X], V.natDegree ≤ 2 ^ n - 1 + k ∧
      V.map (algebraMap K E) = W t := fun t =>
    exists_map_eq (W t) (hdeg t) S.toFinset hScard (fun x => cm x) hSinj (fun x => f x t)
      fun x hx => hSW x (Set.mem_toFinset.mp hx) t
  choose V hVdeg hVmap using hex
  have hVeval : ∀ t, ∀ x ∈ S, (V t).eval (cm x) = f x t :=
    fun t x hx => eval_eq_of_map (hVmap t) _ _ (hSW x hx t)
  refine ⟨fun y => if h : y / 2 ^ n < cols k then coord (y % 2 ^ n) (V ⟨y / 2 ^ n, h⟩) else 0,
    ?_, ⟨fun t u => if h : t < cols k then coord (2 ^ n + u) (V ⟨t, h⟩) else 0, ?_⟩, ?_, ?_⟩
  ·
    intro y hy
    have : ¬ y / 2 ^ n < cols k := by
      rw [hcols, not_lt, Nat.le_div_iff_mul_le (by positivity), ← pow_add, add_comm]
      exact hy
    dsimp only
    rw [dif_neg this]
  ·
    refine le_trans hS (Set.ncard_le_ncard ?_ (Set.toFinite _))
    intro x hx
    show ∀ t < 2 ^ k, _
    intro t ht
    have htc : t < cols k := by rw [hcols]; exact ht
    have hsplit := eq_encP_add_overP (E := K) hk2 (hVdeg ⟨t, htc⟩)
    have hval := hVeval ⟨t, htc⟩ x hx
    rw [hsplit, eval_add, eval_encP, eval_overP] at hval
    refine Eq.trans ?_ hval
    dsimp only
    congr 1
    · unfold enc
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hd, hm⟩ := div_mod_aux (t := t) (Finset.mem_range.mp hj)
      have hlt : (t * 2 ^ n + j) / 2 ^ n < cols k := by rw [hd]; exact htc
      congr 1
      dsimp only
      rw [dif_pos hlt]
      have e : (⟨(t * 2 ^ n + j) / 2 ^ n, hlt⟩ : Fin (cols k)) = ⟨t, htc⟩ := Fin.ext hd
      rw [e, hm]
    · congr 1
      funext u
      rw [dif_pos htc]
  ·
    intro y hy
    dsimp only
    by_cases h : y / 2 ^ n < cols k
    · have hty : ncols ≤ y / 2 ^ n := (Nat.le_div_iff_mul_le (by positivity)).mpr hy
      have hV0 : V ⟨y / 2 ^ n, h⟩ = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
          (S.toFinset.image fun x : Fin (2 ^ (n + rate)) => cm x)
        · intro z hz'
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
          rw [hVeval _ x (Set.mem_toFinset.mp hx)]
          exact hz x _ hty
        · rw [Finset.card_image_of_injOn hSinj]
          exact lt_of_le_of_lt (hVdeg _) hScard
      rw [dif_pos h, hV0, map_zero]
    · rw [dif_neg h]
  ·
    intro y
    unfold tableOf
    dsimp only
    by_cases h : y / 2 ^ n < cols k
    · rw [dif_pos h, dif_pos h, ← hVmap ⟨y / 2 ^ n, h⟩, coord_map]
    · rw [dif_neg h, dif_neg h, map_zero]

end ListProof

variable {K E : Type} [Field K] [Field E] [Algebra K E] [CharP E 2] {nz : ℕ}

open Aggregate.Iop.ListProof in
theorem start_table {q mu ncols c : ℕ} {κ : ℚ} {l : Lv} {cm : ℕ → K} {f : ℕ → ℕ → K}
    (hk : l.k ≤ mu) (hok : l.Ok q nz (mu - l.k) κ) (hcm : Set.InjOn cm (Set.Iio (2 ^ 27)))
    (hz : ∀ x t, ncols ≤ t → f x t = 0) (hc : c = l.k) {W : Fin (cols c) → E[X]}
    (hW : W ∈ listAt (fun x => algebraMap K E (cm x)) (mu - l.k) l
      (fun x t => algebraMap K E (f x t)) c []) :
    ∃ T ∈ Candidates cm mu l f, (∀ y, ncols * 2 ^ (mu - l.k) ≤ y → T y = 0) ∧
      ∀ y, tableOf (mu - l.k) W y = algebraMap K E (T y) := by
  subst hc
  obtain ⟨_, hk2, hdepth, _, _, hND, hAk, _⟩ := hok
  have hAD : 2 ^ (mu - l.k) - 1 + l.k < l.A - 1 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : (l.A - 1) * (l.A - 1) ≤ (l.A - 1) * (2 ^ (mu - l.k) - 1 + l.k) :=
      Nat.mul_le_mul_left _ hle
    have h2 : (l.A - 1) * (2 ^ (mu - l.k) - 1 + l.k) ≤
        2 ^ (mu - l.k + l.rate) * (2 ^ (mu - l.k) - 1 + l.k) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [sq] at hND
    omega
  obtain ⟨hdeg, hagree⟩ := hW
  have hword : ∀ (t : Fin (cols l.k)) (x : Fin (l.rows (mu - l.k))),
      word (fun x => algebraMap K E (cm x)) (fun x t => algebraMap K E (f x t))
        (l.rows (mu - l.k)) l.k l.k [] t x = algebraMap K E (f x t) := by
    intro t x
    simp [word, cur, cj]
  have hthr : l.thr l.k = l.A - 1 := by simp [Lv.thr]
  rw [hthr] at hagree
  obtain ⟨T, h1, ⟨o, h2⟩, h3, h4⟩ := table_core (n := mu - l.k) (rate := l.rate) (A := l.A)
    (E := E) hk2 hAD hdepth hcm hz W hdeg _ hagree fun x hx t => (hx t).trans (hword t x)
  refine ⟨T, ⟨fun y hy => h1 y (by rwa [Nat.sub_add_cancel hk]), o, h2⟩, h3, h4⟩

theorem opening_list : OpeningListStmt := by
  intro K _ cm mu l W f hAk hH
  obtain ⟨hz, hf⟩ := hH
  refine ⟨hz, fun _ _ => 0, ?_⟩
  have huniv : ∀ x : Fin (2 ^ (mu - l.k + l.rate)), ∀ t < 2 ^ l.k,
      enc (mu - l.k) (fun j => W (t * 2 ^ (mu - l.k) + j)) (cm x) +
        above (mu - l.k) l.k (fun _ => 0) (cm x) = f x t := by
    intro x t ht
    rw [hf x x.2 t ht]
    simp [above]
  calc l.A - 1 ≤ 2 ^ (mu - l.k + l.rate) := by omega
    _ = Set.ncard (Set.univ : Set (Fin (2 ^ (mu - l.k + l.rate)))) := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ _ := Set.ncard_le_ncard (fun x _ => huniv x) (Set.toFinite _)

end Aggregate.Iop
