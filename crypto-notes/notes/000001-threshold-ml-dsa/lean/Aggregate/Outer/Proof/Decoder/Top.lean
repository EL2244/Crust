import Aggregate.Decoder.Proof.Search
import Aggregate.Outer.Proof.Decoder.Pins
import Aggregate.Outer.Proof.Opening.Each
import Aggregate.Outer.Proof.Opening.Stream

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Decoder

variable {K : Type} [Field K] {N : ℕ}

noncomputable def shiftHom (x y : K) : K[X][X] →+* K[X][X] :=
  (compRingHom (X + C (C y))).comp (mapRingHom (compRingHom (X + C x)))

theorem shiftHom_apply (x y : K) (Q : K[X][X]) : shiftHom x y Q = shiftAt x y Q := rfl

theorem shiftHom_CC (x y c : K) : shiftHom x y (C (C c)) = C (C c) := by
  simp [shiftHom]

theorem coeff_shift_monomial (x y c : K) (j i b a : ℕ) :
    ((shiftHom x y (monomial j (monomial i c))).coeff b).coeff a =
      ((shiftHom x y (monomial j (monomial i 1))).coeff b).coeff a * c := by
  have h : (monomial j (monomial i c) : K[X][X]) = C (C c) * monomial j (monomial i 1) := by
    rw [C_mul_monomial, C_mul_monomial, mul_one]
  rw [h, map_mul, shiftHom_CC, coeff_C_mul, coeff_C_mul, mul_comm]

theorem exists_kernel {E I : Type} [Fintype E] [Fintype I]
    (hc : Fintype.card E < Fintype.card I) (Mat : E → I → K) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ e, ∑ t, Mat e t * c t = 0 := by
  have h : LinearMap.ker (Matrix.mulVecLin (Matrix.of Mat)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨c, hc1, hc0⟩ := (Submodule.ne_bot_iff _).1 h
  refine ⟨c, hc0, fun e => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hc1) e
  simpa [Matrix.mulVec, dotProduct] using this

theorem sum_range_sub (m : ℕ) : ∑ b ∈ range m, (m - b) = m * (m + 1) / 2 := by
  have h1 : ∑ b ∈ range m, (m - b) = ∑ b ∈ range m, (b + 1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hb
    omega
  have h2 : (∑ b ∈ range (m + 1), b) * 2 = (m + 1) * m := by simpa using sum_range_id_mul_two (m + 1)
  rw [sum_range_succ'] at h2
  rw [h1]
  have h3 : m * (m + 1) = (∑ b ∈ range m, (b + 1)) * 2 := by
    rw [mul_comm m, ← h2, add_zero]
  omega

theorem interp : InterpStmt := by
  intro K _ N D m B M xs y hN
  let Is : Finset ((_ : ℕ) × ℕ) := (range (B + 1)).sigma fun j => range (M - D * j)
  let Es : Finset ((_ : ℕ) × ℕ) := (range m).sigma fun b => range (m - b)
  have hcard : Fintype.card (Fin N × Es) < Fintype.card Is := by
    have hE : Es.card = m * (m + 1) / 2 := by simp [Es, card_sigma, sum_range_sub]
    have hI : Is.card = unknowns D B M := by simp [Is, card_sigma, unknowns]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, hE, hI]
    exact hN
  have hIs : ∀ t : Is, t.1.1 ≤ B ∧ t.1.2 + D * t.1.1 < M := by
    rintro ⟨⟨j, i⟩, ht⟩
    simp only [Is, mem_sigma, mem_range] at ht
    dsimp only
    omega
  obtain ⟨c, hc0, hc⟩ := exists_kernel hcard fun (e : Fin N × Es) (t : Is) =>
    ((shiftHom (xs e.1) (y e.1) (monomial t.1.1 (monomial t.1.2 1))).coeff e.2.1.1).coeff e.2.1.2
  let Q : K[X][X] := ∑ t : Is, monomial t.1.1 (monomial t.1.2 (c t))
  have hQ : ∀ j i, (Q.coeff j).coeff i = ∑ t : Is, if t.1.1 = j ∧ t.1.2 = i then c t else 0 := by
    intro j i
    simp only [Q, finsetSum_coeff]
    refine sum_congr rfl fun t _ => ?_
    by_cases h1 : t.1.1 = j <;> by_cases h2 : t.1.2 = i <;> simp [coeff_monomial, h1, h2]
  refine ⟨Q, fun h0 => hc0 ?_, fun j i hji => ?_, fun x a b hab => ?_⟩
  · funext t₀
    have h := hQ t₀.1.1 t₀.1.2
    rw [h0, sum_eq_single t₀] at h
    · simpa using h.symm
    · rintro ⟨⟨j, i⟩, ht⟩ _ hne
      obtain ⟨⟨j₀, i₀⟩, ht₀⟩ := t₀
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    · simp
  · rw [hQ] at hji
    obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero hji
    by_cases h : t.1.1 = j ∧ t.1.2 = i
    · obtain ⟨rfl, rfl⟩ := h
      exact hIs t
    · simp [h] at ht
  · have hmem : (⟨b, a⟩ : (_ : ℕ) × ℕ) ∈ Es := by
      simp only [Es, mem_sigma, mem_range]
      omega
    have h1 := hc (x, ⟨_, hmem⟩)
    rw [← shiftHom_apply]
    simp only [Q, map_sum, finsetSum_coeff]
    rw [← h1]
    exact sum_congr rfl fun t _ => coeff_shift_monomial _ _ _ _ _ _ _

theorem comp_eval_shift (x y : K) (Q : K[X][X]) (p : K[X]) :
    (Q.eval p).comp (X + C x) = (shiftAt x y Q).eval (p.comp (X + C x) - C y) := by
  rw [shiftAt, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel, eval_map]
  exact (eval₂_hom (compRingHom (X + C x)) p).symm

theorem X_pow_dvd_eval (m : ℕ) (W : K[X][X]) (V : K[X]) (hV : X ∣ V)
    (hW : ∀ a b, a + b < m → (W.coeff b).coeff a = 0) : X ^ m ∣ W.eval V := by
  rw [eval_eq_sum_range]
  refine dvd_sum fun b _ => ?_
  by_cases hb : b ≤ m
  · have h1 : X ^ (m - b) ∣ W.coeff b := X_pow_dvd_iff.2 fun a ha => hW a b (by omega)
    have h2 : (X : K[X]) ^ m = X ^ (m - b) * X ^ b := by rw [← pow_add]; congr 1; omega
    rw [h2]
    exact mul_dvd_mul h1 (pow_dvd_pow_of_dvd hV b)
  · exact Dvd.dvd.mul_left ((pow_dvd_pow X (by omega)).trans (pow_dvd_pow_of_dvd hV b)) _

theorem natDegree_eval_le {D M : ℕ} {Q : K[X][X]} {p : K[X]} (hp : p.natDegree ≤ D)
    (hQ : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i + D * j < M) : (Q.eval p).natDegree ≤ M - 1 := by
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  by_cases h0 : Q.coeff j = 0
  · simp [h0]
  · have h1 := hQ j (Q.coeff j).natDegree (by simpa using h0)
    have h2 : (p ^ j).natDegree ≤ j * D := natDegree_pow_le.trans (Nat.mul_le_mul_left j hp)
    have h3 := natDegree_mul_le (p := Q.coeff j) (q := p ^ j)
    rw [mul_comm j D] at h2
    omega

theorem eval_eq_zero {xs y : Fin N → K} (hxs : Function.Injective xs) {D a m B M : ℕ} {Q : K[X][X]}
    (hQ : Interpolates xs y D m B M Q) (hM : M ≤ m * a) {p : K[X]} (hp : Close xs y D a p) :
    Q.eval p = 0 := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hM1 : 1 ≤ M := by
    have h1 : Q.coeff Q.natDegree ≠ 0 := by simpa using hQ0
    have := (hQ.1 Q.natDegree (Q.coeff Q.natDegree).natDegree (by simpa using h1)).2
    omega
  let S : Finset (Fin N) := univ.filter fun x => p.eval (xs x) = y x
  have hS : a ≤ S.card := by
    have h := hp.2
    rwa [show {x | p.eval (xs x) = y x} = (S : Set (Fin N)) by ext x; simp [S], Set.ncard_coe_finset] at h
  have hdvd : ∀ x ∈ S, (X - C (xs x)) ^ m ∣ Q.eval p := by
    intro x hx
    rw [X_sub_C_pow_dvd_iff, comp_eval_shift (xs x) (y x)]
    refine X_pow_dvd_eval m _ _ ?_ (hQ.2 x)
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [eval_comp, (mem_filter.1 hx).2]
  have hprod : ∏ x ∈ S, (X - C (xs x)) ^ m ∣ Q.eval p :=
    prod_dvd_of_coprime (fun x _ z _ hxz => (pairwise_coprime_X_sub_C hxs hxz).pow) hdvd
  refine eq_zero_of_dvd_of_natDegree_lt hprod ?_
  rw [natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C _).pow m]
  have h1 : ∑ x ∈ S, ((X - C (xs x)) ^ m : K[X]).natDegree = S.card * m := by simp [natDegree_pow]
  have h2 : m * a ≤ S.card * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hS
  have h3 := natDegree_eval_le hp.1 fun j i h => (hQ.1 j i h).2
  omega

theorem natDegree_le_of_interpolates {xs y : Fin N → K} {D m B M : ℕ} {Q : K[X][X]}
    (hQ : Interpolates xs y D m B M Q) : Q.natDegree ≤ B := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have h1 : Q.coeff Q.natDegree ≠ 0 := by simpa using hQ0
  exact (hQ.1 Q.natDegree (Q.coeff Q.natDegree).natDegree (by simpa using h1)).1

theorem card_roots_le {xs y : Fin N → K} {D m B M : ℕ} {Q : K[X][X]}
    (hQ : Interpolates xs y D m B M Q) : Q.roots.toFinset.card ≤ B :=
  (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans (natDegree_le_of_interpolates hQ))

theorem close_zero {xs : Fin N → K} (hxs : Function.Injective xs) {D a : ℕ} (hD : D < a) {p : K[X]}
    (hp : Close xs 0 D a p) : p = 0 := by
  let S : Finset (Fin N) := univ.filter fun x => p.eval (xs x) = (0 : Fin N → K) x
  have hS : a ≤ S.card := by
    have h := hp.2
    rwa [show {x | p.eval (xs x) = (0 : Fin N → K) x} = (S : Set (Fin N)) by ext x; simp [S],
      Set.ncard_coe_finset] at h
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (S.image xs) (fun z hz => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact (mem_filter.1 hx).2
  · rw [card_image_of_injective _ hxs]
    have := hp.1
    omega

theorem root : RootStmt := by
  intro K _ N D a m B M xs y hxs
  refine ⟨fun Q hQ => ⟨fun hM p hp => eval_eq_zero hxs hQ hM hp, fun h0 => ?_⟩,
    fun hD p hp => close_zero hxs hD hp⟩
  have h : {p | Q.eval p = 0} = (Q.roots.toFinset : Set K[X]) := by
    ext p
    simp [h0]
  rw [h, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast card_roots_le hQ

theorem join_eq {xs : Fin N → K} {D a : ℕ} (ha : a ≤ N) (w : ℕ → Fin N → K) (R : ℕ → Finset K[X]) :
    ∀ t, (∀ j < t, (∀ p ∈ R j, p.natDegree ≤ D) ∧ ∀ p, Close xs (w j) D a p → p ∈ R j) →
      (join xs a w R t : Set (Fin t → K[X])) = listOf xs D a fun j : Fin t => w j := by
  intro t
  induction t with
  | zero =>
    intro _
    ext P
    have hP : P = fun i => i.elim0 := Subsingleton.elim _ _
    simp [join, listOf, hP, ha, Set.ncard_univ]
  | succ t ih =>
    intro hR
    have ih' := ih fun j hj => hR j (by omega)
    obtain ⟨hdeg, hmem⟩ := hR t (by omega)
    ext P
    simp only [join, coe_filter, Set.mem_ofPred_eq, mem_image, mem_product, listOf]
    constructor
    · rintro ⟨⟨c, ⟨hc1, hc2⟩, rfl⟩, hag⟩
      refine ⟨fun j => ?_, hag⟩
      have h1 : c.1 ∈ listOf xs D a fun j : Fin t => w j := by rw [← ih']; exact hc1
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hdeg _ hc2
      · simpa using h1.1 i
    · rintro ⟨hd, hag⟩
      refine ⟨⟨(Fin.init P, P (Fin.last t)), ⟨?_, ?_⟩, Fin.snoc_init_self P⟩, hag⟩
      · have h1 : Fin.init P ∈ listOf xs D a fun j : Fin t => w j :=
          ⟨fun i => hd _, hag.trans (Set.ncard_le_ncard (fun x hx i => hx i.castSucc))⟩
        rw [← ih'] at h1
        exact h1
      · exact hmem _ ⟨hd _, hag.trans (Set.ncard_le_ncard fun x hx => hx (Fin.last t))⟩

theorem joinList_toFinset (xs : Fin N → K) (a : ℕ) (w : ℕ → Fin N → K) (R : ℕ → List K[X]) :
    ∀ t, (joinList xs a w R t).toFinset = join xs a w (fun t => (R t).toFinset) t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    ext P
    simp only [joinList, join, List.mem_toFinset, List.mem_filter, List.mem_flatMap, List.mem_map, mem_filter,
      mem_image, mem_product, decide_eq_true_eq, ← ih, Prod.exists]
    have cnt : ((List.finRange N).countP fun x => decide (∀ j : Fin (t + 1), (P j).eval (xs x) = w j x)) =
        Set.ncard {x | ∀ j : Fin (t + 1), (P j).eval (xs x) = w j x} := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _),
        ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp
    rw [cnt]
    constructor
    · rintro ⟨⟨c, hc, p, hp, rfl⟩, hag⟩
      exact ⟨⟨c, p, ⟨List.mem_toFinset.1 (by simpa using hc), hp⟩, rfl⟩, hag⟩
    · rintro ⟨⟨c, p, ⟨hc, hp⟩, rfl⟩, hag⟩
      exact ⟨⟨c, by simpa using hc, p, hp, rfl⟩, hag⟩

theorem joinList_nodup (xs : Fin N → K) (a : ℕ) (w : ℕ → Fin N → K) {R : ℕ → List K[X]} (hR : ∀ t, (R t).Nodup) :
    ∀ t, (joinList xs a w R t).Nodup
  | 0 => List.nodup_singleton _
  | t + 1 => by
    refine List.Nodup.filter _ (List.nodup_flatMap.2 ⟨fun c _ => (hR t).map fun p q h => ?_,
      (joinList_nodup xs a w hR t).pairwise_of_forall_ne fun c _ c' _ hne P h1 h2 => hne ?_⟩)
    · simpa using congrFun h (Fin.last t)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨q, -, h⟩ := List.mem_map.1 h2
      simpa using (congrArg Fin.init h).symm

theorem join_list : JoinStmt := by
  intro K _ N D A t xs w R hxs hJ hA hR
  have h := join_eq (xs := xs) hA w R t hR
  refine ⟨h, ?_⟩
  have h2 := fold_list K N t D A (A - 1) xs (fun j : Fin t => w j) hxs hJ le_rfl
  rw [← h, Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

theorem cands_ok {xs : Fin N → K} (hxs : Function.Injective xs) {D a m B M : ℕ} (hD : D < a)
    (hM : M ≤ m * a) {sol : (Fin N → K) → K[X][X]} (hs : Solves xs D m B M sol) (y : Fin N → K) :
    ((∀ p ∈ cands D sol y, p.natDegree ≤ D) ∧ ∀ p, Close xs y D a p → p ∈ cands D sol y) ∧
      (cands D sol y).card ≤ max 1 B := by
  unfold cands
  split_ifs with h0
  · subst h0
    refine ⟨⟨fun p hp => ?_, fun p hp => ?_⟩, by simp⟩
    · simp [mem_singleton.1 hp]
    · simp [close_zero hxs hD hp]
  · refine ⟨⟨fun p hp => (mem_filter.1 hp).2, fun p hp => mem_filter.2 ⟨?_, hp.1⟩⟩, ?_⟩
    · simp [(hs y).1, eval_eq_zero hxs (hs y).2 hM hp]
    · exact (card_filter_le _ _).trans ((card_roots_le (hs y).2).trans (le_max_right _ _))

theorem candList_ok [Search K] (h : Finds K) {xs : Fin N → K} {D m B M : ℕ} {sol : (Fin N → K) → K[X][X]}
    (hs : Solves xs D m B M sol) (y : Fin N → K) :
    (candList D sol y).Nodup ∧ (candList D sol y).toFinset = cands D sol y := by
  unfold candList cands
  split_ifs
  · simp
  · exact h D _ (hs y).1

instance : Fact (Finds Fields.K) := ⟨fun D Q hQ => ⟨(Aggregate.Roots.pinned_stmt D Q hQ).2.1, by
  convert (Aggregate.Roots.pinned_stmt D Q hQ).2.2.1⟩⟩

omit [Field K] in
theorem rows_injective {cm : ℕ → K} (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) {d : ℕ} (hd : d ≤ 27) :
    Function.Injective fun x : Fin (2 ^ d) => cm x := by
  intro x z h
  have h27 : 2 ^ d ≤ 2 ^ 27 := Nat.pow_le_pow_right (by norm_num) hd
  exact Fin.ext (hcm (lt_of_lt_of_le x.2 h27) (lt_of_lt_of_le z.2 h27) h)

theorem ext_gs : ExtGSStmt := by
  intro K _ _ finds cm mu m B M l sol Wit f hcm hk hk2 hdepth hJ hA hM hs
  have hxs : Function.Injective fun x : Fin (rowsOf mu l) => cm x := rows_injective hcm hdepth
  have hD : degOf mu l < l.A - 1 := by
    by_contra h
    have h1 : (l.A - 1) ^ 2 ≤ rowsOf mu l * degOf mu l := by
      rw [pow_two]; exact Nat.mul_le_mul hA (not_lt.1 h)
    omega
  have hc := fun t : ℕ => cands_ok hxs hD hM hs fun x : Fin (rowsOf mu l) => f x t
  have hj := fun t : ℕ => join_list K (rowsOf mu l) (degOf mu l) l.A t (fun x => cm x)
    (fun t x => f x t) (column mu l sol f) hxs hJ hA fun j _ => (hc j).1
  have hlam : tupleTable (mu - l.k) l.k '' decoded cm mu l sol f (2 ^ l.k) = Candidates cm mu l f := by
    rw [lam_list K cm mu l f hk hk2, decoded, (hj _).1]
  refine ⟨hlam, fun hW => ?_, fun t _ => ?_⟩
  · obtain ⟨W, hW, hw⟩ := hW
    rw [← hlam] at hW
    obtain ⟨P, hP, rfl⟩ := hW
    have hL : (decodedList cm mu l sol f (2 ^ l.k)).toFinset = decoded cm mu l sol f (2 ^ l.k) := by
      rw [decodedList, joinList_toFinset, decoded]
      congr 1
      funext t
      exact (candList_ok finds.out hs _).2
    rw [← hL, Finset.mem_coe, List.mem_toFinset] at hP
    unfold extGS
    cases h : (decodedList cm mu l sol f (2 ^ l.k)).find? fun P => decide (Wit (tupleTable (mu - l.k) l.k P)) with
    | none => exact absurd hw (by simpa using List.find?_eq_none.1 h P hP)
    | some Q => simpa using List.find?_some h
  · rw [card_product]
    exact Nat.mul_le_mul (hj t).2 (hc t).2

theorem ext_rbr : ExtRbrStmt := by
  intro K E _ _ _ _ _ _ _ nz cols m B M κ cm kd l rest St Msg Str _ _ Wit front dec acc n sol hl hnz hok
    hcm hz hfront hreal hM hs
  have hok' := hok
  rw [hl] at hok'
  obtain ⟨hk, ⟨_, hk2, hdepth, _, _, hJ, hA, _⟩, _⟩ := hok'
  refine open_rbr K E nz cols κ cm kd l rest St Msg Str Wit front dec acc n hl hnz hok hcm hz hfront
    hreal (fun x f => extGS cm kd.mu l sol (Wit x) f) fun x f => ?_
  exact (ext_gs K cm kd.mu m B M l sol (Wit x) f hcm hk hk2 hdepth hJ
    (le_trans (by omega) hA) hM hs).2.1

theorem exists_solver (xs : Fin N → K) {D m B M : ℕ} (h : conditions N m < unknowns D B M) :
    ∃ sol, Solves xs D m B M sol := by
  choose sol hsol using fun y => interp K N D m B M xs y h
  exact ⟨sol, hsol⟩

theorem ext_pins : ExtPinsStmt := by
  intro pc hpc
  obtain ⟨l, hl, ⟨A, m, B, M, low⟩, hc, hA, hL, hS, ⟨h1, h2, hD, hlow⟩, hcols, hg⟩ := rows_ok pc hpc
  dsimp only at hA hL hS h1 h2 hlow hg
  obtain ⟨rest, hrest⟩ : ∃ rest, pc.2.2.levels = l :: rest := by
    cases h : pc.2.2.levels with
    | nil => simp [h] at hl
    | cons l' rest =>
      simp only [h, List.take_succ_cons, List.take_zero, List.mem_singleton] at hl
      exact ⟨rest, by rw [hl]⟩
  refine ⟨l, rest, m, B, M, low, hrest, hA ▸ hc, hL, hS, exists_solver _ hS.1,
    ⟨h1, h2, fun B' M' h => ?_⟩, hcols, hg⟩
  exact absurd (h.1.trans_le ((unknowns_le hD B' h.2).trans hlow)) (lt_irrefl _)

end Aggregate.Iop.Decoder
