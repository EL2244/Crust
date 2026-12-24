import Digest.Statement

/-!
# Planting

Writing a matrix into a stream, and taking out the matrix that stood there, is an involution on
pairs of a stream and a matrix. An involution keeps the uniform distribution.
-/

namespace Digest

/-! ## Lists of draws -/

/-- The kept values of a list of draws. -/
def keptOf (ds : List ℕ) : List ℕ := (ds.map (· % 2 ^ 46)).filter (· < P)

theorem P_lt : P < 2 ^ 46 := by decide

theorem keptOf_cons (d : ℕ) (ds : List ℕ) :
    keptOf (d :: ds) = if d % 2 ^ 46 < P then d % 2 ^ 46 :: keptOf ds else keptOf ds := by
  simp only [keptOf, List.map_cons, List.filter_cons, decide_eq_true_eq]

theorem keptOf_lt {ds : List ℕ} {v : ℕ} (h : v ∈ keptOf ds) : v < P := by
  simpa using (List.mem_filter.1 h).2

theorem overwrite_nil (ds : List ℕ) : overwrite ds [] = ds := by cases ds <;> rfl

theorem length_overwrite (ds vs : List ℕ) : (overwrite ds vs).length = ds.length := by
  fun_induction overwrite ds vs <;> simp_all

theorem overwrite_lt (ds vs : List ℕ) (hd : ∀ d ∈ ds, d < 2 ^ 48) (hv : ∀ v ∈ vs, v < P) :
    ∀ d ∈ overwrite ds vs, d < 2 ^ 48 := by
  have := P_lt
  fun_induction overwrite ds vs with
  | case1 d ds v vs _ ih =>
    simp only [List.forall_mem_cons] at *
    exact ⟨by omega, ih hd.2 hv.2⟩
  | case2 d ds v vs _ ih =>
    simp only [List.forall_mem_cons] at *
    exact ⟨hd.1, ih hd.2 hv⟩
  | case3 => exact hd

/-- The written values are the first kept values, and the later ones stay. -/
theorem keptOf_overwrite (ds vs : List ℕ) (hv : ∀ v ∈ vs, v < P) (hl : vs.length ≤ (keptOf ds).length) :
    keptOf (overwrite ds vs) = vs ++ (keptOf ds).drop vs.length := by
  have := P_lt
  induction ds generalizing vs with
  | nil => cases vs <;> simp_all [keptOf, overwrite]
  | cons d ds ih =>
    cases vs with
    | nil => simp [overwrite_nil]
    | cons v vs =>
      have hv' := List.forall_mem_cons.1 hv
      rw [keptOf_cons] at hl
      rw [overwrite, keptOf_cons d]
      split_ifs at hl ⊢ with h
      · have e : (d / 2 ^ 46 * 2 ^ 46 + v) % 2 ^ 46 = v := by omega
        rw [keptOf_cons, e, if_pos hv'.1, ih vs hv'.2 (by simpa using hl)]
        simp
      · rw [keptOf_cons, if_neg h, ih _ hv hl]

/-- Writing the old values back restores the draws. -/
theorem overwrite_back (ds vs : List ℕ) (hv : ∀ v ∈ vs, v < P) (hl : vs.length ≤ (keptOf ds).length) :
    overwrite (overwrite ds vs) ((keptOf ds).take vs.length) = ds := by
  have := P_lt
  induction ds generalizing vs with
  | nil => cases vs <;> simp_all [keptOf, overwrite]
  | cons d ds ih =>
    cases vs with
    | nil => simp [overwrite_nil]
    | cons v vs =>
      have hv' := List.forall_mem_cons.1 hv
      rw [keptOf_cons] at hl
      rw [overwrite, keptOf_cons d]
      split_ifs at hl ⊢ with h
      · have e : (d / 2 ^ 46 * 2 ^ 46 + v) % 2 ^ 46 = v := by omega
        have e' : (d / 2 ^ 46 * 2 ^ 46 + v) / 2 ^ 46 * 2 ^ 46 + d % 2 ^ 46 = d := by omega
        rw [List.length_cons, List.take_succ_cons, overwrite, e, if_pos hv'.1, e',
          ih vs hv'.2 (by simpa using hl)]
      · have := ih _ hv hl
        cases hk : keptOf ds with
        | nil => simp [hk] at hl
        | cons w ws =>
          rw [hk, List.length_cons, List.take_succ_cons] at this
          rw [List.length_cons, List.take_succ_cons, overwrite, if_neg h, this]

/-! ## The coefficients of a matrix -/

theorem getElem?_flatMap_of_length {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n)
    (l : List α) (i j : ℕ) (hj : j < n) :
    (l.flatMap f)[n * i + j]? = l[i]?.bind fun a => (f a)[j]? := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp [List.getElem?_append_left, hf, hj]
    | succ i =>
      rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf,
        show n * (i + 1) + j - n = n * i + j by rw [Nat.mul_succ]; omega, ih]
      simp

theorem length_flatMap_of_length {α β : Type} (f : α → List β) (n : ℕ) (hf : ∀ a, (f a).length = n)
    (l : List α) : (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

private theorem length_row (G : KeyMatrix) (t : Row) :
    (([0, 1] : List (Fin 2)).flatMap fun c => List.ofFn fun u => (G t c u).val).length = 512 :=
  length_flatMap_of_length _ 256 (fun _ => List.length_ofFn) _

theorem length_coefficients (G : KeyMatrix) : (coefficients G).length = 9216 := by
  rw [coefficients, length_flatMap_of_length _ 512 (length_row G), List.length_append,
    List.length_ofFn, List.length_ofFn]

theorem coefficients_lt (G : KeyMatrix) : ∀ v ∈ coefficients G, v < P := by
  simp only [coefficients, List.mem_flatMap, List.mem_ofFn]
  rintro v ⟨t, -, c, -, u, rfl⟩
  exact ZMod.val_lt _

theorem getElem?_coefficients (G : KeyMatrix) (t : Row) (c : Fin 2) (u : Fin 256) :
    (coefficients G)[256 * (2 * t.number + c) + u]? = some (G t c u).val := by
  have hc := c.isLt
  have hu := u.isLt
  have hrow : ((List.ofFn fun t : Fin 16 => (Sum.inl t : Row)) ++
      List.ofFn fun r : Fin 2 => (Sum.inr r : Row))[t.number]? = some t := by
    revert t; decide
  have hcol : ([0, 1] : List (Fin 2))[c.val]? = some c := by revert c; decide
  rw [coefficients, show 256 * (2 * t.number + c) + u = 512 * t.number + (256 * c + u) by ring,
    getElem?_flatMap_of_length _ 512 (length_row G) _ _ _ (by omega), hrow, Option.bind_some,
    getElem?_flatMap_of_length _ 256 (fun _ => List.length_ofFn) _ _ _ hu, hcol, Option.bind_some,
    List.getElem?_ofFn, dif_pos hu]

theorem exists_place (i : ℕ) (hi : i < 9216) :
    ∃ (t : Row) (c : Fin 2) (u : Fin 256), i = 256 * (2 * t.number + c) + u := by
  have : ∀ n < 18, ∃ t : Row, t.number = n := by decide
  obtain ⟨t, ht⟩ := this (i / 512) (by omega)
  exact ⟨t, ⟨i / 256 % 2, by omega⟩, ⟨i % 256, by omega⟩, by simp only [ht]; omega⟩

theorem place_lt (t : Row) (c : Fin 2) (u : Fin 256) : 256 * (2 * t.number + c) + u < 9216 := by
  have : t.number < 18 := by revert t; decide
  omega

/-! ## Streams -/

/-- The draws of a stream. -/
def draws (x : Stream) : List ℕ := List.ofFn fun i => (x i).val

theorem kept_eq (x : Stream) : kept x = keptOf (draws x) := by
  rw [kept, keptOf, draws, List.map_ofFn]; rfl

theorem draws_injective : Function.Injective draws := fun _ _ h =>
  funext fun i => Fin.ext (congrFun (List.ofFn_injective h) i)

private theorem ofFn_lt {n m : ℕ} (x : Fin n → Fin m) : ∀ d ∈ List.ofFn fun i => (x i).val, d < m := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
  exact (x i).isLt

private theorem ofFn_getD {n m : ℕ} [NeZero m] (l : List ℕ) (hl : l.length = n) (h : ∀ d ∈ l, d < m) :
    (List.ofFn fun i : Fin n => (Fin.ofNat m (l.getD i 0)).val) = l := by
  refine List.ext_getElem (by rw [hl, List.length_ofFn]) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, Fin.val_ofNat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]
  exact Nat.mod_eq_of_lt (h _ (List.getElem_mem _))

theorem draws_lt (x : Stream) : ∀ d ∈ draws x, d < 2 ^ 48 := by
  unfold draws; exact ofFn_lt x

theorem draws_plant (x : Stream) (G : KeyMatrix) (h : ¬ (kept x).length < 9216) :
    draws (plant x G) = overwrite (draws x) (coefficients G) := by
  have hlen : (overwrite (draws x) (coefficients G)).length = 9656 := by
    rw [length_overwrite, draws, List.length_ofFn]
  have hlt := overwrite_lt (draws x) (coefficients G) (draws_lt x) (coefficients_lt G)
  rw [plant, if_neg h]
  exact ofFn_getD _ hlen hlt

theorem kept_plant (x : Stream) (G : KeyMatrix) (h : ¬ (kept x).length < 9216) :
    kept (plant x G) = coefficients G ++ (kept x).drop 9216 := by
  rw [kept_eq, draws_plant x G h, keptOf_overwrite _ _ (coefficients_lt G), length_coefficients, kept_eq]
  rw [length_coefficients, ← kept_eq]; omega

theorem matrixOf_plant (x : Stream) (G : KeyMatrix) :
    matrixOf (plant x G) = (matrixOf x).map fun _ => G := by
  by_cases h : (kept x).length < 9216
  · rw [plant, if_pos h, matrixOf, if_pos h]; rfl
  · have hk := kept_plant x G h
    have hl : ¬ (kept (plant x G)).length < 9216 := by
      rw [hk, List.length_append, length_coefficients]; omega
    rw [matrixOf, if_neg hl, matrixOf, if_neg h, Option.map_some, Option.some_inj]
    ext t c u
    rw [Matrix.of_apply, Poly.of_apply, hk, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [length_coefficients]; exact place_lt t c u), getElem?_coefficients]
    simp

/-- The coefficients of a stream's matrix are its first kept draws. -/
theorem coefficients_matrixOf {x : Stream} {G : KeyMatrix} (h : matrixOf x = some G) :
    coefficients G = (kept x).take 9216 := by
  rw [matrixOf] at h
  split_ifs at h with hl
  obtain rfl := Option.some.inj h
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < 9216
  · obtain ⟨t, c, u, rfl⟩ := exists_place i hi
    have h2 : 256 * (2 * t.number + c) + u < (kept x).length := by omega
    rw [getElem?_coefficients, List.getElem?_take_of_lt hi, Matrix.of_apply, Poly.of_apply,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt]
    exact keptOf_lt (ds := draws x) (by rw [← kept_eq]; exact List.getElem_mem h2)
  · rw [List.getElem?_eq_none (by rw [length_coefficients]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- Exchanges the matrix in the stream with the given one. -/
def exchange (z : Stream × KeyMatrix) : Stream × KeyMatrix := (plant z.1 z.2, (matrixOf z.1).getD z.2)

theorem exchange_involutive : Function.Involutive exchange := by
  rintro ⟨x, G⟩
  simp only [exchange, matrixOf_plant]
  by_cases h : (kept x).length < 9216
  · have : matrixOf x = none := by rw [matrixOf, if_pos h]
    simp [this, plant, h]
  · obtain ⟨G₀, h0⟩ : ∃ G₀, matrixOf x = some G₀ := ⟨_, by rw [matrixOf, if_neg h]⟩
    have hl : ¬ (kept (plant x G)).length < 9216 := by
      rw [kept_plant x G h, List.length_append, length_coefficients]; omega
    simp only [h0, Option.map_some, Option.getD_some, Prod.mk.injEq, and_true]
    apply draws_injective
    rw [draws_plant _ _ hl, draws_plant _ _ h, coefficients_matrixOf h0, kept_eq, ← length_coefficients G]
    exact overwrite_back _ _ (coefficients_lt G) (by rw [length_coefficients, ← kept_eq]; omega)

/-! ## The uniform distribution -/

theorem uniform_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) (by
    intro a ha; rw [if_neg]; rintro rfl; simp at ha)]
  simp [Fintype.card_congr e]

theorem uniform_map_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  classical
  ext a
  have hb : (Fintype.card β : ENNReal) ≠ 0 := by simp
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_left_comm, ENNReal.mul_inv_cancel hb (by simp), mul_one]

theorem planting : Planting := by
  refine ⟨matrixOf_plant, ?_⟩
  have : (fun z : Stream × KeyMatrix => plant z.1 z.2) = Prod.fst ∘ exchange_involutive.toPerm := by
    funext z; rw [Function.comp_apply, Function.Involutive.coe_toPerm, exchange]
  rw [this, ← PMF.map_comp, uniform_map_equiv, uniform_map_fst]

end Digest
