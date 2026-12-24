import LowerBounds.Votes.Proof.Linear
/-! # Witness: keys as points of a polynomial, with public offsets

In each view the keys of `T` base nodes fix a polynomial of degree below `T`, and the seed is its value at 0. The public
data is the offset between each node's point and its key, which is zero on the base. A vote is the node's point. This
scheme meets all premises and the bound with equality. As a control, the same votes with no public data still open and
hide the seeds, but a node outside the base cannot compute its vote from its key, and the bound fails. -/
noncomputable section
namespace LowerBounds.Votes.Linear
open Classical Finset LowerBounds.Entropy Polynomial
variable {F : Type} [Field F] [Fintype F] {n V : ℕ} (α : Fin n → F) (s : Finset (Fin n))

/-- The element of key `i` that serves view `v`. -/
def keyAt (i : Fin n) (v : Fin V) : Coins F n V 0 →ₗ[F] F :=
  LinearMap.proj v ∘ₗ LinearMap.proj i ∘ₗ LinearMap.fst F _ _

/-- The polynomial of view `v`, through the keys of the base `s` at the points `α`. -/
def poly (v : Fin V) : Coins F n V 0 →ₗ[F] F[X] := Lagrange.interpolate s α ∘ₗ LinearMap.pi fun i => keyAt i v

/-- The offsets between points and keys. -/
def offsets : Coins F n V 0 →ₗ[F] Fin n → Fin V → F :=
  LinearMap.pi fun i => LinearMap.pi fun v => leval (α i) ∘ₗ poly α s v - keyAt i v

/-- The scheme with public data `P`. -/
def points (P : Coins F n V 0 →ₗ[F] Fin n → Fin V → F) : Scheme F (Fin n → Fin V → F) F n V 0 V :=
  ⟨P, fun v => leval 0 ∘ₗ poly α s v, fun i v => leval (α i) ∘ₗ poly α s v⟩

omit [Fintype F] in
theorem poly_apply (v : Fin V) (u : Coins F n V 0) : poly α s v u = Lagrange.interpolate s α fun i => u.1 i v := rfl

omit [Fintype F] in
theorem offsets_apply (u : Coins F n V 0) (i : Fin n) (v : Fin V) :
    offsets α s u i v = (poly α s v u).eval (α i) - u.1 i v := by
  simp [offsets, keyAt]

variable {α} (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0)

omit [Fintype F] in
theorem points_onlyVotes : (points α s (offsets (V := V) α s)).OnlyVotes := fun i v u u' e => by
  have e1 := congrFun (congrFun (Prod.ext_iff.1 e).1 i) v
  have e2 := congrFun (Prod.ext_iff.1 e).2 v
  simp only [points, offsets_apply] at e1 e2
  simp only [points, LinearMap.comp_apply, leval_apply] at *
  simpa [e2] using e1

include hα in
omit [Fintype F] in
theorem points_opens (P : Coins F n V 0 →ₗ[F] Fin n → Fin V → F) : (points α s P).Opens #s := fun Q v hQ u u' e => by
  have e1 : poly α s v u = poly α s v u' := by
    refine eq_of_degrees_lt_of_eval_index_eq Q hα.injOn ?_ ?_ fun i hi => ?_
    · rw [hQ]; exact Lagrange.degree_interpolate_lt _ hα.injOn
    · rw [hQ]; exact Lagrange.degree_interpolate_lt _ hα.injOn
    · simpa [Scheme.seen, points, hi] using congrFun (congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 i) v
  simp [points, e1]

include hα h0 in
theorem points_fresh (hs : 1 ≤ #s) (P : Coins F n V 0 →ₗ[F] Fin n → Fin V → F) (hP : ∀ u, offsets α s u = 0 → P u = 0) :
    (points α s P).Fresh #s := fun B v hB => by
  let u : Coins F n V 0 := (fun i v' => if v' = v then (Lagrange.nodal B α).eval (α i) else 0, 0)
  have e : ∀ v', poly α s v' u = if v' = v then Lagrange.nodal B α else 0 := fun v' => by
    rw [poly_apply]
    split_ifs with h
    · refine (Lagrange.eq_interpolate_of_eval_eq _ hα.injOn ?_ fun i _ => by simp [u, h]).symm
      rw [Lagrange.degree_nodal, hB]
      exact_mod_cast (by omega : #s - 1 < #s)
    · simp only [u, h, if_false]
      exact map_zero _
  rw [seen_eq]
  refine Hc_linear _ _ u ((quiet_iff _ B v u).2 ⟨hP u ?_, fun v' h => ?_, fun i hi v' _ => ?_⟩) ?_
  · funext i v'
    rw [offsets_apply, e]
    by_cases h : v' = v <;> simp [u, h]
  · simp [points, e, h.ne]
  · by_cases h : v' = v <;> simp [points, e, h, Lagrange.eval_nodal_at_node hi]
  · simpa [points, e] using Lagrange.eval_nodal_not_at_node fun i _ => (h0 i).symm

include hα in
theorem offsets_le : H (uniform (Coins F n V 0)) (offsets α s) ≤ ((n : ℝ) - #s) * V * Real.log (Fintype.card F) := by
  have hd : Det (offsets (V := V) α s) fun u (i : {i // i ∉ s}) => offsets α s u i := fun u u' e => by
    funext i v
    by_cases hi : i ∈ s
    · simp only [offsets_apply, poly_apply, Lagrange.eval_interpolate_at_node _ hα.injOn hi, sub_self]
    · exact congrFun (congrFun e ⟨i, hi⟩) v
  refine ((H_mono (uniform_isProb _) hd).trans (H_le_log_fintype (uniform_isProb _) _)).trans (le_of_eq ?_)
  have hn : #s ≤ n := by simpa using card_le_univ s
  simp [Fintype.card_subtype_compl, Nat.cast_sub hn, mul_assoc]

theorem exists_points (hn : n < Fintype.card F) : ∃ α : Fin n → F, Function.Injective α ∧ ∀ i, α i ≠ 0 := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fˣ) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, Fintype.card_units]; omega)
  exact ⟨fun i => e i, fun i j h => e.injective (Units.ext h), fun i => (e i).ne_zero⟩

/-- **The bound is met.** Over any field with more than `n` elements, for any threshold and any number of views, a scheme
meets the three premises with public data of exactly `(n - T) V` field elements. -/
theorem witness (F : Type) [Field F] [Fintype F] (n T V : ℕ) (hn : n < Fintype.card F) (h1 : 1 ≤ T) (hT : T ≤ n) :
    ∃ S : Scheme F (Fin n → Fin V → F) F n V 0 V, S.OnlyVotes ∧ S.Opens T ∧ S.Fresh T ∧
      H (uniform (Coins F n V 0)) S.pub = ((n : ℝ) - T) * V * Real.log (Fintype.card F) := by
  obtain ⟨α, hα, h0⟩ := exists_points hn
  obtain ⟨s, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := T) (by simpa)
  have a := points_onlyVotes (V := V) (α := α) s
  have b := points_opens s hα (offsets (V := V) α s)
  have c := points_fresh s hα h0 h1 (offsets (V := V) α s) fun _ h => h
  exact ⟨_, a, b, c, le_antisymm (offsets_le s hα) (claim_holds _ _ _ _ _ _ _ _ _ h1 hT a b c)⟩

/-- A field with `2^256` elements exists, so the premises of the count in bytes can be met at 17 of 25. -/
theorem bytes_witness : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ 256 ∧
    ∃ S : Scheme F (Fin 25 → Fin 4000 → F) F 25 4000 0 4000, S.OnlyVotes ∧ S.Opens 17 ∧ S.Fresh 17 := by
  let _ := Fintype.ofFinite (GaloisField 2 256)
  have hq : Fintype.card (GaloisField 2 256) = 2 ^ 256 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 256 (by norm_num)]
  obtain ⟨S, a, b, c, -⟩ := witness (GaloisField 2 256) 25 17 4000 (by rw [hq]; norm_num) (by norm_num) (by norm_num)
  exact ⟨_, inferInstance, inferInstance, hq, S, a, b, c⟩

/-- **Control.** If a vote may read more than the public data and the node's own key, no public data is needed. -/
theorem control_talk (F : Type) [Field F] [Fintype F] (n T V : ℕ) (hn : n < Fintype.card F) (h1 : 1 ≤ T) (hT : T ≤ n) :
    ∃ S : Scheme F (Fin n → Fin V → F) F n V 0 V, S.Opens T ∧ S.Fresh T ∧ H (uniform (Coins F n V 0)) S.pub = 0 := by
  obtain ⟨α, hα, h0⟩ := exists_points hn
  obtain ⟨s, -, rfl⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := T) (by simpa)
  exact ⟨points α s 0, points_opens s hα 0, points_fresh s hα h0 h1 0 fun _ _ => rfl, H_const (uniform_isProb _) 0⟩

end LowerBounds.Votes.Linear
