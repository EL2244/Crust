import NistP.Protocol.BatchRelations
import NistP.Protocol.BatchRepeated
import NistP.Protocol.UndecidedProb
import NistP.Protocol.SchnorrSeeds
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# How often a batch of honest signatures is inconclusive

For the hand-written model of `NistP.Protocol.BatchApi` over routines that meet `Routines.Decisive`. A true batch is left
inconclusive only if one of a list of relations holds between keys, nonce points and `G`; no list is given for false batches. The
list is fixed by the factors, the weights and the owners of the keys. For independent uniform keys and nonces each
relation holds with probability at most `1 / (n - 1)`. Most of the list comes from the middle of Horner's rule, where the
coefficient of `G`, which depends on keys and nonces, is counted over all its values, of the order of `√n`. For two or more
signatures this is avoided (`_two`): for each `s` there are at most `4 N` relations of Horner's rule over `N` columns, each leaves
out the nonce of signature 0 or of signature 1, and that nonce spreads `s` over `n - 1` values, at the cost of a factor 2.

`batchCount` is `45,606 m + 3 · 2^197` on P-384 and `62,908 m + 2^264` on P-521; `batchCountTwo` is `45,606 m + 3,120` and
`62,908 m + 4,168`. The weight `w_j` is `(z_j | 1) 2^(130 (j mod q))`.

The routines that are shown decisive are those of the portable method, and sums and tables in vector lanes
(`NistP.Protocol.BatchDecides`). No code is tied to these models here.
Points are decoded as the specification does, and inverses are right; where a proposed root or inverse fails its check, the method takes it
again exactly (read from the design, not proved here). The scheme derives a nonce from key, context and message, so a
message that is signed twice under one key and context has the same `R`, as has a signature that is given twice. This can
leave a batch inconclusive for certain (`NistP.Protocol.BatchRepeated`), as chosen inputs can.
-/
namespace NistP.Vartime
open Finset Api Curve
open scoped BigOperators
variable {C : Curve} {m u : ℕ}

theorem lane_encodeAll {P : Fin m → C.Point} (h : ∀ j, P j ≠ 0) (j : Fin m) :
    lane (C.bytes + 1) j (encodeAll P) = C.encodeC (P j) :=
  (lane_flatten _ (by simpa using fun j => length_encodeC (h j)) (by simp)).trans (by simp)

private theorem labelled (hm : 1 ≤ m) (κ : Fin m → Fin u) (e z : Bytes) :
    ∃ (b : ℕ → Fin u ⊕ Fin m → C.S) (S : Finset ((Fin u ⊕ Fin m → C.S) × C.S)), #S ≤ u ^ 2 +
      m * (2 * groupSize C.toParams * 3 ^ 8 + (groupSize C.toParams + 1) * (4 * columns C.toParams)) ∧ 0 ∉ S ∧
      (∀ i (j : Fin m), j % groupSize C.toParams ≠ i / 130 → b i (.inr j) = 0) ∧
      ∀ (K : Fin u → C.Point) (R : Fin m → C.Point), (∀ i, K i ≠ 0) → (∀ j, R j ≠ 0) → ∀ s, C.scalar s • C.G =
          ∑ j : Fin m, (C.scalar (lane C.bytes j e) • K (κ j) + weightOf C.toParams z j • R j) →
        let col := column (Sum.elim K R) (plusSignMod (columns C.toParams) C.n (beNat s % C.n)) b
        Meets (Sum.elim K R) S ∨ columnsValue 1 (columns C.toParams) col = 0 ∧ (HornerOrdinary (columns C.toParams) col →
          RunOrdinary C s m e (encodeAll fun j => K (κ j)) z (encodeAll R)) := by
  classical
  let fin : ℕ → Fin m := fun j => if h : j < m then ⟨j, h⟩ else ⟨0, hm⟩
  have hf (j) (h : j < m) : fin j = ⟨j, h⟩ := dite_eq_left h
  obtain ⟨b, S, c₁, n₁, z₁, h₁⟩ := calls_rels (C := C) (X := Fin u ⊕ Fin m) hm e z (fun j => .inl (κ (fin j)))
    (fun j => .inr (fin j)) fun i hi j hj h => by simpa [hf, hi, hj] using h
  let D : Finset ((Fin u ⊕ Fin m → C.S) × C.S) := ((univ : Finset (Fin u × Fin u)).image fun y =>
    (Pi.single (.inl y.1) 1 - Pi.single (.inl y.2) 1, 0)).erase 0
  refine ⟨b, D ∪ S, (card_union_le _ _).trans (add_le_add (card_erase_le.trans (card_image_le.trans (by simp [sq]))) c₁),
    by simp [n₁, D], fun i j hj => z₁ i _ (fun _ _ => nofun) fun k hk e => ?_, fun K R hK hR s hs => ?_⟩
  · rw [hf k hk, Sum.inr.injEq] at e
    subst e
    exact hj
  by_cases hinj : ∀ i j, K i = K j → i = j
  · have hA (j) (h : j < m) := lane_encodeAll (P := fun j => K (κ j)) (fun _ => hK _) ⟨j, h⟩
    have hB (j) (h : j < m) := lane_encodeAll hR ⟨j, h⟩
    refine (h₁ _ (by rintro (i | j); exacts [hK i, hR j]) (fun i _ j _ h => congrArg _ (hinj _ _ h)) _ _
      (fun j h => by rw [hf j h]; exact hA j h) (fun j h => by rw [hf j h]; exact hB j h) s ?_).imp_left
        (·.mono subset_union_right)
    rw [hs, sum_range]
    exact sum_congr rfl fun j _ => by
      rw [termC, hA j j.2, hB j j.2, (pointC_encodeC (hK _)).1, (pointC_encodeC (hR _)).1, weightOf]
  · simp only [not_forall] at hinj
    obtain ⟨i, j, h, hij⟩ := hinj
    refine .inl ⟨_, mem_union_left _ (mem_erase.2 ⟨fun h0 => ?_, mem_image.2 ⟨(i, j), mem_univ _, rfl⟩⟩), ?_⟩
    · simpa [hij] using congrFun (congrArg Prod.fst h0) (.inl i)
    · simp only [map_sub, comb_single, Sum.elim_inl, h]; module

private theorem meets_iff {K : Fin u → C.Point} {R : Fin m → C.Point} {S : Finset ((Fin u ⊕ Fin m → C.S) × C.S)} :
    Meets (Sum.elim K R) S ↔ ∃ r ∈ S, ∑ i, r.1 (.inl i) • K i + ∑ j, r.1 (.inr j) • R j + r.2 • C.G = 0 := by
  simp only [Meets, comb_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- STATUS: For `m ≥ 1` signatures under the keys `K (κ j)` of `u` users and any strings `e` of factors and `z` for the weights `w_j`
there is a list of at most `u^2 + batchCount` relations, none of them trivial, that serves all finite keys and points `R j` and
all `s` with `s G = Σ (e_j K (κ j) + w_j R j)`: if a sum of some points of one table with signs vanishes, or a round or a step of
Horner's rule adds equal or opposite points, then one of the relations holds between the keys, the `R j` and `G`. -/
theorem ordinary_relations (hm : 1 ≤ m) (κ : Fin m → Fin u) (e z : Bytes) :
    ∃ S : Finset ((Fin u ⊕ Fin m → C.S) × C.S), #S ≤ u ^ 2 + batchCount C.toParams m ∧ 0 ∉ S ∧
      ∀ (K : Fin u → C.Point) (R : Fin m → C.Point), (∀ i, K i ≠ 0) → (∀ j, R j ≠ 0) → ∀ s, C.scalar s • C.G =
          ∑ j : Fin m, (C.scalar (lane C.bytes j e) • K (κ j) + weightOf C.toParams z j • R j) →
        ¬ RunOrdinary C s m e (encodeAll fun j => K (κ j)) z (encodeAll R) →
        ∃ r ∈ S, ∑ i, r.1 (.inl i) • K i + ∑ j, r.1 (.inr j) • R j + r.2 • C.G = 0 := by
  classical
  obtain ⟨b, S, c₁, n₁, -, h₁⟩ := labelled (C := C) hm κ e z
  obtain ⟨S', c₂, n₂, h₂⟩ := horner_rels b
  refine ⟨S ∪ S', (card_union_le _ _).trans ((add_le_add c₁ c₂).trans_eq (add_assoc ..)), by simp [n₁, n₂],
    fun K R hK hR s hs hne => meets_iff.1 ?_⟩
  rcases h₁ K R hK hR s hs with h | ⟨hv, h⟩
  · exact h.mono subset_union_left
  · exact ((h₂ _ _ hv).resolve_left (mt h hne)).mono subset_union_right

private theorem ok_of_ordinary {o : Routines C} (ho : o.Decisive) (hm : 1 ≤ m) {K R : Fin m → C.Point}
    (hK : ∀ j, K j ≠ 0) (hR : ∀ j, R j ≠ 0) {s e z : Bytes} (hs : C.scalar s • C.G =
      ∑ j : Fin m, (C.scalar (lane C.bytes j e) • K j + weightOf C.toParams z j • R j))
    (hx : RunOrdinary C s m e (encodeAll K) z (encodeAll R)) (room : ℕ → ℕ → Aff C) :
    batchRun o room s m e (encodeAll K) z (encodeAll R) = .ok := by
  have hA (j) (h : j < m) := lane_encodeAll hK ⟨j, h⟩
  have hB (j) (h : j < m) := lane_encodeAll hR ⟨j, h⟩
  have dec (j) (hj : j < m) : Decodes C (encodeAll K) (encodeAll R) j :=
    ⟨hA j hj ▸ (pointC_encodeC (hK _)).2, hB j hj ▸ (pointC_encodeC (hR _)).2⟩
  refine (batchRun_spec o room s hm _ _ _ _ (batchRun_of_ordinary ho hm dec hx room)).2 ⟨dec, ?_⟩
  rw [hs, sum_range]
  exact sum_congr rfl fun j _ => by
    rw [termC, hA j j.2, hB j j.2, (pointC_encodeC (hK _)).1, (pointC_encodeC (hR _)).1, weightOf]

/-- STATUS: For the batches of `ordinary_relations` there is a list of the same size for the model: over all routines that meet
`Routines.Decisive`, the run of the three models either returns OK, or one of the relations holds. -/
theorem batchRun_relations (hm : 1 ≤ m) (κ : Fin m → Fin u) (e z : Bytes) :
    ∃ S : Finset ((Fin u ⊕ Fin m → C.S) × C.S), #S ≤ u ^ 2 + batchCount C.toParams m ∧ 0 ∉ S ∧
      ∀ o : Routines C, o.Decisive → ∀ (K : Fin u → C.Point) (R : Fin m → C.Point), (∀ i, K i ≠ 0) → (∀ j, R j ≠ 0) →
        ∀ s room, C.scalar s • C.G =
          ∑ j : Fin m, (C.scalar (lane C.bytes j e) • K (κ j) + weightOf C.toParams z j • R j) →
        batchRun o room s m e (encodeAll fun j => K (κ j)) z (encodeAll R) ≠ .ok →
        ∃ r ∈ S, ∑ i, r.1 (.inl i) • K i + ∑ j, r.1 (.inr j) • R j + r.2 • C.G = 0 := by
  obtain ⟨S, c₁, n₁, h⟩ := ordinary_relations (C := C) hm κ e z
  exact ⟨S, c₁, n₁, fun o ho K R hK hR s room hs hne =>
    h K R hK hR s hs fun hx => hne (ok_of_ordinary ho hm (fun _ => hK _) hR hs hx room)⟩

theorem pr_relations (S : Finset ((Fin u ⊕ Fin m → C.S) × C.S)) (h : 0 ∉ S) :
    pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => ∃ r ∈ S, ∑ i, r.1 (.inl i) • (x.1 i : C.S) • C.G +
      ∑ j, r.1 (.inr j) • (x.2 j : C.S) • C.G + r.2 • C.G = 0) ≤ #S / (C.n - 1) := by
  rw [← pr_equiv (Equiv.sumArrowEquivProdArrow _ _ _)]
  refine le_trans (pr_mono fun x ⟨r, hr, e⟩ => ⟨r, hr, ?_⟩) (pr_linear_any S h)
  simp only [smul_smul, ← sum_smul, ← add_smul] at e
  rw [Fintype.sum_sum_type]
  exact ((smul_eq_zero_iff _ _).1 e).resolve_right C.G_ne_zero

theorem unit_smul_ne (a : (C.S)ˣ) : (a : C.S) • C.G ≠ 0 := smul_ne_zero a.ne_zero C.G_ne_zero

theorem scalar_beBytes (k : C.S) : C.scalar (beBytes C.bytes k.val) = k := by
  rw [scalar, beNat_beBytes (val_lt_bytes_S k), ZMod.natCast_zmod_val]

private theorem honest_equation (κ : Fin m → Fin u) (c : Fin m → C.S) (z : Bytes)
    (x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ)) : let w := fun j : Fin m => (weightOf C.toParams z j : C.S)
    C.scalar (beBytes C.bytes (∑ j, w j * (x.2 j + c j * x.1 (κ j))).val) • C.G =
      ∑ j : Fin m, (C.scalar (lane C.bytes j (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten) •
        (x.1 (κ j) : C.S) • C.G + weightOf C.toParams z j • (x.2 j : C.S) • C.G) := by
  intro w
  rw [scalar_beBytes, sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [lane_flatten _ (by simp) (by simp), List.getElem_ofFn, scalar_beBytes, ← natCast_smul]
  simp only [w]; module

/-- STATUS: Let numbers `c_j` and a string `z` for the weights `w_j` be fixed, and then let keys `a_i` of `u` users and nonces `r_j` be
drawn independently and uniformly among the non-zero scalars. For the `m ≥ 1` pairs `(r_j G, s_j = r_j + c_j a_κ(j))`,
`s = Σ w_j s_j` and `e_j = w_j c_j`, the probability is at most `(u^2 + batchCount) / (n - 1)` that a sum of some points of one table
with signs vanishes, or a round or a step of Horner's rule adds equal or opposite points. -/
theorem ordinary_honest (hm : 1 ≤ m) (κ : Fin m → Fin u) (c : Fin m → C.S) (z : Bytes) :
    let w := fun j : Fin m => (weightOf C.toParams z j : C.S)
    pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) =>
      ¬ RunOrdinary C (beBytes C.bytes (∑ j, w j * (x.2 j + c j * x.1 (κ j))).val) m
        (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten (encodeAll fun j => (x.1 (κ j) : C.S) • C.G) z
        (encodeAll fun j => (x.2 j : C.S) • C.G)) ≤ (u ^ 2 + batchCount C.toParams m : ℕ) / (C.n - 1) := by
  intro w
  obtain ⟨S, c₁, n₁, h⟩ := ordinary_relations (C := C) hm κ
    (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten z
  exact (pr_mono fun x hx => h (fun i => (x.1 i : C.S) • C.G) _ (fun _ => unit_smul_ne _)
    (fun _ => unit_smul_ne _) _ (honest_equation κ c z x) hx).trans ((pr_relations S n₁).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.2 c₁) n_sub_one_pos.le))

/-- Lists of relations that depend on a number which one of the scalars determines, and leave this scalar out. -/
private theorem pr_pivot {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι) {σ : (ι → (C.S)ˣ) → C.S}
    (hσ : ∀ y a b, σ (Function.update y p a) = σ (Function.update y p b) → a = b)
    {T : C.S → Finset ((ι → C.S) × C.S)} {N : ℕ} (hT : ∀ s, #(T s) ≤ N ∧ 0 ∉ T s ∧ ∀ r ∈ T s, r.1 p = 0) :
    pr (fun y : ι → (C.S)ˣ => ∃ r ∈ T (σ y), ∑ i, r.1 i * y i + r.2 = 0) ≤ 2 * N / (C.n - 1) := by
  have hp := n_sub_one_pos (C := C)
  have h2 : (2 : ℝ) < C.n := by exact_mod_cast C.two_lt_n
  rw [pr, ByteGame.expect_update p, expect_comm]
  refine (expect_le_expect (g := fun y => 2 * pr fun s => ∃ r ∈ T s, ∑ i, r.1 i * y i + r.2 = 0) fun y _ => ?_).trans ?_
  · refine le_trans (pr_le_of_injOn (q := fun s => ∃ r ∈ T s, ∑ i, r.1 i * y i + r.2 = 0)
      (fun a => σ (Function.update y p a)) ?_ fun a b _ _ => hσ y a b) (mul_le_mul_of_nonneg_right ?_ (pr_nonneg _))
    · rintro a ⟨r, hr, e⟩
      refine ⟨r, hr, ?_⟩
      rw [← e]
      refine congrArg (· + r.2) (sum_congr rfl fun i _ => ?_)
      by_cases h : i = p
      · rw [h, (hT _).2.2 r hr, zero_mul, zero_mul]
      · rw [Function.update_of_ne h]
    · rw [card_units, ZMod.card, div_le_iff₀ hp]; linarith
  · rw [← mul_expect, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((expect_comm ..).trans_le (expect_le univ_nonempty fun s _ => ?_)) two_pos.le
    exact (pr_linear_any _ (hT s).2.1).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (hT s).1) hp.le)

private theorem weightOf_ne (z : Bytes) {j : ℕ} (hj : j < 2) : (weightOf C.toParams z j : C.S) ≠ 0 := by
  have hb := C.bits_large
  have h1 : beNat (lane 16 j z) ||| 1 < 2 ^ 128 := Nat.or_lt_two_pow ((beNat_lt _).trans_le
    ((Nat.pow_le_pow_right (by decide) (List.length_take_le 16 _)).trans (by decide))) (by decide)
  have h2 : (beNat (lane 16 j z) ||| 1) % 2 = 1 := by simp [Nat.or_mod_two_eq_one]
  rw [weightOf, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_ne_zero ((natCast_S_ne_zero_iff (h1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans_lt
    C.n_lower))).2 (by omega)) (pow_ne_zero _ C.two_ne_zero_S)

/-- STATUS: In the experiment of `ordinary_honest` with `m ≥ 2` pairs, on a curve of at most 1024 bits, the probability of the
same event is at most `(u^2 + batchCountTwo) / (n - 1)`. -/
theorem ordinary_honest_two (hb : C.bits ≤ 1024) (hm : 2 ≤ m) (κ : Fin m → Fin u) (c : Fin m → C.S) (z : Bytes) :
    let w := fun j : Fin m => (weightOf C.toParams z j : C.S)
    pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) =>
      ¬ RunOrdinary C (beBytes C.bytes (∑ j, w j * (x.2 j + c j * x.1 (κ j))).val) m
        (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten (encodeAll fun j => (x.1 (κ j) : C.S) • C.G) z
        (encodeAll fun j => (x.2 j : C.S) • C.G)) ≤ (u ^ 2 + batchCountTwo C.toParams m : ℕ) / (C.n - 1) := by
  intro w
  have hq : 2 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  obtain ⟨b, S, c₁, n₁, z₁, h₁⟩ := labelled (C := C) (by omega) κ
    (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten z
  choose S₁ S₂ k₁ k₂ h₂ using fun s : C.S =>
    horner_rels_at b (plusSignMod (columns C.toParams) C.n (beNat (beBytes C.bytes s.val) % C.n))
      (N := columns C.toParams) (h := 130) (by have := C.bits_large; simp only [columns, groupSize]; omega)
  have pivot (p : Fin m) (hp : (p : ℕ) < 2) {T : C.S → Finset ((Fin u ⊕ Fin m → C.S) × C.S)}
      (hT : ∀ s, #(T s) ≤ 2 * columns C.toParams ∧ 0 ∉ T s ∧ ∀ r ∈ T s, r.1 (.inr p) = 0) :
      pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => Meets (Sum.elim (fun i => (x.1 i : C.S) • C.G)
        fun j => (x.2 j : C.S) • C.G) (T (∑ j, w j * (x.2 j + c j * x.1 (κ j))))) ≤
        2 * (2 * columns C.toParams : ℕ) / (C.n - 1) := by
    rw [← pr_equiv (Equiv.sumArrowEquivProdArrow _ _ _)]
    refine le_trans (pr_mono fun y hy => ?_) (pr_pivot (.inr p)
      (σ := fun y : Fin u ⊕ Fin m → (C.S)ˣ => ∑ j, w j * (y (.inr j) + c j * y (.inl (κ j)))) (fun y a a' e => ?_) hT)
    · obtain ⟨r, hr, e⟩ := meets_iff.1 hy
      refine ⟨r, hr, ?_⟩
      simp only [smul_smul, ← sum_smul, ← add_smul] at e
      rw [Fintype.sum_sum_type]
      exact ((smul_eq_zero_iff _ _).1 e).resolve_right C.G_ne_zero
    · have split (a : (C.S)ˣ) : ∑ j, w j * ((Function.update y (.inr p) a (.inr j) : C.S) +
          c j * Function.update y (.inr p) a (.inl (κ j))) = w p * (a + c p * y (.inl (κ p))) +
          ∑ j ∈ univ.erase p, w j * (y (.inr j) + c j * y (.inl (κ j))) := by
        rw [← add_sum_erase _ _ (mem_univ p), Function.update_self, Function.update_of_ne Sum.inl_ne_inr]
        refine congrArg _ (sum_congr rfl fun j hj => ?_)
        rw [Function.update_of_ne Sum.inl_ne_inr, Function.update_of_ne (by simpa using ne_of_mem_erase hj)]
      simp only [split] at e
      exact Units.ext (add_right_cancel (mul_left_cancel₀ (weightOf_ne z hp) (add_right_cancel e)))
  have a₁ := pivot ⟨1, hm⟩ one_lt_two fun s => ⟨(k₁ s).1, (k₁ s).2.1, (k₁ s).2.2 _ fun i hi =>
    z₁ i _ (by simp only [Nat.mod_eq_of_lt hq]; omega)⟩
  have a₂ := pivot ⟨0, by omega⟩ two_pos fun s => ⟨(k₂ s).1, (k₂ s).2.1, (k₂ s).2.2 _ fun i hi =>
    z₁ i _ (by simp only [Nat.zero_mod]; omega)⟩
  have a₀ := (pr_relations S n₁).trans (div_le_div_of_nonneg_right (Nat.cast_le.2 c₁) n_sub_one_pos.le)
  refine le_trans (pr_mono fun x hx => ?_) (((ByteGame.pr_or_le _ _).trans (add_le_add a₀
    ((ByteGame.pr_or_le _ _).trans (add_le_add a₁ a₂)))).trans_eq (by simp only [batchCountTwo]; push_cast; ring))
  rcases h₁ (fun i => (x.1 i : C.S) • C.G) _ (fun _ => unit_smul_ne _) (fun _ => unit_smul_ne _) _
    (honest_equation κ c z x) with h | ⟨hv, h⟩
  · exact .inl (meets_iff.1 h)
  · exact .inr ((h₂ _ _ hv).resolve_left (mt h hx))

/-- STATUS: In the experiment of `ordinary_honest`, given routines that meet `Routines.Decisive`, the run of the three models
returns anything but OK, for some content of the memory for tables, with probability at most `(u^2 + batchCount) / (n - 1)`, and for `m ≥ 2` on
a curve of at most 1024 bits at most `(u^2 + batchCountTwo) / (n - 1)`. -/
theorem batchRun_honest {o : Routines C} (ho : o.Decisive) (hm : 1 ≤ m) (κ : Fin m → Fin u) (c : Fin m → C.S)
    (z : Bytes) :
    let w := fun j : Fin m => (weightOf C.toParams z j : C.S)
    let ε := pr fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => ∃ room,
      batchRun o room (beBytes C.bytes (∑ j, w j * (x.2 j + c j * x.1 (κ j))).val) m
        (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten (encodeAll fun j => (x.1 (κ j) : C.S) • C.G) z
        (encodeAll fun j => (x.2 j : C.S) • C.G) ≠ .ok
    ε ≤ (u ^ 2 + batchCount C.toParams m : ℕ) / (C.n - 1) ∧
      (C.bits ≤ 1024 → 2 ≤ m → ε ≤ (u ^ 2 + batchCountTwo C.toParams m : ℕ) / (C.n - 1)) := by
  intro w ε
  have := pr_mono (p := fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => ∃ room, batchRun o room _ m _ _ z _ ≠ .ok)
    fun x ⟨room, hx⟩ => mt (fun h => ok_of_ordinary ho hm (fun _ => unit_smul_ne _) (fun _ => unit_smul_ne _)
      (honest_equation κ c z x) h room) hx
  exact ⟨this.trans (ordinary_honest hm κ c z), fun hb h => this.trans (ordinary_honest_two hb h κ c z)⟩

private theorem count_le {f : ℕ → ℕ} (hf : Monotone f) {m u M k : ℕ} (hm : m ≤ M) (hu : u ≤ M) {n : ℕ} (hn : 1 < n)
    (h : (M ^ 2 + (M ^ 2 + f M)) * 2 ^ k ≤ n - 1) : ((m ^ 2 + (u ^ 2 + f m) : ℕ) : ℝ) / (n - 1) ≤ 1 / 2 ^ k := by
  have h1 : (0 : ℝ) < n - 1 := by have : (1 : ℝ) < n := by exact_mod_cast hn
                                  linarith
  rw [div_le_div_iff₀ h1 (by positivity), one_mul, show (n : ℝ) - 1 = (n - 1 : ℕ) by rw [Nat.cast_sub hn.le, Nat.cast_one]]
  have : m ^ 2 + (u ^ 2 + f m) ≤ M ^ 2 + (M ^ 2 + f M) := by have := hf hm; gcongr
  exact_mod_cast (Nat.mul_le_mul_right _ this).trans h

private theorem count_mono (c : Params) : Monotone (batchCount c) ∧ Monotone (batchCountTwo c) :=
  ⟨fun _ _ _ => by simp only [batchCount]; gcongr, fun _ _ _ => by simp only [batchCountTwo]; gcongr⟩

/-- STATUS: For up to `2^64` signatures and users, `(m^2 + u^2 + batchCount) / (n - 1)` is at most `2^-185` on P-384 and `2^-256` on
P-521. -/
theorem batch_numbers (hm : m ≤ 2 ^ 64) (hu : u ≤ 2 ^ 64) :
    ((m ^ 2 + (u ^ 2 + batchCount params384 m) : ℕ) : ℝ) / (P384.n - 1) ≤ 1 / 2 ^ 185 ∧
    ((m ^ 2 + (u ^ 2 + batchCount params521 m) : ℕ) : ℝ) / (P521.n - 1) ≤ 1 / 2 ^ 256 :=
  ⟨count_le (count_mono _).1 hm hu P384.n_prime.one_lt (by decide +kernel),
    count_le (count_mono _).1 hm hu P521.n_prime.one_lt (by decide +kernel)⟩

/-- STATUS: For up to `2^16` signatures and users, `(m^2 + u^2 + batchCountTwo) / (n - 1)` is at most `2^-350` on P-384 and `2^-487`
on P-521; for up to `2^64`, at most `2^-254` and `2^-391`. -/
theorem batch_numbers_two :
    let ε := fun c : Params => ((m ^ 2 + (u ^ 2 + batchCountTwo c m) : ℕ) : ℝ) / (c.n - 1)
    (m ≤ 2 ^ 16 → u ≤ 2 ^ 16 → ε params384 ≤ 1 / 2 ^ 350 ∧ ε params521 ≤ 1 / 2 ^ 487) ∧
      (m ≤ 2 ^ 64 → u ≤ 2 ^ 64 → ε params384 ≤ 1 / 2 ^ 254 ∧ ε params521 ≤ 1 / 2 ^ 391) :=
  ⟨fun hm hu => ⟨count_le (count_mono _).2 hm hu P384.n_prime.one_lt (by decide +kernel),
      count_le (count_mono _).2 hm hu P521.n_prime.one_lt (by decide +kernel)⟩,
    fun hm hu => ⟨count_le (count_mono _).2 hm hu P384.n_prime.one_lt (by decide +kernel),
      count_le (count_mono _).2 hm hu P521.n_prime.one_lt (by decide +kernel)⟩⟩

/-- The premises can be met: by the routines of the portable design, and by sums and tables in eight lanes with Horner's rule
of the portable design. -/
example : (plainRoutines (C := P384) (·⁻¹) fun _ _ => rfl).Decisive ∧
    (laneRoutines (C := P521) (k := 3) le_rfl (·⁻¹) (fun _ _ => rfl) (plainRoutines (·⁻¹) fun _ _ => rfl)).Decisive :=
  ⟨plainRoutines_decisive .., laneRoutines_decisive _ _ _ (plainRoutines_decisive ..)⟩

example : batchCount params384 64 = 64 * 45606 + 3 * 2 ^ 197 ∧ batchCount params521 64 = 64 * 62908 + 2 ^ 264 ∧
    batchCountTwo params384 64 = 64 * 45606 + 3120 ∧ batchCountTwo params521 64 = 64 * 62908 + 4168 := by
  decide +kernel

end NistP.Vartime

namespace NistP.Curve.Schnorr
open Finset Api Vartime Exec.Schnorr ByteGame
open scoped BigOperators
variable {C : Curve} {S : Suite} {m u : ℕ}

/-- STATUS: The model of the batch verifier goes one by one for short or empty lists, refuses a list with some `s ≥ n`, and
otherwise gives the verdict of the columns, going one by one where they are inconclusive. -/
theorem verifyByColumns_eq (o : Routines C) (room : ℕ → ℕ → Aff C) (least : ℕ) (rnd ctx : Bytes) (items : List Item) :
    verifyByColumns S o room least rnd ctx items =
      let single := items.all fun i => verify C.toParams S i.pk ctx i.m i.sig
      if items.length < least ∨ items.length = 0 then single
      else if items.all fun i => beNat (i.sig.drop (C.bytes + 1)) < C.n then
        match columnsStatus S o room rnd ctx items with
        | .ok => true
        | .invalid => false
        | .infinity => single
      else false := rfl

private theorem columnsStatus_ofFn (o : Routines C) (room : ℕ → ℕ → Aff C) (rnd ctx : Bytes) (item : Fin m → Item) :
    columnsStatus S o room rnd ctx (List.ofFn item) =
      let c := fun i : Item => challenge C.toParams S (i.sig.take (C.bytes + 1)) i.pk ctx i.m
      let z := Exec.Schnorr.hash S 3 [] (rnd ++ beBytes 8 m ++
        (List.ofFn fun j => (item j).pk ++ (item j).sig ++ beBytes C.bytes (c (item j))).flatten) (16 * m)
      let w := fun j : Fin m => weight S j (beNat (lane 16 j z))
      batchRun o room (beBytes C.bytes ((∑ j, w j * beNat ((item j).sig.drop (C.bytes + 1))) % C.n)) m
        (List.ofFn fun j => beBytes C.bytes (w j * c (item j) % C.n)).flatten (List.ofFn fun j => (item j).pk).flatten z
        (List.ofFn fun j => (item j).sig.take (C.bytes + 1)).flatten := by
  generalize hl : List.ofFn item = l
  obtain rfl : l.length = m := by rw [← hl, List.length_ofFn]
  obtain rfl : item = l.get := List.ofFn_injective (hl.trans (List.ofFn_get l).symm)
  have e {α : Type} (f : Item → α) : (List.ofFn fun j => f (l.get j)) = l.map f := by
    rw [List.ofFn_comp' l.get f, List.ofFn_get]
  simp only [columnsStatus, List.flatMap_def, ← e]
  rfl

/-- The values of a uniform function at distinct points, and at one more point that may depend on them, are
independent. -/
private theorem expect_fresh {D V I : Type} [Fintype D] [DecidableEq D] [Fintype V] [Nonempty V] [Fintype I]
    [DecidableEq I] {ι : I → D} (hι : ι.Injective) {ω : (I → V) → D} (hω : ∀ N i, ι i ≠ ω N)
    (f : (I → V) → V → ℝ) : 𝔼 O : D → V, f (O ∘ ι) (O (ω (O ∘ ι))) = 𝔼 N, 𝔼 v, f N v := by
  rw [expect_extend hι fun O N => f N (O (ω N)), expect_comm]
  refine expect_congr rfl fun N _ => ?_
  rw [← expect_apply_coord (ω N) (f N)]
  exact expect_congr rfl fun O _ => by rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hω N i hi]

private theorem columnsStatus_le {o : Routines C} (hS : ∀ i, S.shift i = 130 * (i % groupSize C.toParams))
    (κ : Fin m → Fin u) (rnd : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Bytes)
    (ctx : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Ctx) (msg : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Fin m → Bytes)
    {B : ℕ} (len : ℕ) (hB : ∀ x j, S.label.length + 258 + (2 * C.bytes + 2) + (msg x j).length ≤ B)
    (hB' : ∀ x, S.label.length + 11 + (rnd x).length + m * (4 * C.bytes + 2) ≤ B) {K : ℕ}
    (H : ∀ (c : Fin m → C.S) z, let w := fun j : Fin m => (weightOf C.toParams z j : C.S)
      pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => ∃ room,
        batchRun o room (beBytes C.bytes (∑ j, w j * (x.2 j + c j * x.1 (κ j))).val) m
          (List.ofFn fun j => beBytes C.bytes (w j * c j).val).flatten (encodeAll fun j => (x.1 (κ j) : C.S) • C.G) z
          (encodeAll fun j => (x.2 j : C.S) • C.G) ≠ .ok) ≤ K / (C.n - 1)) :
    pr (fun x : ((Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ)) × (Short B → Fin (256 ^ len)) => ∃ room,
      columnsStatus (oracleSuite S x.2) o room (rnd x.1) (ctx x.1) (List.ofFn fun j =>
        honestItem (C := C) (oracleSuite S x.2) (x.1.1 (κ j)) (x.1.2 j) (ctx x.1) (msg x.1 j)) ≠ .ok) ≤
      (m ^ 2 + K : ℕ) / (C.n - 1) := by
  classical
  have : Nonempty (Fin (256 ^ len)) := ⟨⟨0, by positivity⟩⟩
  let φ : Fin (256 ^ len) → ℕ := fun h => Exec.Schnorr.scalar C.toParams ((beBytes len h).take (wide C.toParams))
  let z : Fin (256 ^ len) → Bytes := fun v => (beBytes len v).take (16 * m)
  let rel := fun (x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ)) (N : Fin m → Fin (256 ^ len)) v =>
    let w := fun j : Fin m => (weightOf C.toParams (z v) j : C.S)
    ∃ room, batchRun o room (beBytes C.bytes (∑ j, w j * (x.2 j + φ (N j) * x.1 (κ j))).val) m
      (List.ofFn fun j => beBytes C.bytes (w j * φ (N j)).val).flatten (encodeAll fun j => (x.1 (κ j) : C.S) • C.G) (z v)
      (encodeAll fun j => (x.2 j : C.S) • C.G) ≠ .ok
  let D : Finset ((Fin u ⊕ Fin m → C.S) × C.S) := ((univ : Finset (Fin m × Fin m)).image fun y =>
    (Pi.single (.inr y.1) 1 - Pi.single (.inr y.2) 1, 0)).erase 0
  have twice : pr (fun x : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) => ¬ x.2.Injective) ≤ (m ^ 2 : ℕ) / (C.n - 1) := by
    refine (pr_mono fun x hx => ?_).trans ((pr_relations D (notMem_erase _ _)).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.2 (card_erase_le.trans (card_image_le.trans (by simp [sq])))) n_sub_one_pos.le))
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, h, hij⟩ := hx
    refine ⟨_, mem_erase.2 ⟨fun h0 => ?_, mem_image.2 ⟨(i, j), mem_univ _, rfl⟩⟩, ?_⟩
    · simpa [hij] using congrFun (congrArg Prod.fst h0) (.inr i)
    · have := comb_apply (Sum.elim (fun i => (x.1 i : C.S) • C.G) fun j => (x.2 j : C.S) • C.G)
        (Pi.single (.inr i) 1 - Pi.single (.inr j) 1)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_sub, comb_single, h] at this
      simp only [← this]; module
  rw [pr_prod, Nat.cast_add, add_div]
  refine le_trans (expect_le_expect (g := fun x => ind (¬ x.2.Injective) + 𝔼 N, 𝔼 v, ind (rel x N v)) fun x _ => ?_) ?_
  swap
  · rw [expect_add_distrib, expect_comm]
    refine add_le_add twice (expect_le univ_nonempty fun N _ => ?_)
    rw [expect_comm]
    exact expect_le univ_nonempty fun v _ => H (fun j => φ (N j)) (z v)
  replace hB := hB x
  replace hB' := hB' x
  simp only
  generalize rnd x = rnd at hB' ⊢
  generalize ctx x = ctx
  generalize msg x = msg at hB ⊢
  by_cases hx : x.2.Injective
  swap
  · rw [ind_of hx]
    exact (pr_le_one _).trans (le_add_of_nonneg_right (expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nonneg _))
  let A := fun j => (x.1 (κ j) : C.S) • C.G
  let R := fun j => (x.2 j : C.S) • C.G
  have hA (j) : A j ≠ 0 := unit_smul_ne _
  have hR (j) : R j ≠ 0 := unit_smul_ne _
  let ι : Fin m → Short B := fun j => ⟨hashInput S 2 ctx (C.encodeC (R j) ++ C.encodeC (A j) ++ msg j), by
    have := hB j
    have := ctx.2
    simp [hashInput, length_encodeC (hA j), length_encodeC (hR j)]; omega⟩
  let sig := fun (N : Fin m → Fin (256 ^ len)) j => encodeSig C (R j) (x.2 j + φ (N j) * x.1 (κ j))
  let ω : (Fin m → Fin (256 ^ len)) → Short B := fun N => ⟨hashInput S 3 [] (rnd ++ beBytes 8 m ++
    (List.ofFn fun j => C.encodeC (A j) ++ sig N j ++ beBytes C.bytes (φ (N j))).flatten), by
      have : ((List.ofFn fun j => C.encodeC (A j) ++ sig N j ++ beBytes C.bytes (φ (N j))).flatten).length =
          m * (4 * C.bytes + 2) := by
        rw [List.length_flatten, List.map_ofFn, List.sum_ofFn,
          sum_congr rfl (g := fun _ => 4 * C.bytes + 2) fun j _ => by
            simp [sig, length_encodeC (hA j), length_encodeSig (hR j)]; omega]
        simp
      simp only [hashInput, List.length_cons, List.length_append, this, length_beBytes, List.length_nil]; omega⟩
  rw [ind_of_not (not_not.2 hx), zero_add, ← expect_fresh (ι := ι) (ω := ω) (fun i j h => ?_) fun N i h => ?_]
  · refine expect_le_expect fun O _ => ind_mono fun ⟨room, hne⟩ => ?_
    have hc (j) : challenge C.toParams (oracleSuite S O) (C.encodeC (R j)) (C.encodeC (A j)) ctx (msg j) =
        φ (O (ι j)) := congrArg (Exec.Schnorr.scalar C.toParams) (dite_eq_left (ι j).2)
    have hi (j) : honestItem (C := C) (oracleSuite S O) (x.1 (κ j)) (x.2 j) ctx (msg j) =
        ⟨C.encodeC (A j), msg j, sig (O ∘ ι) j⟩ := by
      simp only [honestItem, chal, sig, Function.comp, ← hc]; rfl
    simp only [hi, columnsStatus_ofFn, sig, take_encodeSig (hR _), drop_encodeSig (hR _), hc] at hne
    have hw (y : Bytes) (j : ℕ) : weight (oracleSuite S O) j (beNat (lane 16 j y)) = weightOf C.toParams y j := by
      rw [weight, weightOf, ← hS]; rfl
    simp only [hw] at hne
    generalize hy : Exec.Schnorr.hash (oracleSuite S O) 3 [] _ _ = y at hne
    obtain rfl : y = z (O (ω (O ∘ ι))) := hy.symm.trans (dite_eq_left (ω (O ∘ ι)).2)
    refine ⟨room, ?_⟩
    simp only [← ZMod.val_natCast, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val] at hne
    exact hne
  · have := (challenge_input_inj (hR i) (hA i) (hR j) (hA j) ctx.2 ctx.2 (congrArg Subtype.val h)).1
    exact hx (Units.ext ((smul_left_inj C.G_ne_zero).1 this))
  · exact absurd (hashInput_inj ctx.2 (by decide) (congrArg Subtype.val h)).1 (by decide)

/-- STATUS: In the random-oracle model, with a uniform table of hash values that covers the strings that are hashed, and shifts
of `130 (i mod q)`: let `m ≥ 1` signatures be made under the keys of `u` users, the owner of each place being fixed beforehand, keys
and nonces being independent and uniform among the non-zero scalars; messages, a context of at most 255 bytes and the bytes
`rnd` may depend on keys and nonces, not on hash values, so not on other signatures. Given routines that meet
`Routines.Decisive`, the columns of the model of the batch verifier answer anything but OK
with probability at most `(m^2 + u^2 + batchCount) / (n - 1)`, and for `m ≥ 2` on a curve of at most 1024 bits at most
`(m^2 + u^2 + batchCountTwo) / (n - 1)`. The scheme derives keys and nonces by the hash, so that a repeated key and
message repeat `R` and can leave the batch inconclusive (`columnsStatus_repeated`); the bounds are not proved for derived keys and nonces. -/
theorem columnsStatus_honest {o : Routines C} (ho : o.Decisive)
    (hS : ∀ i, S.shift i = 130 * (i % groupSize C.toParams)) (hm : 1 ≤ m) (κ : Fin m → Fin u)
    (rnd : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Bytes) (ctx : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Ctx)
    (msg : (Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ) → Fin m → Bytes) {B : ℕ} (len : ℕ)
    (hB : ∀ x j, S.label.length + 258 + (2 * C.bytes + 2) + (msg x j).length ≤ B)
    (hB' : ∀ x, S.label.length + 11 + (rnd x).length + m * (4 * C.bytes + 2) ≤ B) :
    let ε := pr fun x : ((Fin u → (C.S)ˣ) × (Fin m → (C.S)ˣ)) × (Short B → Fin (256 ^ len)) => ∃ room,
      columnsStatus (oracleSuite S x.2) o room (rnd x.1) (ctx x.1) (List.ofFn fun j =>
        honestItem (C := C) (oracleSuite S x.2) (x.1.1 (κ j)) (x.1.2 j) (ctx x.1) (msg x.1 j)) ≠ .ok
    ε ≤ (m ^ 2 + (u ^ 2 + batchCount C.toParams m) : ℕ) / (C.n - 1) ∧
      (C.bits ≤ 1024 → 2 ≤ m → ε ≤ (m ^ 2 + (u ^ 2 + batchCountTwo C.toParams m) : ℕ) / (C.n - 1)) :=
  ⟨columnsStatus_le hS κ rnd ctx msg len hB hB' fun c z => (batchRun_honest ho hm κ c z).1,
    fun hb h => columnsStatus_le hS κ rnd ctx msg len hB hB' fun c z => (batchRun_honest ho hm κ c z).2 hb h⟩

/-- STATUS: (Negative) With the routines of the portable design, a list of more than `q` signatures under non-zero keys and nonces in which
signatures `0` and `q` have the same nonce, as when one signature stands at both slots, is left inconclusive by the columns. -/
theorem columnsStatus_repeated (hm : groupSize C.toParams < m) (a r : Fin m → (C.S)ˣ)
    (h : r ⟨0, by omega⟩ = r ⟨_, hm⟩) (room : ℕ → ℕ → Aff C) (rnd ctx : Bytes) (msg : Fin m → Bytes) :
    columnsStatus S (plainRoutines (·⁻¹) fun _ _ => rfl) room rnd ctx
      (List.ofFn fun j => honestItem (C := C) S (a j) (r j) ctx (msg j)) = .infinity := by
  have hA (j) : (a j : C.S) • C.G ≠ 0 := unit_smul_ne _
  have hR (j) : (r j : C.S) • C.G ≠ 0 := unit_smul_ne _
  simp only [columnsStatus_ofFn, honestItem, take_encodeSig (hR _)]
  refine (batchRun_repeated _ _ (k := 0) (by decide) (plainRoutines (·⁻¹) fun _ _ => rfl) room _ hm _ _
    (fun j hj => ⟨lane_encodeAll hA ⟨j, hj⟩ ▸ (pointC_encodeC (hA _)).2,
      lane_encodeAll hR ⟨j, hj⟩ ▸ (pointC_encodeC (hR _)).2⟩) ?_).1
  exact (lane_encodeAll hR ⟨0, by omega⟩).trans (h ▸ (lane_encodeAll hR ⟨_, hm⟩).symm)

/-- At real sizes: 64 messages of 1000 bytes from 10 users on P-521, hash values of 1024 bytes, the routines of the portable design. -/
example (κ : Fin 64 → Fin 10) (rnd : List.Vector UInt8 32) (ctx : Ctx) (msg : Fin 64 → List.Vector UInt8 1000) :
    pr (fun x : ((Fin 10 → (P521.S)ˣ) × (Fin 64 → (P521.S)ˣ)) × (Short 32768 → Fin (256 ^ 1024)) => ∃ room,
      columnsStatus (oracleSuite suite521 x.2) (plainRoutines (C := P521) (·⁻¹) fun _ _ => rfl) room rnd.1 ctx
        (List.ofFn fun j => honestItem (C := P521) (oracleSuite suite521 x.2) (x.1.1 (κ j)) (x.1.2 j) ctx (msg j).1) ≠
          .ok) ≤ 1 / 2 ^ 487 :=
  ((columnsStatus_honest (plainRoutines_decisive ..) (fun _ => rfl) (by decide) κ (fun _ => rnd.1) (fun _ => ctx)
    (fun _ j => (msg j).1) 1024 (fun _ j => by rw [(msg j).2]; decide +kernel)
    (fun _ => by rw [rnd.2]; decide +kernel)).2 (by decide) (by decide)).trans (batch_numbers_two.1 (by decide) (by decide)).2

/-- The signature of the scheme has the form of such an item. Its nonce is derived, not drawn as in the theorem. -/
example (seed ctx m : Bytes) : ∃ r : C.S, r ≠ 0 ∧ honestItem S (secret C S seed) r ctx m =
    ⟨publicKey C.toParams S seed, m, sign C.toParams S seed (publicKey C.toParams S seed) ctx m⟩ := by
  obtain ⟨r, h0, -, e⟩ := sign_eq (C := C) (S := S) seed (publicKey C.toParams S seed) ctx m
  exact ⟨r, h0, by rw [e, publicKey_eq]; rfl⟩

end NistP.Curve.Schnorr
