import PackedAdder.Proof.Pads

/-! # Step (E2): mask pairs and the equations of one gate -/

namespace PackedAdder

open Polynomial Finset Packed

section Rows

variable {F : Type} [Field F]

theorem degree_rowOf {d : ℕ} (c : Fin d → F) : (rowOf c).degree < d := by
  unfold rowOf
  exact degree_sum_fin_lt c

theorem degLt_add {d : ℕ} {p q : F[X]} (hp : p.degree < d) (hq : q.degree < d) :
    (p + q).degree < d := lt_of_le_of_lt (degree_add_le p q) (max_lt hp hq)

theorem degLt_sub {d : ℕ} {p q : F[X]} (hp : p.degree < d) (hq : q.degree < d) :
    (p - q).degree < d := lt_of_le_of_lt (degree_sub_le p q) (max_lt hp hq)

theorem degLt_zero (d : ℕ) : (0 : F[X]).degree < d := by
  rw [degree_zero]
  exact WithBot.bot_lt_coe _

theorem degLt_sum {ι : Type} {d : ℕ} (s : Finset ι) (p : ι → F[X]) (h : ∀ i ∈ s, (p i).degree < d) :
    (∑ i ∈ s, p i).degree < d :=
  sum_induction p (fun q => q.degree < d) (fun _ _ => degLt_add) (degLt_zero d) h

theorem degLt_C_mul {d : ℕ} (a : F) {p : F[X]} (hp : p.degree < d) : (C a * p).degree < d := by
  rw [← smul_eq_C_mul]
  exact lt_of_le_of_lt (degree_smul_le a p) hp

theorem rowOf_neg {d : ℕ} (c : Fin d → F) : rowOf (-c) = -rowOf c := by
  simp [rowOf]

variable {K M P : ℕ}

/-- The secret points and the columns of `J`, as one set of indices. -/
def points (K : ℕ) (J : Finset (Fin M)) : Finset (Fin K ⊕ Fin M) :=
  (univ.map Function.Embedding.inl) ∪ (J.map Function.Embedding.inr)

theorem card_points (K : ℕ) (J : Finset (Fin M)) : (points K J).card = K + J.card := by
  unfold points
  rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
  rw [disjoint_left]
  intro x hx hx'
  simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, hb⟩ := hx'
  cases hb

/-- A row takes any secrets and any values at `P` or fewer columns. -/
theorem exists_row (Pk : Packing F K M P) {J : Finset (Fin M)} (hJ : J.card ≤ P) (σ : Fin K → F)
    (u : J → F) : ∃ z : F[X], z.degree < (K + P : ℕ) ∧ (∀ k, z.eval (Pk.sec k) = σ k) ∧
      ∀ j : J, z.eval (Pk.pt j) = u j := by
  classical
  let r : Fin K ⊕ Fin M → F := Sum.elim σ fun j => if h : j ∈ J then u ⟨j, h⟩ else 0
  have hinj : Set.InjOn (Sum.elim Pk.sec Pk.pt) (points K J) := Pk.distinct.injOn
  refine ⟨Lagrange.interpolate (points K J) (Sum.elim Pk.sec Pk.pt) r, ?_, fun k => ?_, fun j => ?_⟩
  · refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hinj) ?_
    rw [card_points]
    exact_mod_cast (by omega : K + J.card ≤ K + P)
  · exact Lagrange.eval_interpolate_at_node r hinj (i := Sum.inl k) (by simp [points])
  · have := Lagrange.eval_interpolate_at_node r hinj (i := Sum.inr (j : Fin M)) (by simp [points])
    simpa [r] using this

/-- With `P` columns a row follows from its secrets and columns. -/
theorem row_unique (Pk : Packing F K M P) {J : Finset (Fin M)} (hJ : J.card = P) {z z' : F[X]}
    (hz : z.degree < (K + P : ℕ)) (hz' : z'.degree < (K + P : ℕ))
    (hs : ∀ k, z.eval (Pk.sec k) = z'.eval (Pk.sec k))
    (hc : ∀ j ∈ J, z.eval (Pk.pt j) = z'.eval (Pk.pt j)) : z = z' := by
  classical
  have hinj : Set.InjOn (Sum.elim Pk.sec Pk.pt) (points K J) := Pk.distinct.injOn
  refine eq_of_degrees_lt_of_eval_index_eq (points K J) hinj (by rwa [card_points, hJ])
    (by rwa [card_points, hJ]) ?_
  rintro (k | j) hi
  · exact hs k
  · exact hc j (by simpa [points] using hi)

end Rows

namespace Layout

variable {F : Type} [Field F] {n κ K M P : ℕ} (L : Layout F n κ K M P) {J : Finset (Fin M)}

theorem values_add (w w' : F[X]) : L.values (w + w') = L.values w + L.values w' := by
  funext j
  simp [values]

theorem values_sum {ι : Type} (s : Finset ι) (w : ι → F[X]) :
    L.values (∑ i ∈ s, w i) = ∑ i ∈ s, L.values (w i) := by
  funext j
  simp [values, eval_finsetSum, Finset.sum_apply]

theorem on_add (w w' : F[X]) : L.on J (w + w') = L.on J w + L.on J w' := by
  funext j
  simp [on]

theorem on_sub (w w' : F[X]) : L.on J (w - w') = L.on J w - L.on J w' := by
  funext j
  simp [on]

theorem on_zero : L.on J 0 = 0 := by
  funext j
  simp [on]

theorem on_sum {ι : Type} (s : Finset ι) (w : ι → F[X]) :
    L.on J (∑ i ∈ s, w i) = ∑ i ∈ s, L.on J (w i) := by
  funext j
  simp [on, eval_finsetSum, Finset.sum_apply]

/-- A word of `C²` follows from its values at all positions. -/
theorem values_inj (room : 2 * (K + P) - 1 ≤ M) {w w' : F[X]} (hw : w.degree < (2 * (K + P) - 1 : ℕ))
    (hw' : w'.degree < (2 * (K + P) - 1 : ℕ)) (h : L.values w = L.values w') : w = w' := by
  have hM : ((2 * (K + P) - 1 : ℕ) : WithBot ℕ) ≤ ((univ : Finset (Fin M)).card : ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast room
  exact eq_of_degrees_lt_of_eval_index_eq univ L.pt_inj.injOn (hw.trans_le hM) (hw'.trans_le hM)
    fun j _ => congrFun h j

theorem R_add (c c' : Pair F n K P) : L.R (c + c') = L.R c + L.R c' := by
  simp only [R, Packing.mask, Pi.add_apply, rowOf_add, mul_add, sum_add_distrib]
  ring

theorem columns_add (c c' : Pair F n K P) :
    L.columns J (c + c') = L.columns J c + L.columns J c' := by
  funext r
  simp [columns, rowOf_add, on_add]

theorem bits_add (c c' : Pair F n K P) : L.bits (c + c') = L.bits c + L.bits c' := by
  funext k
  simp [bits, R_add]

theorem isPair_zero : L.IsPair 0 := fun _ _ => Or.inl (by simp [Packing.secrets, rowOf])

theorem IsPair.add [CharP F 2] {c c' : Pair F n K P} (h : L.IsPair c) (h' : L.IsPair c') :
    L.IsPair (c + c') := by
  intro i k
  have e : L.secrets ((c + c') (.inl i)) k = L.secrets (c (.inl i)) k + L.secrets (c' (.inl i)) k := by
    simp [Packing.secrets, rowOf_add]
  rw [e]
  rcases h i k with a | a <;> rcases h' i k with b | b <;> simp [a, b, CharTwo.add_self_eq_zero]

theorem IsPair.neg [CharP F 2] {c : Pair F n K P} (h : L.IsPair c) : L.IsPair (-c) := by
  have : -c = c := funext fun _ => funext fun _ => CharTwo.neg_eq _
  rwa [this]

theorem mask_degree (hP : 0 < P) {a b c : F[X]} (ha : a.degree < (K + P : ℕ))
    (hb : b.degree < (K + P : ℕ)) (hc : c.degree < (K + P : ℕ)) :
    (L.mask a b c).degree < (2 * (K + P) - 1 : ℕ) := by
  have z := degLt_zero (F := F) (K + P)
  simpa [Packing.mask] using
    trueDegree F K P 0 0 0 0 a b c L.zero hP z z z z ha hb hc L.zero_natDegree.le

theorem R_sec (c : Pair F n K P) (k : Fin K) :
    (L.R c).eval (L.sec k) = ∑ i : Fin n, L.x ^ (i : ℕ) * L.secrets (c (.inl i)) k := by
  simp [R, Packing.mask, L.zero_eval_sec, eval_finsetSum, Packing.secrets]

theorem on_R (c : Pair F n K P) : L.on J (L.R c) = L.fixed (L.columns J c) := by
  funext j
  simp [R, Packing.mask, on, fixed, columns, eval_finsetSum]

theorem R_mem (hP : 0 < P) (c : Pair F n K P) : L.R c ∈ L.coset J (L.fixed (L.columns J c)) :=
  ⟨L.mask_degree hP (degLt_sum _ _ fun _ _ => degLt_C_mul _ (degree_rowOf _)) (degree_rowOf _)
    (degree_rowOf _), L.on_R c⟩

/-- A mask pair with given columns reaches each word of its coset. -/
theorem reach (hL : L.Sound J) (v : Given F n J) {w : F[X]} (hw : w ∈ L.coset J (L.fixed v)) :
    ∃ c, L.IsPair c ∧ L.columns J c = v ∧ L.R c = w := by
  classical
  choose s hs using fun k => (hL.basis (w.eval (L.sec k))).exists
  choose z hz hzs hzJ using fun r : Fin n ⊕ Fin 2 => exists_row L.toPacking hL.given
    (fun k => Sum.elim (fun i => if i ∈ s k then (1 : F) else 0) (fun _ => 0) r) (v r)
  let c₀ : Pair F n K P := fun r m => (z r).coeff m
  have hrow : ∀ r, rowOf (c₀ r) = z r := fun r => rowOf_coeff (hz r)
  have hcol : L.columns J c₀ = v := by
    funext r j
    simp [columns, on, hrow, hzJ]
  have hsec : ∀ i k, L.secrets (c₀ (.inl i)) k = if i ∈ s k then 1 else 0 := by
    intro i k
    simp [Packing.secrets, hrow, hzs]
  have hm := L.R_mem (J := J) hL.pos c₀
  rw [hcol] at hm
  obtain ⟨R₁, R₂, h1, h2, hJ, he⟩ := L.free_onto J hL.pos (hL.given.trans hL.free) (w - L.R c₀)
    (degLt_sub hw.1 hm.1)
    (fun j hj => by
      have a := congrFun hw.2 ⟨j, hj⟩
      have b := congrFun hm.2 ⟨j, hj⟩
      simp only [on] at a b
      rw [eval_sub, a, b, sub_self])
    (fun k => by
      rw [eval_sub, L.R_sec, ← hs k]
      simp [hsec])
  let c₁ : Pair F n K P := Sum.elim (fun _ => 0) ![fun m => R₁.coeff m, fun m => R₂.coeff m]
  have e1 : rowOf (c₁ (.inr 0)) = R₁ := rowOf_coeff h1
  have e2 : rowOf (c₁ (.inr 1)) = R₂ := rowOf_coeff h2
  have e0 : ∀ i, rowOf (c₁ (.inl i)) = 0 := fun i => by simp [c₁, rowOf]
  refine ⟨c₀ + c₁, fun i k => ?_, ?_, ?_⟩
  · have : (c₀ + c₁) (.inl i) = c₀ (.inl i) := by simp [c₁]
    rw [this, hsec]
    split_ifs <;> simp
  · rw [columns_add, hcol, add_eq_left]
    funext r j
    rcases r with i | i
    · simp [columns, on, e0]
    · fin_cases i
      · simpa [columns, on, e1] using (hJ j j.2).1
      · simpa [columns, on, e2] using (hJ j j.2).2
  · have : L.R c₁ = w - L.R c₀ := by
      rw [← he]
      simp [R, Packing.mask, e0, e1, e2]
    rw [R_add, this, add_sub_cancel]

end Layout

theorem maskBits : MaskBits := by
  intro F _ n κ K M P L
  have hdeg : ∀ c : Pair F n K P, (L.Λ c).degree < (K + P : ℕ) := fun c =>
    degLt_sum _ _ fun _ _ => degLt_C_mul _ (degree_rowOf _)
  have hsec : ∀ c : Pair F n K P, L.IsPair c → ∀ k, (L.Λ c).eval (L.sec k) = L.φ (L.bits c k) := by
    intro c hc k
    rw [Layout.bits, L.R_sec, map_sum, map_sum, Layout.Λ, eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    have e : (rowOf (c (.inl i))).eval (L.sec k) = L.secrets (c (.inl i)) k := rfl
    rw [eval_mul, eval_C, e]
    rcases hc i k with h | h <;> simp [h]
  intro c hc
  refine ⟨hdeg c, hsec c hc, fun J c' hJ hc' hcol hb => ?_⟩
  refine row_unique L.toPacking hJ (hdeg c) (hdeg c') (fun k => by rw [hsec c hc, hsec c' hc', hb])
    fun j hj => ?_
  simp only [Layout.Λ, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun i _ => congrArg _ (congrFun (congrFun hcol (.inl i)) ⟨j, hj⟩)

theorem maskCoset : MaskCoset := by
  intro F _ _ _ n κ K M P L J hL
  classical
  obtain ⟨N, hN, h⟩ := fibre (D := Pair F n K P) L.IsPair (fun c => (L.columns J c, L.R c))
    L.isPair_zero (fun _ _ => Layout.IsPair.add L) (fun _ => Layout.IsPair.neg L)
    (fun a b => by simp [L.columns_add, L.R_add])
  refine ⟨N, hN, fun v w => h (v, w) _ _ (fun _ => by simp) ⟨L.reach hL v, ?_⟩⟩
  rintro ⟨c, -, rfl, rfl⟩
  exact L.R_mem hL.pos c

end PackedAdder
