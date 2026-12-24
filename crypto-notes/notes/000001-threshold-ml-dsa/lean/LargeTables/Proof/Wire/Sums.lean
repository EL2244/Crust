import LargeTables.Proof.Wire.Plan
import SeedEngine.Proof.SharingTools
import Common.Tools.Ring

/-! # Points through slots and C⁺, bundles, lanes and the test of a keeper -/
noncomputable section
namespace LargeTables.Wire.Sums
open Common Common.KeyOnly SeedEngine Finset Function Classical Polynomial
open MoulinCores (Chal)

/-! ## Through slots and points -/
section Through
attribute [-instance] instDecidableEqSum
variable {H σ A : Type} [CommRing A] {π : Points H A} (S : Slots π σ) (U : Finset σ) (B : Finset H)
theorem nodes_apart : ∀ i ∈ U.disjSum B, ∀ k ∈ U.disjSum B, i ≠ k → IsUnit (Sum.elim S.a π.x i - Sum.elim S.a π.x k) := by
  rintro (s | j) - (t | l) - ne
  exacts [S.apart s t fun e => ne (e ▸ rfl), S.slot s l, (S.slot t).symm j, π.apart j l fun e => ne (e ▸ rfl)]
theorem lagrange_eq {ι : Type} (x : ι → A) (T : Finset ι) (v : ι → A) (z : A) : lagrange x T v z = (Interp.through x T v).eval z := by
  rw [Interp.eval_through]; exact sum_congr rfl fun _ _ => mul_comm _ _
variable (m : σ → A) (y : H → A)
theorem through_mem {j : H} (hj : j ∈ B) : lagrange (Sum.elim S.a π.x) (U.disjSum B) (Sum.elim m y) (π.x j) = y j := by
  rw [lagrange_eq]; exact Interp.eval_through_node _ _ (nodes_apart S U B) _ (j := .inr j) (by simpa using hj)
theorem through_shares {s : σ} (hs : s ∈ U) :
    π.Shares (S.a s) Set.univ (#U + #B - 1) (fun j => lagrange (Sum.elim S.a π.x) (U.disjSum B) (Sum.elim m y) (π.x j)) (m s) :=
  ⟨Interp.through _ (U.disjSum B) (Sum.elim m y), by simpa using Interp.natDegree_through (Sum.elim S.a π.x) (U.disjSum B) (Sum.elim m y),
    Interp.eval_through_node _ _ (nodes_apart S U B) _ (j := .inl s) (by simpa using hs), fun j _ => (lagrange_eq ..).symm⟩
/-- The point is linear in slots and points, with coefficients that read neither. -/
theorem through_linear (z : A) : ∃ (a : σ → A) (b : H → A), ∀ (m : σ → A) (y : H → A),
    lagrange (Sum.elim S.a π.x) (U.disjSum B) (Sum.elim m y) z = ∑ s ∈ U, a s * m s + ∑ l ∈ B, b l * y l :=
  ⟨fun s => ∏ u ∈ (U.disjSum B).erase (.inl s), (z - Sum.elim S.a π.x u) * Ring.inverse (S.a s - Sum.elim S.a π.x u),
    fun l => ∏ u ∈ (U.disjSum B).erase (.inr l), (z - Sum.elim S.a π.x u) * Ring.inverse (π.x l - Sum.elim S.a π.x u), fun m y => by
    rw [lagrange, sum_disjSum]; simp only [Sum.elim_inl, Sum.elim_inr, mul_comm]⟩
end Through

section Rings
variable {H σ : Type} {k k' : Ring H σ} {U : Finset σ} {B : Finset H}
theorem fill_mem (m : σ → k.P) (y : H → k.P) {j : H} (hj : j ∈ B) : k.fill U B m y j = y j := through_mem k.slots U B m y hj
theorem fill_shares (m : σ → k.P) (y : H → k.P) {s : σ} (hs : s ∈ U) :
    k.pts.Shares (k.slots.a s) Set.univ (#U + #B - 1) (k.fill U B m y) (m s) := through_shares k.slots U B m y hs
theorem fill_one_shares (s : σ) (v : k.P) (y : H → k.P) : k.pts.Shares (k.slots.a s) Set.univ #B (k.fill {s} B (fun _ => v) y) v := by
  simpa using fill_shares (B := B) (fun _ => v) y (mem_singleton_self s)
/-- Points of degree #B with the value v are the fill through their points on B. -/
theorem eq_fill_one {s : σ} {v : k.P} {y y' : H → k.P} (h : k.pts.Shares (k.slots.a s) Set.univ #B y v) (e : ∀ l ∈ B, y l = y' l) (j : H) :
    y j = k.fill {s} B (fun _ => v) y' j :=
  h.eq_of_agree (k.slots.slot s) (fill_one_shares s v y') (Set.subset_univ _) (Set.subset_univ _)
    (fun l hl => (e l hl).trans (fill_mem _ _ hl).symm) trivial trivial
theorem fill_one (s : σ) (v : k.P) (y : H → k.P) (j : H) : k.fill {s} B (fun _ => v) y j = k.pts.fill (k.slots.a s) B v y j :=
  (eq_fill_one (Points.shares_fill (k.slots.slot s) _ B v y) (fun _ hl => Points.fill_mem (k.slots.slot s) v y hl) j).symm
theorem fill_congr (m : σ → k.P) {y y' : H → k.P} (e : ∀ l ∈ B, y l = y' l) (j : H) : k.fill U B m y j = k.fill U B m y' j := by
  obtain ⟨a, b, h⟩ := through_linear k.slots U B (k.pts.x j)
  rw [Ring.fill, Ring.fill, h, h, sum_congr rfl fun l hl => congrArg (b l * ·) (e l hl)]
theorem map_fill_one (e : k.Map k') (s : σ) (v : k.P) (y : H → k.P) (j : H) :
    e.map (k.fill {s} B (fun _ => v) y j) = k'.fill {s} B (fun _ => e.map v) (fun l => e.map (y l)) j :=
  eq_fill_one ((fill_one_shares s v y).map_add e.map e.point (e.slot s)) (fun l hl => by rw [fill_mem _ _ hl]) j
theorem tr_lane (b : k.Lane) (y : k.P) : k.tr (k.lane b * y) = k.out y b := by
  conv_rhs => rw [← k.basis.sum_repr y]
  conv_lhs => rw [← k.basis.sum_repr y]
  simp only [Ring.lane, sum_mul, mul_sum, map_sum, smul_mul_smul_comm, map_smul, mul_comm (k.dual _), k.pairs, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_apply, Pi.smul_apply]
  exact sum_congr rfl fun t _ => by rw [sum_ite_eq]; simp [mul_comm]
theorem out_inn (x : k.Lane → k.A) : k.out (k.inn x) = x := by simpa [k.inn_one] using k.out_mul x 1
theorem out_one : k.out 1 = 1 := by rw [← k.inn_one, out_inn]
theorem out_intCast (c : ℤ) (b : k.Lane) : k.out c b = c := by rw [← zsmul_one, map_zsmul, out_one]; simp
/-- The shares of a panel above the degree sum to k times the value. -/
theorem out_shares {s : σ} {d : ℕ} {y : H → k.P} {v : k.P} (h : k.pts.Shares (k.slots.a s) Set.univ d y v) {O : Finset H} (hO : d < #O) (c : k.P) (b : k.Lane) :
    ∑ j ∈ O, k.out (k.pts.weight (k.slots.a s) O j * c * y j) b = k.out (c * v) b := by
  rw [← (h.const_mul c).interpolate (Set.subset_univ _) hO, map_sum, Finset.sum_apply]
  simp only [mul_assoc]
end Rings

/-! ## Bundles -/
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party}
theorem bundled_mem (v : Vec 5 Fq) (y : p.Party → Vec 5 Fq) {j : p.Party} (hj : j ∈ C') (i : Fin (5 * 256)) :
    bundled (R := R) C' v y j i = if R.κz ∣ i.val then y j i else 0 := by
  unfold bundled; split_ifs
  · exact through_mem R.slotsQ univ C' _ _ hj
  · rfl
theorem weighted_congr (O : Finset p.Party) (j : p.Party) {m m' : Vec 5 Fq} (h : ∀ i : Fin (5 * 256), R.κz ∣ i.val → m i = m' i) :
    weighted (R := R) O j m = weighted (R := R) O j m' := by
  funext l
  refine sum_congr rfl fun ς hς => sum_congr rfl fun i hi => ?_
  have a := (mem_filter.1 hς).2; have b := (mem_filter.1 hi).2
  rw [h i ⟨l.val / R.κz, by have := Nat.div_add_mod l.val R.κz; omega⟩]
theorem weighted_mem (O : Finset p.Party) (v : Vec 5 Fq) (y : p.Party → Vec 5 Fq) {j : p.Party} (hj : j ∈ C') :
    weighted (R := R) O j (bundled (R := R) C' v y j) = weighted (R := R) O j (y j) :=
  weighted_congr O j fun i hi => by rw [bundled_mem v y hj, if_pos hi]
theorem bundle_slot (v : Vec 5 Fq) (i l : Fin (5 * 256)) (ς : Fin R.κz) (h : i.val + ς.val = l.val) : bundle (R := R) v i (R.zslot ς) = v l := by
  rw [bundle, sum_eq_single_of_mem ς (by simp) fun ς' h' ne => (ne (R.zslot.injective (mem_filter.1 h').2)).elim,
    sum_eq_single_of_mem l (by simp [h]) fun l' h' ne => (ne (Fin.ext ((mem_filter.1 h').2.trans h))).elim]
/-- **Weighted points of bundles sum to the values,** over more than f' senders. -/
theorem sum_weighted (hR : R.Ok) (hf : #C' = p.f) {O : Finset p.Party} (hO : p.f + Fintype.card R.σ ≤ #O) (v : Vec 5 Fq) (y : p.Party → Vec 5 Fq) :
    ∑ j ∈ O, weighted (R := R) O j (bundled (R := R) C' v y j) = v := by
  funext l
  have pos : 0 < R.κz := Nat.pos_of_dvd_of_pos hR.bundles (by norm_num)
  let ς : Fin R.κz := ⟨l.val % R.κz, Nat.mod_lt _ pos⟩
  let i : Fin (5 * 256) := ⟨l.val - l.val % R.κz, by omega⟩
  have e : i.val + ς.val = l.val := Nat.sub_add_cancel (Nat.mod_le _ _)
  have d : R.κz ∣ i.val := Nat.dvd_sub_mod _
  have card : 0 < Fintype.card R.σ := Fintype.card_pos_iff.2 ⟨R.base⟩
  rw [Finset.sum_apply, ← bundle_slot v i l ς e, ← (through_shares R.slotsQ univ C' (bundle (R := R) v i) (y · i) (mem_univ (R.zslot ς))).interpolate
    (Set.subset_univ _) (P := O) (by rw [card_univ]; omega)]
  refine sum_congr rfl fun j _ => ?_
  rw [weighted, sum_eq_single_of_mem ς (by simp [ς]) fun ς' h' ne => (ne (Fin.ext (mem_filter.1 h').2)).elim,
    sum_eq_single_of_mem i (by simp [e]) fun i' h' ne => (ne (Fin.ext (by have := (mem_filter.1 h').2; omega))).elim, bundled, if_pos d]

/-! ## The test of a keeper -/
/-- Points that a keeper computes and that agree with y at all honest signers have the values of y. -/
theorem at_base (hf : #C' = p.f) (hC : #C ≤ p.f) {S : Finset p.Party} (hS : 2 * p.f + 1 ≤ #S) {π : Proof R} {g : p.Party} (hg : g ∈ S \ C)
    (sub : π.senders ⊆ S.erase g) (card : #π.senders = p.f) {y : p.Party → Numbers R} (agree : ∀ l ∈ (S \ C).erase g, π.at g (y g) (R.long.pts.x l) = y l)
    {i : Fin 16} {v : R.long.P} (hy : R.long.pts.Shares (R.long.slots.a R.base) Set.univ #C' (y · i) v) : π.at g (y g) (R.long.slots.a R.base) i = v := by
  have out : g ∉ π.senders := fun h => by simpa using sub h
  let w (l : p.Party) := update π.points g (y g) l i
  let G := @Interp.through _ _ _ (fun _ _ => propDecidable _) R.long.pts.x (insert g π.senders) w
  have deg : G.natDegree ≤ p.f := by
    have := @Interp.natDegree_through _ _ _ (fun _ _ => propDecidable _) R.long.pts.x (insert g π.senders) w
    rwa [card_insert_of_notMem out, card, Nat.add_sub_cancel] at this
  have ev (z) : π.at g (y g) z i = G.eval z := (@Interp.eval_through _ _ _ (fun _ _ => propDecidable _) ..).symm
  refine (Points.Shares.of_poly R.long.pts _ Set.univ deg).unique (hf ▸ hy) (P := S \ C) (Set.subset_univ _) (Set.subset_univ _)
    (by have := le_card_sdiff C S; omega) (fun l hl => ?_) |> (ev _).trans
  by_cases e : l = g
  · subst e
    exact (@Interp.eval_through_node _ _ _ (fun _ _ => propDecidable _) _ _ (R.long.pts.apart_on _) _ _ (mem_insert_self ..)).trans (by simp [w])
  · rw [← ev, agree l (mem_erase.2 ⟨e, hl⟩)]
theorem numbersOf_shares (J : Job R) (chals : List Chal) (v : View p) (y : Fin 16 → R.long.P) {i : Fin 16} (hi : i.val < v.list.positions.length) :
    R.long.pts.Shares (R.long.slots.a R.base) Set.univ #C' (J.numbersOf C' chals v y · i) (y i) := by
  simp only [Job.numbersOf, if_pos hi]; exact fill_one_shares ..
theorem numbers_getD (J : Job R) (chals : List Chal) {i : ℕ} (hi : i < chals.length) :
    (J.numbers chals).getD i 0 = ((R.long.tr (J.under i (chals.getD i 0))).val : Long) := by
  simp [Job.numbers, List.getD_eq_getElem?_getD, List.getElem?_zipIdx, List.getElem?_eq_getElem hi]
theorem numbers_length (J : Job R) (chals : List Chal) : (J.numbers chals).length = chals.length := by simp [Job.numbers]
/-- **A sound test fixes the numbers.** The values y have the traces of the job. -/
theorem numbers_of_agrees (hR : 2 * p.f + 1 ≤ p.T) (hf : #C' = p.f) (hC : #C ≤ p.f) {J : Job R} {chals : List Chal} {v : View p} {π : Proof R} {g : p.Party}
    (hS : #v.list.signers = p.T) (hg : g ∈ v.list.signers \ C) (len : v.list.positions.length ≤ 16) (hc : chals.length = v.list.positions.length)
    (hn : v.numbers.length = v.list.positions.length) {y : Fin 16 → R.long.P}
    (tr : ∀ i : Fin 16, i.val < v.list.positions.length → R.long.tr (y i) = R.long.tr (J.under i (chals.getD i 0)))
    (agree : Agrees C π v g (J.numbersOf C' chals v y)) (sub : π.senders ⊆ v.list.signers.erase g) (card : #π.senders = p.f)
    (h : ∀ i : Fin 16, i.val < v.list.positions.length →
      ((R.long.tr (π.at g (J.numbersOf C' chals v y g) (R.long.slots.a R.base) i)).val : Long) = v.numbers.getD i 0) : v.numbers = J.numbers chals := by
  refine List.ext_getElem (by rw [numbers_length, hc, hn]) fun i h₁ h₂ => ?_
  have hi : i < v.list.positions.length := hn ▸ h₁
  have := h ⟨i, by omega⟩ hi
  rw [at_base hf hC (by omega) hg sub card agree (numbersOf_shares J chals v y hi), tr _ hi, List.getD_eq_getElem _ _ h₁] at this
  rw [← this, ← List.getD_eq_getElem _ 0 h₂, numbers_getD J chals (hc ▸ hi)]
theorem tr_masked (J : Job R) (chals : List Chal) (z : Covers R) (i : Fin 16) : R.long.tr (J.masked chals z i) = R.long.tr (J.under i (chals.getD i 0)) := by
  rw [Job.masked, map_add, (z i).2, zero_add]

end LargeTables.Wire.Sums
