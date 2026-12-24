import Refine.Freshet.Statement.Progress
import Refine.Freshet.Proof.DecodeMath
import Refine.Freshet.Proof.Lock.Test
import Refine.Freshet.Proof.Finds.Choose
/-! # True shares lie on polynomials, and give the response -/
noncomputable section
namespace Refine.Freshet.Found
open Common Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals inner blend lagrange points)

theorem range_get {α : Type} [Inhabited α] (f : ℕ → α) {n k : ℕ} (h : k < n) : ((List.range n).map f)[k]! = f k := by simp [h]

/-- The decoder on a list of parties, with the misses counted on the list. -/
theorem nearest_list {x : List ℕ} (y : ℕ → Fq) {d : ℕ} {p : Fq[X]} (hn : x.Nodup) (hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ 128)
    (hp : p.natDegree ≤ d) (bad : ℕ → Bool) (hb : ∀ i ∈ x, p.eval (i : Fq) ≠ y i → bad i)
    (he : 2 * (x.filter bad).length + d + 1 ≤ x.length) : nearest x (x.map y) d = some p := by
  refine nearest_finds x _ d p hn hx (by simp) (by omega) hp (le_trans ?_ he)
  have e : (List.range x.length).map (x[·]!) = x := List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]
  have c : (x.filter bad).length = ((Finset.range x.length).filter fun k => bad x[k]!).card := by
    conv_lhs => rw [← e, List.filter_map, List.length_map]
    exact (card_range _ _ fun _ => Iff.rfl).symm
  rw [c]
  gcongr with k hk
  have hk := Finset.mem_range.1 hk
  rw [getElem!_pos x k hk, getElem!_pos (x.map y) k (by simpa using hk), List.getElem_map]
  exact hb _ (List.getElem_mem hk)

/-- Two polynomials of degree d that agree at more than d parties are equal. -/
theorem eq_of_agree {J : List ℕ} {d : ℕ} {p r : Fq[X]} (hn : J.Nodup) (hx : ∀ a ∈ J, 1 ≤ a ∧ a ≤ 128) (hp : p.natDegree ≤ d)
    (hr : r.natDegree ≤ d) (hl : d < J.length) (h : ∀ i ∈ J, p.eval (i : Fq) = r.eval (i : Fq)) : p = r := by
  refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range J.length) (points_injOn hn hx) ?_ fun k hk => ?_
  · have := natDegree_sub_le p r
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by rw [Finset.card_range]; omega))
  · have hk := Finset.mem_range.1 hk
    rw [getElem!_pos J k hk]
    exact h _ (List.getElem_mem hk)

/-- The weights interpolate each polynomial of low degree. -/
theorem interpolates {J : List ℕ} {p : Fq[X]} (hn : J.Nodup) (hx : ∀ a ∈ J, 1 ≤ a ∧ a ≤ 128) (hp : p.natDegree < J.length) (a : Fq) :
    ∑ j ∈ Finset.range J.length, (lagrange (points J) a)[j]! * p.eval ((J[j]! : ℕ) : Fq) = p.eval a := by
  have hl : (points J).length = J.length := List.length_map _
  have hg : ∀ i < J.length, (points J)[i]! = ((J[i]! : ℕ) : Fq) := fun i hi => by simp [points, hi]
  conv_rhs => rw [Lagrange.eq_interpolate (f := p) (points_injOn hn hx)
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by rwa [Finset.card_range]))), Lagrange.interpolate_apply, eval_finset_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [lagrange, hl, range_get _ hj, eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
  rw [hg j hj, hg i (Finset.mem_range.1 (Finset.mem_of_mem_erase hi)), Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    eval_C, mul_comm]

/-- The weighted sum of the polynomials. -/
def mixed (p : ℕ → Fq[X]) (n : ℕ) (d : Vals) : Fq[X] := ∑ k ∈ Finset.range n, p k * C d[k]!
theorem mixed_degree {p : ℕ → Fq[X]} {e : ℕ} (h : ∀ k, (p k).natDegree ≤ e) (n : ℕ) (d : Vals) : (mixed p n d).natDegree ≤ e :=
  natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (h k)
theorem mixed_eval (p : ℕ → Fq[X]) (n : ℕ) (d : Vals) (a : Fq) :
    (mixed p n d).eval a = inner ((List.range n).map fun k => (p k).eval a) d := by
  rw [mixed, Refine.RangeKeys.Spec.inner, eval_finset_sum, List.length_map, List.length_range]
  exact Finset.sum_congr rfl fun k hk => by rw [range_get _ (Finset.mem_range.1 hk), eval_mul, eval_C]

variable {s : Setting}
theorem degree_lt (h : s.Ok) : s.degree + 1 ≤ s.t := by
  obtain ⟨a, b⟩ := h
  unfold Setting.degree Setting.t Setting.slots Setting.f
  split_ifs <;> omega
theorem parties_nodup : s.parties.Nodup := List.nodup_range' ..
theorem place_lt (i : Fin (5 * 256)) : 256 * (i.divNat / s.slots) + i.modNat < s.width := by
  have a := i.divNat.2
  have b := i.modNat.2
  unfold Setting.width Setting.groups Setting.slots
  split_ifs <;> omega

variable [Lock] {O : Oracles}
/-- The first s.degree + 1 shares give the response, if they are true. -/
theorem response_eq {x : Shares} {P : List ℕ} {p : ℕ → Fq[X]} {z : Vec 5 Fq} (hn : P.Nodup) (hl : s.degree + 1 ≤ P.length)
    (hd : ∀ k, (p k).natDegree ≤ s.degree)
    (hz : ∀ i : Fin (5 * 256), (p (256 * (i.divNat / s.slots) + i.modNat)).eval (slot (i.divNat % s.slots)) = z i)
    (h : ∀ i ∈ P.take (s.degree + 1), (1 ≤ i ∧ i ≤ 128) ∧ x.values[i - 1]! = (List.range s.width).map fun k => (p k).eval (i : Fq)) :
    x.response s P = z := by
  funext i
  have hJ : (P.take (s.degree + 1)).length = s.degree + 1 := by rw [List.length_take]; omega
  have hN := hn.sublist (List.take_sublist (s.degree + 1) P)
  unfold Shares.response
  dsimp only
  generalize P.take (s.degree + 1) = J at *
  rw [blend, range_get _ i.modNat.2, ← hz, ← interpolates hN (fun a ha => (h a ha).1) ((hd _).trans_lt (by omega))]
  refine Finset.sum_congr (by simp [lagrange, points]) fun j hj => congrArg _ ?_
  have hj := Finset.mem_range.1 hj
  rw [getElem!_pos (J.map _) j (by simpa using hj), List.getElem_map, (h _ (List.getElem_mem hj)).2, range_get _ (place_lt i),
    getElem!_pos J j hj]

theorem ranked_nodup (x : Shares) (order : List ℕ) : (x.ranked O s order).Nodup :=
  .append (firstOf_holds ..).1 (parties_nodup.filter _) fun i a b => by simp_all
theorem ranked_parties {x : Shares} (h : x.tally.ballots.length = s.n) {order : List ℕ} {i : ℕ} (hi : i ∈ x.ranked O s order) :
    1 ≤ i ∧ i ≤ s.n := by
  have : x.tally.Fits O i := by
    rcases List.mem_append.1 hi with a | a
    · exact (firstOf_holds ..).2 i a
    · exact (of_decide_eq_true (List.mem_filter.1 a).2).1
  obtain ⟨-, b, hb, -⟩ := this
  unfold Tally.ballot at hb
  split at hb
  · cases hb
  · refine ⟨by omega, not_lt.1 fun c => ?_⟩
    rw [getElem!_neg _ _ (by omega)] at hb
    cases hb

theorem ranked_length {x : Shares} (h : x.tally.ballots.length = s.n) (order : List ℕ) : (x.ranked O s order).length ≤ s.n := by
  have := (List.subperm_of_subset (ranked_nodup (O := O) (s := s) x order) (l₂ := s.parties) fun i hi =>
    List.mem_range'_1.2 (by have := ranked_parties h hi; omega)).length_le
  simpa [Setting.parties] using this

/-- What taking off pads leaves and changes. -/
theorem uncover_fold (L : List ℕ) (x : Shares) : let y := L.foldl (Shares.uncover O s) x
    y.dig = x.dig ∧ y.failed = x.failed ∧ y.clear.length = x.clear.length ∧
      ∀ k < x.clear.length, y.clear[k]! = true ↔ x.clear[k]! = true ∨ ∃ i ∈ L, i - 1 = k := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (x.uncover O s a)
    have one : (x.uncover O s a).dig = x.dig ∧ (x.uncover O s a).failed = x.failed ∧
        (x.uncover O s a).clear.length = x.clear.length ∧
        ∀ k < x.clear.length, (x.uncover O s a).clear[k]! = true ↔ x.clear[k]! = true ∨ a - 1 = k := by
      unfold Shares.uncover
      split
      · exact ⟨rfl, rfl, rfl, fun k _ => ⟨.inl, fun c => c.elim id fun e => e ▸ ‹_›⟩⟩
      · refine ⟨rfl, rfl, by simp, fun k hk => ?_⟩
        by_cases e : a - 1 = k <;> simp [hk, e]
    refine ⟨h1.trans one.1, h2.trans one.2.1, h3.trans one.2.2.1, fun k hk => ?_⟩
    rw [List.foldl_cons, h4 k (by omega), one.2.2.2 k hk]
    simp [or_assoc]
theorem uncover_counts (L : List ℕ) (x : Shares) : let y := L.foldl (Shares.uncover O s) x
    y.tally = x.tally ∧ y.decodings = x.decodings := by
  induction L generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a L ih =>
    have one : (x.uncover O s a).tally = x.tally ∧ (x.uncover O s a).decodings = x.decodings := by
      unfold Shares.uncover
      split <;> exact ⟨rfl, rfl⟩
    exact ⟨(ih _).1.trans one.1, (ih _).2.trans one.2⟩
theorem uncover_again (L : List ℕ) (x : Shares) (h : ∀ i ∈ L, x.clear[i - 1]! = true) : L.foldl (Shares.uncover O s) x = x := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, Shares.uncover, if_pos (h a (by simp)), ih fun i hi => h i (by simp [hi])]
theorem uncover_twice (L : List ℕ) (m : ℕ) (x : Shares) (h : ∀ i ∈ L, i - 1 < x.clear.length) :
    L.foldl (Shares.uncover O s) ((L.take m).foldl (Shares.uncover O s) x) = L.foldl (Shares.uncover O s) x := by
  have e (y) : L.foldl (Shares.uncover O s) y = (L.drop m).foldl (Shares.uncover O s) ((L.take m).foldl (Shares.uncover O s) y) := by
    rw [← List.foldl_append, List.take_append_drop]
  rw [e, e x, uncover_again (L.take m)]
  exact fun i hi => ((uncover_fold _ x).2.2.2 _ (h i (List.mem_of_mem_take hi))).2 (.inr ⟨i, hi, rfl⟩)
/-- After all pads of P are off, the voters in clear are those of P. -/
theorem inClear_perm {P : List ℕ} {x : Shares} (hn : P.Nodup) (hP : ∀ i ∈ P, 1 ≤ i ∧ i ≤ s.n) (hl : x.clear.length = s.n)
    (h : ∀ i ∈ x.inClear s, i ∈ P) : ((P.foldl (Shares.uncover O s) x).inClear s).Perm P := by
  refine (List.perm_ext_iff_of_nodup (parties_nodup.filter _) hn).2 fun i => ?_
  simp only [Shares.inClear, Setting.parties, List.mem_filter, List.mem_range'_1] at h ⊢
  refine ⟨fun ⟨a, b⟩ => ?_, fun c => ?_⟩
  · rcases ((uncover_fold P x).2.2.2 _ (by omega)).1 b with c | ⟨j, c, e⟩
    · exact h i ⟨a, c⟩
    · have := hP j c
      exact (show j = i by omega) ▸ c
  · have := hP i c
    exact ⟨by omega, ((uncover_fold P x).2.2.2 _ (by omega)).2 (.inr ⟨i, c, rfl⟩)⟩

end Refine.Freshet.Found
