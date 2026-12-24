import Refine.Freshet.Proof.Bridge.Decoding
import Refine.Freshet.Proof.Bridge.Points
/-! # The decoder of rows commutes with adding values of polynomials of degree f -/
noncomputable section
namespace Refine.Freshet.Whole.Vouch
open Common Rust Classical Spec Prepare Polynomial
open Refine.RangeKeys.Spec (Vals cut inner lagrange points blend)
open Refine.RangeKeys (range_map_get list_ext! lagrange_length)
open Refine.RangeKeys.Bridge (lagrange_eval blend_get blend_length)
open Prepare.Laying (points_nodup parties_nodup map_get)
variable {g : Group}

/-- What the party reads from sender j. -/
def sent (O : Oracles) (x : Prepare.Opened) (columns : List Bytes) (j : ℕ) : Vals := if j = x.session.me then x.rows[0]! else
  if j ≤ columns.length ∧ x.links.heard[j - 1]! = true then x.uncover O j columns[j - 1]! else []
def fold (g : Group) (u : ℕ → Vals) (w : Vals) (S : List ℕ) : List ℕ := if 2 * g.s.f < S.length then sift g S fun l => inner (u l) w else S
/-- The senders that pass both folds. -/
def kept (g : Group) (u : ℕ → Vals) (w : Vals) (len : ℕ) : List ℕ :=
  fold g u (w.drop (len * 1)) (fold g u (w.drop (len * 0)) (g.s.parties.filter (u · ≠ [])))
theorem decodeRows_eq (O : Oracles) (x : Prepare.Opened) (columns : List Bytes) (seed : Bytes) :
    let len := 36 * x.session.shape.views; let S := kept g (sent O x columns) (coins O seed (2 * len)) len
    x.decodeRows O g columns seed = if S.length ≤ 2 * g.s.f then .error .Columns else
      .ok (coefficients ((S.take (g.s.f + 1)).map (sent O x columns)) (points (S.take (g.s.f + 1))) 0 len) := rfl

theorem sift_sublist (S : List ℕ) (y : ℕ → Fq) : (sift g S y).Sublist S := by
  simp only [sift]; split
  · exact List.filter_sublist
  · exact List.nil_sublist _
theorem fold_sublist (u : ℕ → Vals) (w : Vals) (S : List ℕ) : (fold g u w S).Sublist S := by
  unfold fold; split
  · exact sift_sublist ..
  · exact List.Sublist.refl _
theorem kept_sublist (u : ℕ → Vals) (w : Vals) (len : ℕ) : (kept g u w len).Sublist (g.s.parties.filter (u · ≠ [])) :=
  (fold_sublist ..).trans (fold_sublist ..)
theorem small (ok : g.s.Ok) {S : List ℕ} (hS : S.Sublist g.s.parties) : S.Nodup ∧ ∀ i ∈ S, 1 ≤ i ∧ i ≤ 128 :=
  ⟨parties_nodup.sublist hS, fun _ hi => (mem_parties.1 (hS.subset hi)).imp_right (·.trans ok.2)⟩

/-- The sieve does not see a polynomial of degree f. -/
theorem sift_shift (ok : g.s.Ok) {S : List ℕ} (hS : S.Sublist g.s.parties) (hl : g.s.f < S.length) {y y' : ℕ → Fq} {Q : Fq[X]}
    (hQ : Q.natDegree ≤ g.s.f) (h : ∀ l ∈ S, y' l = y l + Q.eval (l : Fq)) : sift g S y' = sift g S y := by
  obtain ⟨nd, le⟩ := small ok ((List.take_sublist (g.s.f + 1) S).trans hS)
  have lp : (points (S.take (g.s.f + 1))).length = g.s.f + 1 := by simp [points]; omega
  have e : ∀ l ∈ S, y' l - inner (lagrange (points (S.take (g.s.f + 1))) l) (S.map y') =
      y l - inner (lagrange (points (S.take (g.s.f + 1))) l) (S.map y) := fun l hl' => by
    rw [h l hl', ← lagrange_eval (points_nodup nd le) lp hQ (l : Fq), Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner,
      lagrange_length, lp, sub_eq_sub_iff_add_eq_add, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    have hk := Finset.mem_range.1 hk
    have hm : S[k]! ∈ S := by rw [getElem!_pos S k (by omega)]; exact List.getElem_mem _
    have : (points (S.take (g.s.f + 1)))[k]! = (S[k]! : ℕ) := by
      rw [points, map_get _ _ (by simp; omega), getElem!_pos _ k (by simp; omega), getElem!_pos S k (by omega), List.getElem_take]
    rw [map_get _ _ (by omega), map_get _ _ (by omega), h _ hm, this]; ring
  simp only [sift]
  rw [List.map_congr_left e]
  cases nearest S (S.map fun l => y l - inner (lagrange (points (S.take (g.s.f + 1))) l) (S.map y)) g.s.f with
  | some p => exact List.filter_congr fun l hl' => decide_eq_decide.2 (by rw [e l hl'])
  | none => rfl

variable {u u' : ℕ → Vals} {len : ℕ} {p : ℕ → Fq[X]}
theorem fold_shift (ok : g.s.Ok) {S : List ℕ} (hS : S.Sublist g.s.parties) (hp : ∀ k, (p k).natDegree ≤ g.s.f)
    (h : ∀ l ∈ S, (u l).length = len ∧ u' l = (List.range len).map fun k => (u l)[k]! + (p k).eval (l : Fq)) (w : Vals) :
    fold g u' w S = fold g u w S := by
  unfold fold; split
  · refine sift_shift (Q := ∑ k ∈ Finset.range len, p k * C w[k]!) ok hS (by omega)
      (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_mul_C_le _ _).trans (hp k)) fun l hl => ?_
    obtain ⟨h1, h2⟩ := h l hl
    rw [h2, Refine.RangeKeys.Spec.inner, Refine.RangeKeys.Spec.inner, List.length_map, List.length_range, h1, eval_finsetSum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => by rw [range_map_get _ (Finset.mem_range.1 hk), eval_mul, eval_C, add_mul]
  · rfl
theorem kept_shift (ok : g.s.Ok) (hp : ∀ k, (p k).natDegree ≤ g.s.f) (pos : 0 < len)
    (h : ∀ l ∈ g.s.parties, u' l = [] ∧ u l = [] ∨ (u l).length = len ∧ u' l = (List.range len).map fun k => (u l)[k]! + (p k).eval (l : Fq))
    (w : Vals) : kept g u' w len = kept g u w len := by
  have e : g.s.parties.filter (u' · ≠ []) = g.s.parties.filter (u · ≠ []) := List.filter_congr fun l hl => by
    rcases h l hl with ⟨a, b⟩ | ⟨a, b⟩
    · simp [a, b]
    · have h1 : u l ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h2 : u' l ≠ [] := List.ne_nil_of_length_pos (by rw [b]; simpa)
      rw [decide_eq_true h1, decide_eq_true h2]
  have all : ∀ l ∈ g.s.parties.filter (u · ≠ []), (u l).length = len ∧ u' l = (List.range len).map fun k => (u l)[k]! + (p k).eval (l : Fq) :=
    fun l hl => (h l (List.mem_filter.1 hl).1).resolve_left fun c => by simpa [c.2] using (List.mem_filter.1 hl).2
  rw [kept, kept, e, fold_shift ok List.filter_sublist hp all,
    fold_shift ok ((fold_sublist ..).trans List.filter_sublist) hp fun l hl => all l ((fold_sublist ..).subset hl)]
/-- The coefficients grow by those of the polynomials. -/
theorem coefficients_shift (ok : g.s.Ok) {S : List ℕ} (hS : S.Sublist g.s.parties) (hl : S.length = g.s.f + 1) (hp : ∀ k, (p k).natDegree ≤ g.s.f)
    (h : ∀ l ∈ S, u' l = (List.range len).map fun k => (u l)[k]! + (p k).eval (l : Fq)) {e k : ℕ} (he : e < g.s.f + 1) (hk : k < len) :
    ((coefficients (S.map u') (points S) 0 len)[e]!)[k]! = ((coefficients (S.map u) (points S) 0 len)[e]!)[k]! + (p k).coeff e := by
  obtain ⟨nd, le⟩ := small ok hS
  have lp : (points S).length = g.s.f + 1 := by simp [points, hl]
  have lc : (toCoefficients (points S)).length = g.s.f + 1 := by simp [toCoefficients, lp]
  have lw : (toCoefficients (points S))[e]!.length = g.s.f + 1 := by
    rw [toCoefficients, range_map_get _ (by omega)]; simp [lp]
  have get (rows : List Vals) : (coefficients rows (points S) 0 len)[e]! = blend rows (toCoefficients (points S))[e]! 0 len := by
    rw [coefficients, getElem!_pos _ e (by simp; omega), List.getElem_map, getElem!_pos _ e (by omega)]
  rw [get, get, blend_get _ _ _ hk, blend_get _ _ _ hk, ← Sharing.coeff_eq (points_nodup nd le) (L := p k) (by have := hp k; omega) (by omega),
    lw, lp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hm : S[j]! ∈ S := by rw [getElem!_pos S j (by omega)]; exact List.getElem_mem _
  rw [map_get _ _ (by omega), map_get _ _ (by omega), h _ hm, Nat.zero_add, range_map_get _ hk, points, map_get _ _ (by omega), mul_add]

/-- Both runs refuse alike, or both decode from more than 2f senders, and the rows differ by the coefficients. -/
theorem decode_shift (ok : g.s.Ok) {O O' : Oracles} {x z : Prepare.Opened} {columns : List Bytes} {seed : Bytes}
    (hx : 36 * x.session.shape.views = len) (hz : 36 * z.session.shape.views = len) (hw : coins O seed (2 * len) = coins O' seed (2 * len))
    (hp : ∀ k, (p k).natDegree ≤ g.s.f) (pos : 0 < len)
    (h : ∀ l ∈ g.s.parties, sent O x columns l = [] ∧ sent O' z columns l = [] ∨ (sent O' z columns l).length = len ∧
      sent O x columns l = (List.range len).map fun k => (sent O' z columns l)[k]! + (p k).eval (l : Fq)) :
    (∃ e, x.decodeRows O g columns seed = .error e ∧ z.decodeRows O' g columns seed = .error e) ∨
    ∃ X Z, x.decodeRows O g columns seed = .ok X ∧ z.decodeRows O' g columns seed = .ok Z ∧ X.length = g.s.f + 1 ∧ Z.length = g.s.f + 1 ∧
      2 * g.s.f < (g.s.parties.filter (sent O' z columns · ≠ [])).length ∧
      ∀ e < g.s.f + 1, ∀ k < len, (X[e]!)[k]! = (Z[e]!)[k]! + (p k).coeff e := by
  have ex := decodeRows_eq (g := g) O x columns seed
  have ez := decodeRows_eq (g := g) O' z columns seed
  dsimp only at ex ez
  rw [hx, hw, kept_shift ok hp pos h] at ex
  rw [hz] at ez
  have sub := kept_sublist (g := g) (sent O' z columns) (coins O' seed (2 * len)) len
  generalize kept g (sent O' z columns) (coins O' seed (2 * len)) len = S at *
  by_cases c : S.length ≤ 2 * g.s.f
  · exact .inl ⟨_, ex.trans (if_pos c), ez.trans (if_pos c)⟩
  have f1 : 1 ≤ g.s.f := by have := ok.1; unfold Setting.f; omega
  have hl : (S.take (g.s.f + 1)).length = g.s.f + 1 := by rw [List.length_take]; omega
  have lc (rows : List Vals) : (coefficients rows (points (S.take (g.s.f + 1))) 0 len).length = g.s.f + 1 := by
    simp only [coefficients, toCoefficients, points, List.length_map, List.length_range, hl]
  refine .inr ⟨_, _, ex.trans (if_neg c), ez.trans (if_neg c), lc _, lc _, by have := sub.length_le; omega, fun e he k hk => ?_⟩
  refine coefficients_shift ok ((List.take_sublist ..).trans (sub.trans List.filter_sublist)) hl hp (fun l hl => ?_) he hk
  have hm := List.mem_filter.1 (sub.subset (List.mem_of_mem_take hl))
  exact ((h l hm.1).resolve_left fun c => by simpa [c.2] using hm.2).2

end Refine.Freshet.Whole.Vouch
