import NistP.SmallBase.Math.Turn
/-! # Trees of columns, and whole sums in the group -/
namespace NistP.SmallBase
open Finset

section group
variable {G : Type} [AddCommGroup G]

/-- Sums over disjoint sets of the first n points are fine. -/
def Apart (f : ℕ → G) (n : ℕ) : Prop := ∀ S T : Finset ℕ, S.Nonempty → T.Nonempty → Disjoint S T → S ⊆ range n → T ⊆ range n → Fine (∑ m ∈ S, f m) (∑ m ∈ T, f m)

/-- Point o + i is added to point i < k. -/
def fold (f : ℕ → G) (k o i : ℕ) : G := if i < k then f i + f (o + i) else f i

theorem Apart.pair {f : ℕ → G} {n i j} (h : Apart f n) (hi : i < n) (hj : j < n) (e : i ≠ j) : Fine (f i) (f j) := by
  simpa using h {i} {j} (by simp) (by simp) (by simpa) (by simpa) (by simpa)

theorem sum_fold (f : ℕ → G) (k : ℕ) {o} {S : Finset ℕ} (h : S ⊆ range o) : ∑ m ∈ S, fold f k o m = ∑ m ∈ S ∪ (S.filter (· < k)).map (addLeftEmbedding o), f m := by
  rw [sum_union, sum_map, sum_filter, ← sum_add_distrib]
  · exact sum_congr rfl fun m _ => by unfold fold; split <;> simp
  · refine disjoint_left.2 fun x hx hy => ?_
    obtain ⟨y, -, rfl⟩ := mem_map.1 hy
    simpa using h hx

theorem Apart.fold {f : ℕ → G} {k o} (h : Apart f (o + k)) : Apart (fold f k o) o := fun S T hS hT hd sS sT => by
  have mem {S : Finset ℕ} {x} : x ∈ S ∪ (S.filter (· < k)).map (addLeftEmbedding o) ↔ x ∈ S ∨ ∃ y, (y ∈ S ∧ y < k) ∧ o + y = x := by simp
  have sub {S : Finset ℕ} (s : S ⊆ range o) : S ∪ (S.filter (· < k)).map (addLeftEmbedding o) ⊆ range (o + k) := fun x hx => by
    rcases mem.1 hx with e | ⟨y, e, rfl⟩
    · have := mem_range.1 (s e); simp; omega
    · simp [e.2]
  rw [sum_fold f k sS, sum_fold f k sT]
  refine h _ _ (hS.mono subset_union_left) (hT.mono subset_union_left) (disjoint_left.2 fun x a b => ?_) (sub sS) (sub sT)
  rcases mem.1 a with a | ⟨y, a, d⟩ <;> rcases mem.1 b with b | ⟨z, b, e⟩
  · exact disjoint_left.1 hd a b
  · have := mem_range.1 (sS a); omega
  · have := mem_range.1 (sT b); omega
  · obtain rfl : y = z := by omega
    exact disjoint_left.1 hd a.1 b.1

theorem sum_fold_all (f : ℕ → G) {k o} (h : k ≤ o) : ∑ m ∈ range o, fold f k o m = ∑ m ∈ range (o + k), f m := by
  have : (range o).filter (· < k) = range k := by ext; simp; omega
  rw [sum_range_add, ← this, sum_filter, ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by unfold fold; split <;> simp

/-- No addition in the tree of a column of n points fails. -/
def ThinOk : ℕ → (ℕ → G) → ℕ → Prop
  | 0, f, _ => Fine (f 0) (f 1)
  | d + 1, f, n => if n ≤ 2 then Fine (f 0) (f 1) else (∀ i < n / 2, Fine (f i) (f (n - n / 2 + i))) ∧ ThinOk d (fold f (n / 2) (n - n / 2)) (n - n / 2)

theorem Apart.thin : ∀ (d : ℕ) {f : ℕ → G} {n}, Apart f n → 2 ≤ n → ThinOk d f n
  | 0, _, _, h, l => h.pair (by omega) (by omega) (by decide)
  | d + 1, f, n, h, l => by
    rw [ThinOk]; split
    · exact h.pair (by omega) (by omega) (by decide)
    · exact ⟨fun i hi => h.pair (by omega) (by omega) (by omega), Apart.thin d (Apart.fold (by rwa [Nat.sub_add_cancel (by omega)])) (by omega)⟩

/-- The sets of rows whose sums are added in that tree. -/
def meets : ℕ → (ℕ → List ℕ) → ℕ → List (List ℕ × List ℕ)
  | 0, S, _ => [(S 0, S 1)]
  | d + 1, S, n => if n ≤ 2 then [(S 0, S 1)] else
    (List.range (n / 2)).map (fun i => (S i, S (n - n / 2 + i))) ++ meets d (fun i => if i < n / 2 then S i ++ S (n - n / 2 + i) else S i) (n - n / 2)

theorem thinOk_iff (g : ℕ → G) : ∀ (d : ℕ) (S : ℕ → List ℕ) (n : ℕ), ThinOk d (fun i => ((S i).map g).sum) n ↔ ∀ x ∈ meets d S n, Fine (x.1.map g).sum (x.2.map g).sum
  | 0, _, _ => by simp [ThinOk, meets]
  | d + 1, S, n => by
    rw [ThinOk, meets]; split
    · simp
    rw [List.forall_mem_append, ← thinOk_iff g d]
    refine and_congr (by simp) (iff_of_eq (congrArg (ThinOk d · _) (funext fun i => ?_)))
    unfold fold; split <;> simp

/-- No addition in the trees of c columns of n rows fails. -/
def ColsOk (f : ℕ → G) (c n : ℕ) : Prop := 2 ≤ n → ∀ j < c, ∀ x ∈ meets n ([·]) n, Fine (x.1.map fun m => f (c * m + j)).sum (x.2.map fun m => f (c * m + j)).sum

theorem colsOk_iff {f : ℕ → G} {c n} (hn : 2 ≤ n) : ColsOk f c n ↔ ∀ j < c, ThinOk n (fun m => f (c * m + j)) n := by
  simp only [ColsOk, hn, true_imp_iff, ← thinOk_iff, List.map_singleton, List.sum_singleton]

theorem climb_eq (T : ℕ → G) : ∀ (j : ℕ) (R : G), climb T j R = 2 ^ j • R + ∑ i ∈ range j, 2 ^ i • T i
  | 0, R => by simp [climb]
  | j + 1, R => by rw [climb, climb_eq T j, sum_range_succ, pow_succ, mul_smul, smul_add]; abel

theorem climbOk_of {T ρ : ℕ → G} : ∀ j : ℕ, (∀ i < j, ρ i = 2 • ρ (i + 1) + T i ∧ ρ (i + 1) ≠ T i ∧ ρ i ≠ 0) → ClimbOk T j (ρ j)
  | 0, _ => trivial
  | j + 1, h => by
    obtain ⟨e, a, b⟩ := h j (by omega)
    rw [ClimbOk, ← e]
    exact ⟨⟨a, b⟩, climbOk_of j fun i hi => h i (by omega)⟩

end group

variable {K : Type} [Field K] [DecidableEq K] {a b : K} (h2 : (2 : K) ≠ 0)

omit [DecidableEq K] in
theorem nth_eq {ps : List (K × K)} {i} (h : i < ps.length) : (ringOps K).nth ps i = ps[i] := by simp [Ops.nth, h]

theorem Holds.nth {F : K} {f : ℕ → Pt a b} {n ps i} (h : Holds F f n ps) (hi : i < n) : Over F (f i) ((ringOps K).nth ps i) := by
  rw [nth_eq (h.1 ▸ hi)]; exact h.2 i _

theorem Holds.raise {F D : K} {f : ℕ → Pt a b} {n ps} (h : Holds F f n ps) : Holds (F * D) f n (ps.map ((ringOps K).raise · (D ^ 2, D ^ 3))) :=
  ⟨by simp [h.1], fun i hi => List.getElem_map _ ▸ (h.2 i (by simpa using hi)).raise⟩

include h2

theorem thin_spec : ∀ (d : ℕ) (ps : List (K × K)) (z : K), 2 ≤ ps.length → ps.length ≤ d + 2 →
    ∃ D p q, (ringOps K).thin d (ps, z) = ([p, q], z * D) ∧ ∀ (F : K) (f : ℕ → Pt a b), F ≠ 0 → Holds F f ps.length ps → (ThinOk d f ps.length → D ≠ 0) ∧
      (D ≠ 0 → ∃ P Q, Over (F * D) P p ∧ Over (F * D) Q q ∧ P + Q = ∑ m ∈ range ps.length, f m ∧ (ThinOk d f ps.length ↔ Fine P Q)) := by
  have two (d) (p q : K × K) (z : K) : ∃ D p' q', (ringOps K).thin d ([p, q], z) = ([p', q'], z * D) ∧ ∀ (F : K) (f : ℕ → Pt a b), F ≠ 0 → Holds F f 2 [p, q] → (ThinOk d f 2 → D ≠ 0) ∧
      (D ≠ 0 → ∃ P Q, Over (F * D) P p' ∧ Over (F * D) Q q' ∧ P + Q = ∑ m ∈ range 2, f m ∧ (ThinOk d f 2 ↔ Fine P Q)) :=
    ⟨1, p, q, by cases d <;> simp [Ops.thin], fun F f _ h => ⟨fun _ => one_ne_zero, fun _ => ⟨f 0, f 1, by simpa using h.2 0 (by simp), by simpa using h.2 1 (by simp),
      by simp [sum_range_succ], by cases d <;> simp [ThinOk]⟩⟩⟩
  intro d
  induction d with
  | zero => intro ps z l1 l2; obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (l2.antisymm l1); exact two ..
  | succ d ih =>
    intro ps z l1 l2
    by_cases c : ps.length ≤ 2
    · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (c.antisymm l1); exact two ..
    simp only [Ops.thin, ThinOk, if_neg c]
    obtain ⟨k, o, hk, ho, n, ko⟩ : ∃ k o, ps.length / 2 = k ∧ ps.length - k = o ∧ ps.length = o + k ∧ k ≤ o := ⟨_, _, rfl, rfl, by omega, by omega⟩
    rw [hk, ho]
    have lz : ((ps.take k).zip (ps.drop o)).length = k := by simp; omega
    obtain ⟨e, l, H⟩ := adds_spec (a := a) (b := b) h2 false (ps := (ps.take k).zip (ps.drop o)) (List.ne_nil_of_length_pos (by omega)) ((ps.take o).drop k)
    generalize (ringOps K).adds _ _ _ = r at e l H
    simp only [lz, Bool.false_eq_true, if_false, one_mul] at l H
    rw [List.map_fst_zip (by simp; omega), List.map_snd_zip (by simp; omega)] at H
    have ln : (r.1 ++ r.2.1).length = o := by simp [l, e]; omega
    obtain ⟨D, p, q, e', H'⟩ := ih (r.1 ++ r.2.1) (z * r.2.2) (by omega) (by omega)
    rw [ln] at H'
    refine ⟨r.2.2 * D, p, q, by rw [← mul_assoc]; exact e', fun F f hF h => ?_⟩
    obtain ⟨i1, i2⟩ := H F f (fun i => f (o + i)) hF (h.take (by omega)) (by simpa [n] using h.drop o)
    have nx (z : r.2.2 ≠ 0) := H' (F * r.2.2) (fold f k o) (mul_ne_zero hF z) (by
      have := (i2 z).append (e ▸ ((h.take (k := o) (by omega)).drop k).raise (D := r.2.2))
      rw [l, show k + (o - k) = o by omega] at this
      exact this.congr fun i _ => by
        unfold fold; split
        · rfl
        · congr 1; omega)
    refine ⟨fun A => mul_ne_zero (i1.2 A.1) ((nx (i1.2 A.1)).1 A.2), fun z => ?_⟩
    obtain ⟨P, Q, x, y, s, t⟩ := (nx (left_ne_zero_of_mul z)).2 (right_ne_zero_of_mul z)
    exact ⟨P, Q, mul_assoc F .. ▸ x, mul_assoc F .. ▸ y, n ▸ s.trans (sum_fold_all f ko), (and_iff_right (i1.1 (left_ne_zero_of_mul z))).trans t⟩

theorem merge_spec {ps : List (((K × K) × (K × K)) × K)} (hn : 2 ≤ ps.length) :
    ∃ Z, ((ringOps K).merge ps).2 = (Z ^ 2, Z ^ 3) ∧ ((ringOps K).merge ps).1.length = ps.length ∧
      (Z ≠ 0 ↔ ∀ i (h : i < ps.length), ps[i].2 ≠ 0 ∧ ps[i].1.1.1 - ps[i].1.2.1 ≠ 0) ∧
      ∀ F, F * Z ≠ 0 → ∀ i (h : i < ps.length) (P Q : Pt a b), Over (F * ps[i].2) P ps[i].1.1 → Over (F * ps[i].2) Q ps[i].1.2 → Over (F * Z) (P + Q) ((ringOps K).nth ((ringOps K).merge ps).1 i) := by
  have fl {α β γ : Type} (g : α → β → γ) : ∀ (l : List α) (m : List β), (List.zipWith (fun x y => [g x y]) l m).flatten = List.zipWith g l m := fun l => by
    induction l with
    | nil => simp
    | cons x l ih => intro m; cases m <;> simp [ih]
  simp only [Ops.merge, Ops.secants, Ops.dbl, List.zipWith_cons_cons, List.zipWith_nil_right, fl, List.zipWith_map_right, List.zipWith_self,
    show (ringOps K).sub = (· - ·) from rfl, show (ringOps K).add = (· + ·) from rfl, show (ringOps K).mul = (· * ·) from rfl]
  obtain ⟨e, c⟩ := cofactors_spec (h := ps.map fun p => p.2 * (p.1.1.1 - p.1.2.1) + p.2 * (p.1.1.1 - p.1.2.1)) (by simpa)
  generalize (ringOps K).cofactors _ = r at e c
  have hl : r.1.length = ps.length := by simpa using c.length_eq.symm
  refine ⟨r.2, by simp only [Prod.mk.injEq]; constructor <;> ring, by simp [hl], ?_, fun F z i hi P Q x y => ?_⟩
  · simp only [e, Ne, List.prod_eq_zero_iff, List.mem_iff_getElem, List.length_map, List.getElem_map, not_exists, ← two_mul, mul_eq_zero, h2, false_or, not_or]
  have g : r.1[i] * (ps[i].2 * (ps[i].1.1.1 - ps[i].1.2.1) + ps[i].2 * (ps[i].1.1.1 - ps[i].1.2.1)) = r.2 := by simpa using c.get (i := i) (by simpa) (hl ▸ hi)
  have z' := z
  rw [← g, ← two_mul] at z'
  simp only [mul_ne_zero_iff] at z'
  have := Over.secant h2 (mul_ne_zero z'.1 z'.2.2.2.1) (mul_ne_zero z'.2.2.2.2 z'.2.1) x y (mul_comm ..)
  rw [nth_eq (by simp [hl, hi])]
  simp only [List.getElem_zipWith, List.getElem_zip, List.getElem_map]
  convert this using 1
  rw [← g]; ring

/-- STATUS: the denominator of the columns is zero exactly if an addition in their trees fails. -/
theorem cols_spec {c n : ℕ} (hc : 2 ≤ c) (hn : 2 ≤ n) {ps : List (K × K)} (l : ps.length = c * n) :
    ∃ Z, ((ringOps K).cols c ps).2 = (Z ^ 2, Z ^ 3) ∧ ((ringOps K).cols c ps).1.length = c ∧ ∀ (F : K) (f : ℕ → Pt a b), F ≠ 0 → Holds F f (c * n) ps →
      (Z ≠ 0 ↔ ColsOk f c n) ∧ (Z ≠ 0 → Holds (F * Z) (fun j => ∑ m ∈ range n, f (c * m + j)) c ((ringOps K).cols c ps).1) := by
  simp only [Ops.cols, l, Nat.mul_div_cancel_left _ (show 0 < c by omega)]
  have := fun j => thin_spec (a := a) (b := b) h2 n ((List.range n).map fun m => (ringOps K).nth ps (c * m + j)) 1 (by simpa) (by simp)
  choose D p q e H using this
  simp only [show (ringOps K).one = 1 from rfl, e, one_mul, List.length_map, List.length_range] at H ⊢
  obtain ⟨Z, z1, z2, z3, z4⟩ := merge_spec (a := a) (b := b) h2 (ps := (List.range c).map fun j => (((ringOps K).nth [p j, q j] 0, (ringOps K).nth [p j, q j] 1), D j)) (by simpa)
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range, show ∀ j, (ringOps K).nth [p j, q j] 0 = p j from fun _ => rfl,
    show ∀ j, (ringOps K).nth [p j, q j] 1 = q j from fun _ => rfl] at z1 z2 z3 z4 ⊢
  refine ⟨Z, z1, z2, fun F f hF h => ?_⟩
  have k (j) (hj : j < c) := H j F (fun m => f (c * m + j)) hF ⟨by simp, fun m hm => by
    have := Nat.mul_le_mul_left c (show m + 1 ≤ n by simpa [Nat.succ_le_iff] using hm)
    simpa using h.nth (i := c * m + j) (by rw [mul_add] at this; omega)⟩
  rw [z3, colsOk_iff hn]
  refine ⟨forall₂_congr fun j hj => ?_, fun z => ⟨z2, fun j hj => ?_⟩⟩
  · have (d : D j ≠ 0) : (p j).1 - (q j).1 ≠ 0 ↔ ThinOk n (fun m => f (c * m + j)) n := by
      obtain ⟨P, Q, x, y, -, t⟩ := (k j hj).2 d
      rw [← neg_sub, neg_ne_zero]; exact (x.fine_iff (mul_ne_zero hF d) y).trans t.symm
    exact ⟨fun x => (this x.1).1 x.2, fun x => ⟨(k j hj).1 x, (this ((k j hj).1 x)).2 x⟩⟩
  · have hj' := z2 ▸ hj
    obtain ⟨P, Q, x, y, s, -⟩ := (k j hj').2 (z j hj').1
    have := z4 F (mul_ne_zero hF (z3.2 z)) j hj' P Q x y
    rwa [s, nth_eq hj] at this

variable (h3 : (3 : K) ≠ 0)
include h3

/-- STATUS: the denominator of a sum over rows is zero exactly if an addition on the way fails. -/
theorem rowsSum_spec {c n : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (q : K × K) {ps : List (K × K)} (l : ps.length = c * n) :
    ∃ E r, (ringOps K).rowsSum c q ps = (r, E ^ 2, E ^ 3) ∧ ∀ (F : K) (f : ℕ → Pt a b) (R : Pt a b), F ≠ 0 → Holds F f (c * n) ps → Over F R q →
      let T j := ∑ m ∈ range n, f (c * m + j)
      (E ≠ 0 ↔ ColsOk f c n ∧ ClimbOk T c R) ∧ (E ≠ 0 → Over (F * E) (climb T c R) r) := by
  have one : ((ringOps K).one, (ringOps K).one) = ((1 : K) ^ 2, (1 : K) ^ 3) := by simp [ringOps]
  unfold Ops.rowsSum
  rw [one]
  rcases hn.eq_or_lt with rfl | hn
  · rw [mul_one] at l ⊢
    obtain ⟨D, r, e, H⟩ := chainUp_spec (a := a) (b := b) h2 h3 false q (E := 1) (fun _ => rfl) (ts := ps) (List.ne_nil_of_length_pos (by omega))
    refine ⟨1 * D, r, by rw [if_pos l, e], fun F f R hF h o => ?_⟩
    simpa [l, ColsOk] using H F R f (by simpa) (by simpa) (l ▸ h)
  obtain ⟨Z, z1, z2, z3⟩ := cols_spec (a := a) (b := b) h2 hc hn l
  rw [if_neg (by nlinarith)]
  generalize (ringOps K).cols c ps = t at z1 z2 z3
  obtain ⟨D, r, e, H⟩ := chainUp_spec (a := a) (b := b) h2 h3 false ((ringOps K).raise q t.2) (E := 1) (fun _ => rfl) (ts := t.1) (List.ne_nil_of_length_pos (by omega))
  refine ⟨Z * D, r, by simp only [e]; simp only [z1, Ops.raise, ringOps, mul_pow, one_mul], fun F f R hF h o => ?_⟩
  obtain ⟨y1, y2⟩ := z3 F f hF h
  have k (z : Z ≠ 0) := H (F * Z) R _ (by simp [hF, z]) (by simpa [z1] using o.raise) (z2 ▸ y2 z)
  simp only [z2, one_mul, mul_assoc] at k
  exact ⟨by rw [mul_ne_zero_iff, ← y1]; exact and_congr_right fun z => (k z).1, fun z => (k (left_ne_zero_of_mul z)).2 (right_ne_zero_of_mul z)⟩

/-- STATUS: the same for a sum in which the lowest columns of a single table take those of the rows. -/
theorem bothSum_spec {c n : ℕ} (hc : 2 ≤ c) (hn : 2 ≤ n) {ps ks : List (K × K)} (l : ps.length = c * n) (lk : c < ks.length) (q : K × K) (F : K) :
    ∃ D r, (ringOps K).bothSum c ps q (F ^ 2, F ^ 3) ks = (r, (F * D) ^ 2, (F * D) ^ 3) ∧ ∀ (f g : ℕ → Pt a b) (R : Pt a b), F ≠ 0 → Holds 1 f (c * n) ps → Holds F g ks.length ks → Over F R q →
      let T j := ∑ m ∈ range n, f (c * m + j)
      let top j := g (c + j)
      (D ≠ 0 ↔ ColsOk f c n ∧ (∀ j < c, Fine (T j) (g j)) ∧ ClimbOk top (ks.length - c) R ∧ ClimbOk (fun j => T j + g j) c (climb top (ks.length - c) R)) ∧
        (D ≠ 0 → Over (F * D) (climb g ks.length R + ∑ j ∈ range c, 2 ^ j • T j) r) := by
  obtain ⟨Z, z1, z2, z3⟩ := cols_spec (a := a) (b := b) h2 hc hn l
  simp only [Ops.bothSum, show ((ringOps K).one, (ringOps K).one) = ((1 : K) ^ 2, (1 : K) ^ 3) by simp [ringOps]]
  generalize (ringOps K).cols c ps = t at z1 z2 z3
  rw [z1]
  set zs := (t.1.map ((ringOps K).raise · (F ^ 2, F ^ 3))).zip ((ks.take c).map ((ringOps K).raise · (Z ^ 2, Z ^ 3))) with hz
  have lz : zs.length = c := by simp [hz, z2, lk.le]
  obtain ⟨e, ll, H⟩ := adds_spec (a := a) (b := b) h2 false (ps := zs) (List.ne_nil_of_length_pos (by omega)) [(Z ^ 2, Z ^ 3)]
  generalize (ringOps K).adds _ _ _ = u at e ll H
  simp only [lz, Bool.false_eq_true, if_false, one_mul] at ll H
  rw [hz, List.map_fst_zip (by simp [z2, lk.le]), List.map_snd_zip (by simp [z2])] at H
  obtain ⟨D, r, e1, H1⟩ := chainUp_spec (a := a) (b := b) h2 h3 false q (E := 1) (fun _ => rfl) (ts := ks.drop c) (List.ne_nil_of_length_pos (by simp; omega))
  have ez : (ringOps K).nth u.2.1 0 = ((Z * u.2.2) ^ 2, (Z * u.2.2) ^ 3) := by simp only [e, Ops.nth, Ops.raise, ringOps, mul_pow]; rfl
  obtain ⟨D', r', e2, H2⟩ := chainUp_spec (a := a) (b := b) h2 h3 true ((ringOps K).raise r ((Z * u.2.2) ^ 2, (Z * u.2.2) ^ 3)) (E := 1 * D) nofun (ts := u.1)
    (List.ne_nil_of_length_pos (by omega))
  refine ⟨Z * u.2.2 * (D * D'), r', by simp only [e1, ez, e2]; simp only [Ops.raise, ringOps, Prod.mk.injEq, true_and]; constructor <;> ring, fun f g R f0 hf hg o => ?_⟩
  obtain ⟨y1, y2⟩ := z3 1 f one_ne_zero hf
  have s (z0 : Z ≠ 0) := H (F * Z) _ g (mul_ne_zero f0 z0) (by simpa [mul_comm] using (y2 z0).raise (D := F)) (hg.take lk.le).raise
  obtain ⟨a0, a1⟩ := H1 F R _ (by simpa) (by simpa) (by simpa using hg.drop c)
  have w (z0 u0) (d0 : D ≠ 0) := H2 (F * (Z * u.2.2)) _ _ (by simp [*]) (by convert (a1 d0).raise (D := Z * u.2.2) using 1; ring)
    (mul_assoc F .. ▸ ((s z0).2 u0).congr (g := fun j => ∑ m ∈ range n, f (c * m + j) + g j) fun i hi => (if_pos (ll ▸ hi)).symm)
  simp only [List.length_drop, ll, mul_ne_zero_iff, and_assoc] at a0 w ⊢
  refine ⟨by rw [← y1, ← a0]; exact and_congr_right fun z0 => by rw [← (s z0).1]; exact and_congr_right fun u0 => and_congr_right fun d0 => (w z0 u0 d0).1, fun ⟨z0, u0, d0, d1⟩ => ?_⟩
  convert (w z0 u0 d0).2 d1 using 1
  · ring
  obtain ⟨v, hv⟩ : ∃ v, ks.length = c + v := ⟨_, (Nat.add_sub_cancel' lk.le).symm⟩
  simp only [climb_eq, hv, Nat.add_sub_cancel_left, sum_range_add, smul_add, sum_add_distrib, smul_sum (s := range v), pow_add, mul_smul]
  abel

end NistP.SmallBase
