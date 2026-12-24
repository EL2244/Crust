import Refine.MoulinMajority.Proof.Fold.Extend
import Refine.MoulinMajority.Proof.Fold.FirstFold
open Moulin MoulinMajority MoulinMajority.Check
/-! # The products of the first fold -/
noncomputable section
namespace Refine.Moulin.Fold
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
open Refine.Moulin.Check Refine.Moulin.Eng
variable {P : Plan} {c : relations.Claim} {w r : Kp} {M : MClaim}

theorem get_drop {α : Type} [Inhabited α] (l : List α) (a i : ℕ) : (l.drop a)[i]! = l[a + i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]
theorem vec_set_val {T : Type} (v : alloc.vec.Vec T) (i : ℕ) (s : List T) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
theorem get_patch {α : Type} [Inhabited α] (l s : List α) (a p : ℕ) (h : a + s.length ≤ l.length) :
    (l.setSlice! a s)[p]! = if a ≤ p ∧ p < a + s.length then s[p - a]! else l[p]! := by
  split
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · exact List.getElem!_setSlice!_same _ _ _ _ (by omega)
/-- The products of a row that go to value u: column i of x times column i of y. -/
def rowSum (a : ℕ → Fp) (u n : ℕ) : Fp := ∑ x ∈ range n, if x % 8 = u then a x * a (64 + x / 8) else 0
theorem rowSum_all (a : ℕ → Fp) {u : ℕ} (hu : u < 8) : rowSum a u 64 = ∑ i ∈ range 8, a (8 * i + u) * a (64 + i) := by
  interval_cases u <;> simp [rowSum, sum_range_succ]
theorem add_row {sums : Slice U128} {row : Slice U64} {k : ℕ} {g a : ℕ → Fp} (hs : SumsAt sums.val 0 k g) (hk : k + 64 < 2 ^ 20)
    (hl : row.val.length = 72) (hr : ∀ c < 72, Near 34 row.val[c]! (a c)) {n : Usize} (en : n.val = 64) :
    fold.add_rows_loop0_loop0 ⟨0#usize, n⟩ sums row ⦃ s => s.val.length = sums.val.length ∧
      SumsAt s.val 0 (k + 64) fun u => g u + ∑ i ∈ range 8, a (8 * i + u) * a (64 + i) ⦄ := by
  have d8 := d_val; have c8 := columns_val
  unfold fold.add_rows_loop0_loop0
  refine span_loop _ (fun m (s : Slice U128) => s.val.length = sums.val.length ∧ SumsAt s.val 0 (k + m) fun u => g u + rowSum a u m)
    _ _ _ _ (by simp) ⟨rfl, hs.mono le_rfl fun u _ => by simp [rowSum]⟩ ?_ ?_
  · rintro m it it' s - hm e ⟨a1, a2⟩
    have l8 := a2.1
    simp only [fold.add_rows_loop0_loop0.body, e, Std.lift, bind_tc_ok]
    step as ⟨u, eu⟩
    rw [d8] at eu
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [d8, c8] at e4; rw [d8] at e5
    step as ⟨i6, e6⟩
    step as ⟨z, ez⟩
    have hy := hr m.val (by omega); have hz := hr i6.val (by omega)
    rw [getElem!_pos _ _ (by omega), ← ey] at hy
    rw [getElem!_pos _ _ (by omega), ← ez] at hz
    have small : y.val * z.val ≤ 2 ^ 100 := (Nat.mul_le_mul hy.1 hz.1).trans (by decide)
    step with U128.mul_spec (x := UScalar.cast .U128 y) (y := UScalar.cast .U128 z) (by
      rw [wide64, wide64]; exact small.trans (by simp [U128.max, U128.numBits])) as ⟨t, et⟩
    rw [wide64, wide64] at et
    step as ⟨u', eu'⟩
    obtain rfl : u' = u := UScalar.eq_of_val_eq (by rw [eu', d8, eu])
    step as ⟨s', es⟩
    have old := a2.2 u'.val (by omega)
    rw [Nat.zero_add, getElem!_pos _ _ (by omega), ← ex] at old
    have sum := wrap_add x t (by have := old.1; nlinarith)
    refine ⟨_, rfl, by simp [es, a1], by simp [es]; omega, fun v hv => ?_⟩
    rw [Nat.zero_add, es, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    beta_reduce
    rw [rowSum, sum_range_succ, ← rowSum]
    by_cases same : v = u'.val
    · subst same
      rw [if_pos rfl, if_pos eu.symm, sum]
      exact ⟨by have := old.1; nlinarith, by rw [Nat.cast_add, old.2, et, Nat.cast_mul, hy.2, hz.2, e6, e4, e5, add_assoc]⟩
    · have := a2.2 v hv
      rw [Nat.zero_add] at this
      rw [if_neg same, if_neg (by omega), add_zero]
      exact ⟨this.1.trans (Nat.mul_le_mul_right _ (by omega)), this.2⟩
  · rintro it it' s e ⟨a1, a2⟩
    simp only [fold.add_rows_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, (en ▸ a2).mono le_rfl fun u hu => by rw [rowSum_all a hu]⟩
theorem add_rows_spec {sums : Slice U128} {rows : Slice U64} {n k : ℕ} {g a : ℕ → ℕ → Fp} (hl : rows.val.length = 72 * n)
    (ls : sums.val.length = 8 * n) (hs : ∀ j < n, SumsAt sums.val (8 * j) k (g j)) (hk : k + 64 < 2 ^ 20) (hr : RowsAt rows.val 0 n 34 a) :
    fold.add_rows sums rows ⦃ s => s.val.length = 8 * n ∧
      ∀ j < n, SumsAt s.val (8 * j) (k + 64) fun u => g j u + ∑ i ∈ range 8, a j (8 * i + u) * a j (64 + i) ⦄ := by
  have d8 := d_val; have c8 := columns_val
  have := rows.property; have := sums.property
  unfold fold.add_rows fold.add_rows_loop0
  simp only [row_eq, bind_tc_ok]
  step as ⟨m, em⟩
  have em : m.val = n := by rw [em, Slice.len_val]; simp [hl]
  refine span_loop _ (fun m (s : Slice U128) => s.val.length = 8 * n ∧ ∀ j < n, if j < m then
    SumsAt s.val (8 * j) (k + 64) fun u => g j u + ∑ i ∈ range 8, a j (8 * i + u) * a j (64 + i) else SumsAt s.val (8 * j) k (g j))
    _ _ _ _ (by simp) ⟨ls, fun j hj => by simpa using hs j hj⟩ ?_ ?_
  · rintro j it it' s - hj e ⟨a1, a2⟩
    simp only [fold.add_rows_loop0.body, e, row_eq, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [d8] at ei e2
    step as ⟨t, back, t1, t2, t3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i7, e7⟩
    step as ⟨row, r1, r2⟩
    step as ⟨i8, e8⟩
    replace t2 : t.val.length = 8 := t2.trans (by omega)
    have now := (if_neg (Nat.lt_irrefl _)).mp (a2 j.val (by omega))
    refine spec_bind (add_row (k := k) (g := g j.val) (a := a j.val) ⟨by omega, fun u hu => ?_⟩ hk (r2.trans (by omega)) (fun u hu => ?_)
      (by rw [e8, d8, c8])) fun t' ⟨b1, b2⟩ => (spec_ok _).2 ⟨_, rfl, by rw [t3]; simp [a1], fun q hq => ?_⟩
    · rw [t1, List.getElem!_slice _ _ _ _ (by omega), ei, Nat.zero_add]; exact now.2 u hu
    · rw [r1, List.getElem!_slice _ _ _ _ (by omega), e4]; simpa using hr j.val (by omega) u hu
    · have at_ (p) := get_patch s.val t'.val i.val p (by omega)
      rw [t3, Slice.setSlice!_val]
      by_cases same : q = j.val
      · subst same
        rw [if_pos (by omega)]
        exact ⟨by simp; omega, fun u hu => by rw [at_, if_pos (by omega), ei, Nat.add_sub_cancel_left]; simpa using b2.2 u hu⟩
      · have := a2 q hq
        split_ifs at this ⊢ <;> first | omega | exact this.keep (by simp) fun u hu => by rw [at_, if_neg (by omega)]
  · rintro it it' s e ⟨a1, a2⟩
    simp only [fold.add_rows_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, fun j hj => (if_pos (em ▸ hj)).mp (a2 j hj)⟩

/-- The row of the next eight entries from place p on, of which count are left: the values of each x, and then each y. -/
def cols (c : relations.Claim) (M : MClaim) (p count x : ℕ) : Fp :=
  if x < 64 then (if x / 8 < count then part (M.x (p + x / 8)) (x % 8) else 0) else if x - 64 < count then yOf c (p + (x - 64)) else 0
theorem near_of {x : U64} {v : Fp} (h : IsP x v) : Near 1 x v := ⟨by have := h.1; unfold FpOk at this; omega, h.2⟩
theorem column_spec (row : Slice U64) (hl : row.val.length = 72) (i : Usize) (hi : i.val < 8) {wt : K} {x : U64} {s : Kp} {u : Fp}
    (hw : KIs wt s) (hx : IsP x u) : fold.gather_loop0_loop0 ⟨0#usize, suite.D⟩ row i wt x ⦃ o => o.val.length = 72 ∧
      ∀ q, if q / 8 = i.val then Near 1 o.val[q]! (part (u • s) (q % 8)) else o.val[q]! = row.val[q]! ⦄ := by
  have d8 := d_val
  have hw' := kis_iff.1 hw
  unfold fold.gather_loop0_loop0
  refine span_loop _ (fun n (o : Slice U64 × K) => o.2 = wt ∧ o.1.val.length = 72 ∧
    ∀ q, if q / 8 = i.val ∧ q % 8 < n then Near 1 o.1.val[q]! (part (u • s) (q % 8)) else o.1.val[q]! = row.val[q]!) _ _ _ _
    (by simp) ⟨rfl, hl, fun q => by simp⟩ ?_ ?_
  · rintro n it it' ⟨o, _⟩ - hn e ⟨rfl, a1, a2⟩
    dsimp only at a1 a2
    simp only [fold.gather_loop0_loop0.body, e, field.Fp.value, bind_tc_ok]
    step with tab_array _ n hw' as ⟨f, hf⟩
    step with fp_mul hf hx as ⟨g, hg⟩
    step as ⟨j, ej⟩
    rw [d8] at ej hn
    step as ⟨j1, ej1⟩
    step as ⟨o', eo⟩
    refine ⟨_, rfl, rfl, by simp [eo, a1], fun q => ?_⟩
    dsimp only
    rw [eo, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    by_cases same : q = j1.val
    · rw [if_pos (by omega), if_pos same, part_smul, mul_comm, show q % 8 = n.val by omega]; exact near_of hg
    · rw [if_neg same]; have := a2 q; split_ifs at this ⊢ <;> first | exact this | omega
  · rintro it it' ⟨o, _⟩ e ⟨-, a1, a2⟩
    simp only [fold.gather_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, a1, fun q => by simpa [d8, Nat.mod_lt] using a2 q⟩
theorem gather_spec (hc : ClaimIs c w r M) {mat : Matrix8} (hm : StepIs mat r) (row : Slice U64) (hl : row.val.length = 72)
    {a : relations.Reader} {p : ℕ} (ha : ReaderIs c w r 1 a p) (hp : p + 8 < 2 ^ 31) (count : Usize) :
    fold.gather row c a mat count ⦃ o => o.1.val.length = 72 ∧ (∀ x < 72, Near 1 o.1.val[x]! (cols c M p count.val x)) ∧
      ReaderIs c w r 1 o.2 (p + min count.val 8) ⦄ := by
  have d8 := d_val; have c8 := columns_val
  unfold fold.gather fold.gather_loop0
  refine span_loop _ (fun n (o : Slice U64 × relations.Reader) => o.1.val.length = 72 ∧
    (∀ x < 72, (if x < 64 then x / 8 else x - 64) < n → Near 1 o.1.val[x]! (cols c M p count.val x)) ∧
    ReaderIs c w r 1 o.2 (p + min count.val n)) _ _ _ _ (by simp) ⟨hl, fun x _ h => by simp at h, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨o, b⟩ - hi e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    rw [c8] at hi
    simp only [fold.gather_loop0.body, e, field.Fp.value, bind_tc_ok]
    refine spec_bind (Pₘ := fun t => ReaderIs c w r 1 t.1 (p + min count.val (i.val + 1)) ∧
      IsP t.2.2.2 (if i.val < count.val then yOf c (p + i.val) else 0) ∧
      ∃ s u, KIs t.2.1 s ∧ IsP t.2.2.1 u ∧ u • s = if i.val < count.val then M.x (p + i.val) else 0) ?_ ?_
    · split
      · next lt =>
        have lt : i.val < count.val := lt
        rw [min_eq_right lt.le] at a3
        refine spec_bind (read_spec hc a3 (by omega) hm) ?_
        rintro ⟨t, b'⟩ ⟨b1, b2, s, u, b3, b4, b5⟩
        exact (spec_ok _).2 ⟨by rw [min_eq_right lt]; exact b1, by rw [if_pos lt]; exact b2, s, u, b3, b4, by rw [if_pos lt, b5, one_mul]⟩
      · next ge =>
        have ge : ¬ i.val < count.val := ge
        step as ⟨z, hz⟩
        exact ⟨by rwa [min_eq_left (by omega)] at a3 ⊢, by rw [if_neg ge]; exact isP_zero, 0, 0, hz, isP_zero, by simp [ge]⟩
    rintro ⟨b', wt, x, y⟩ ⟨b1, b2, s, u, b3, b4, b5⟩
    dsimp only at b1 b2 b3 b4 b5
    step with column_spec o a1 i hi b3 b4 as ⟨o1, c1, c2⟩
    step as ⟨j, ej⟩
    rw [d8, c8] at ej
    step as ⟨j1, ej1⟩
    step as ⟨o2, eo⟩
    refine ⟨_, rfl, by simp [eo, c1], fun q hq h => ?_, b1⟩
    dsimp only
    rw [eo, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
    have c2 := c2 q
    by_cases last : q = j1.val
    · rw [if_pos last, cols, if_neg (by omega), show q - 64 = i.val by omega]; exact near_of b2
    · rw [if_neg last]
      by_cases same : q / 8 = i.val
      · rw [if_pos same, b5] at c2
        rw [cols, if_pos (by omega), same]
        split <;> rename_i lt <;> simpa [lt, part_zero] using c2
      · rw [(if_neg same).mp c2]; exact a2 q hq (by split_ifs at h ⊢ <;> omega)
  · rintro it it' ⟨o, b⟩ e ⟨a1, a2, a3⟩
    simp only [fold.gather_loop0.body, e, bind_tc_ok]
    rw [c8] at a2 a3
    exact ⟨_, rfl, a1, fun x hx => a2 x hx (by split_ifs <;> omega), a3⟩
theorem fill_spec (hP : Sized P) {N : ℕ} (hN : N ≤ P.k2) (hc : ClaimIs c w r M) {mat : Matrix8} (hm : StepIs mat r) (k1 k2 pass : Usize) (e1 : k1.val = P.k1)
    (e2 : k2.val = N) (hp : 8 * pass.val ≤ N) {rows : alloc.vec.Vec U64} (hl : rows.val.length = 72 * P.k1)
    {readers : alloc.vec.Vec relations.Reader} (hr : Tab (fun a j => ReaderIs c w r 1 a (j * N + 8 * pass.val)) readers.val P.k1 id) :
    fold.first_products_loop0_loop0 ⟨0#usize, k1⟩ c k2 mat readers rows pass ⦃ o => o.2.val.length = 72 * P.k1 ∧
      RowsAt o.2.val 0 P.k1 1 (fun j => cols c M (j * N + 8 * pass.val) (N - 8 * pass.val)) ∧
      Tab (fun a j => ReaderIs c w r 1 a (j * N + min N (8 * (pass.val + 1)))) o.1.val P.k1 id ⦄ := by
  obtain ⟨h1, h0, h13, h25⟩ := bounds hP
  have c8 := columns_val
  unfold fold.first_products_loop0_loop0
  refine span_loop _ (fun n (o : alloc.vec.Vec relations.Reader × alloc.vec.Vec U64) => o.2.val.length = 72 * P.k1 ∧
    RowsAt o.2.val 0 n 1 (fun j => cols c M (j * N + 8 * pass.val) (N - 8 * pass.val)) ∧
    Tab (fun a j => ReaderIs c w r 1 a (j * N + if j < n then min N (8 * (pass.val + 1)) else 8 * pass.val)) o.1.val P.k1 id)
    _ _ _ _ (by simp) ⟨hl, nofun, by simpa using hr⟩ ?_ ?_
  · rintro j it it' ⟨rs, v⟩ - hj e ⟨a1, a2, a3⟩
    dsimp only at a1 a2 a3
    have := a3.len
    have pl : j.val * N ≤ P.k1 * P.k2 := Nat.mul_le_mul (by omega) hN
    simp only [fold.first_products_loop0_loop0.body, e, row_eq, secret_deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, f1⟩
    step as ⟨i2, f2⟩
    step as ⟨i4, f4⟩
    step as ⟨s, back, s1, s2, s3⟩
    step as ⟨a, back', ea, eb⟩
    step as ⟨i5, f5⟩
    rw [c8] at f5
    step as ⟨i6, f6⟩
    have ha := a3.2 j.val (by omega)
    simp only [id, Nat.lt_irrefl, if_false] at ha
    rw [← ea] at ha
    refine spec_bind (gather_spec hc hm s (s2.trans (by omega)) ha (by omega) i6) ?_
    rintro ⟨s', a'⟩ ⟨b1, b2, b3⟩
    dsimp only at b1 b2 b3
    have at_ (p) := get_patch v.val s'.val i1.val p (by omega)
    refine (spec_ok _).2 ⟨_, rfl, by dsimp only; rw [s3]; simp [a1], fun q hq x hx => ?_, ?_⟩
    · dsimp only
      rw [s3, vec_set_val, at_]
      by_cases same : q = j.val
      · rw [if_pos (by omega), show 72 * (0 + q) + x - i1.val = x by omega, same, ← show i6.val = N - 8 * pass.val by omega]
        exact b2 x hx
      · rw [if_neg (by omega)]; exact a2 q (by omega) x hx
    · dsimp only
      rw [eb, alloc.vec.Vec.set_val_eq]
      refine ⟨by simpa using this, fun b hb => ?_⟩
      rw [List.getElem_set]
      split
      · next same =>
        subst same
        simp only [id, Nat.lt_succ_self, if_true]
        rwa [show j.val * N + min N (8 * (pass.val + 1)) = j.val * N + 8 * pass.val + min i6.val 8 by omega]
      · next other =>
        have := a3.2 b (by simpa using hb)
        simp only [id] at this ⊢
        have e : b < j.val + 1 ↔ b < j.val := by omega
        simp only [e]
        exact this
  · rintro it it' ⟨rs, v⟩ e ⟨a1, a2, a3⟩
    simp only [fold.first_products_loop0_loop0.body, e, bind_tc_ok]
    rw [e1] at a2 a3
    exact ⟨_, rfl, a1, a2, a3.1, fun j hj => by simpa [a3.len ▸ hj] using a3.2 j hj⟩

/-- The value at the point e of the polynomial through the values f at the even powers. -/
def via (P : Plan) (e : Fp) (f : ℕ → Fp) : Fp := ∑ l ∈ range P.k1, weightAt (range P.k1) P.second.at l e * f l
theorem via_at {j : ℕ} (hj : j < P.k1) (f : ℕ → Fp) : via P (P.second.at j) f = f j :=
  Chk.through_at (K := Fp) (second_inj P) f (mem_range.2 hj)
/-- The product at entry i of the pieces, in value u. -/
def term (P : Plan) (c : relations.Claim) (M : MClaim) (N : ℕ) (e : Fp) (u i : ℕ) : Fp :=
  via P e (fun l => part (M.x (l * N + i)) u) * via P e fun l => yOf c (l * N + i)
theorem part_H (hc : ClaimIs c w r M) (N : ℕ) (e : Fp) (u : ℕ) :
    part (({ P.second with size := N } : Fold).H M (algebraMap Fp Kp e)) u = ∑ i ∈ range N, term P c M N e u i := by
  rw [Fold.H, part_sum]
  refine sum_congr rfl fun i _ => ?_
  have e2 : ({ P.second with size := N } : Fold).ext M.y (algebraMap Fp Kp e) i = algebraMap Fp Kp (via P e fun l => yOf c (l * N + i)) := by
    rw [Fold.ext, ← Chk.through_map, via, map_sum]
    exact sum_congr rfl fun l _ => by rw [map_mul, Algebra.smul_def, ← y_eq hc]; rfl
  rw [e2, mul_comm, ← Algebra.smul_def, part_smul, mul_comm, Fold.ext, ← Chk.through_map]
  unfold MoulinMajority.Check.through
  rw [part_sum]
  congr 1
  exact sum_congr rfl fun l _ => part_smul ..
theorem pass_sum {N p u : ℕ} (hp : 8 * p ≤ N) (hu : u < 8) (e : Fp) : ∑ i ∈ range (min N (8 * p)), term P c M N e u i +
    ∑ i ∈ range 8, via P e (fun l => cols c M (l * N + 8 * p) (N - 8 * p) (8 * i + u)) *
      via P e (fun l => cols c M (l * N + 8 * p) (N - 8 * p) (64 + i)) = ∑ i ∈ range (min N (8 * (p + 1))), term P c M N e u i := by
  rw [min_eq_right hp, show min N (8 * (p + 1)) = 8 * p + min (N - 8 * p) 8 by omega, sum_range_add]
  congr 1
  refine (sum_subset (range_subset_range.2 (min_le_right ..)) fun i hi h => ?_).symm.trans (sum_congr rfl fun i hi => ?_)
  · have := mem_range.1 hi
    have : ¬ i < N - 8 * p := by simp at h; omega
    simp [via, cols, this]
  · have := mem_range.1 hi
    simp only [cols, term, show 8 * i + u < 64 by omega, show (8 * i + u) / 8 = i by omega, show (8 * i + u) % 8 = u by omega,
      show i < N - 8 * p by omega, show ¬ 64 + i < 64 by omega, Nat.add_sub_cancel_left, if_true, if_false, Nat.add_assoc]

theorem first_products (hP : Sized P) {N : ℕ} (hN : N ≤ P.k2) {ks : Array Usize 2#usize} (hk : ks.val.map (·.val) = [P.k1, N])
    (hc : ClaimIs c w r M) : fold.first_products ks c ⦃ h => Tab KIs h.val (2 * P.k1 - 2) fun m =>
      ({ P.second with size := N } : Fold).H M (algebraMap Fp Kp (P.second.at (m + 1))) ⦄ := by
  obtain ⟨h1, h0, h13, h25⟩ := bounds hP
  have d8 := d_val; have c8 := columns_val
  have kN : P.k1 * N ≤ P.k1 * P.k2 := Nat.mul_le_mul_left _ hN
  obtain ⟨a, b, eks⟩ := List.length_eq_two.1 ks.property
  obtain ⟨ea, eb⟩ : a.val = P.k1 ∧ b.val = N := by simpa [eks] using hk
  unfold fold.first_products
  step as ⟨k1, e1⟩
  step as ⟨k2, e2⟩
  simp only [eks] at e1 e2
  obtain rfl : k1 = a := e1
  obtain rfl : k2 = b := e2
  simp only [row_eq, secret_new, bind_tc_ok]
  step with table_spec k1 (by omega) (by omega) as ⟨table, ht⟩
  rw [ea] at ht
  refine spec_bind (step_spec hc) fun mat hm => ?_
  step as ⟨one, ho⟩
  step with k_elem as ⟨ones, eo⟩
  have hones : Tab KIs ones.val P.k1 fun _ => 1 := by rw [eo, ea]; exact Tab.replicate fun _ _ => ho
  step with readers_spec hc k2 hones.deref (by rw [eb, mul_comm]; omega) as ⟨readers, hrd⟩
  step as ⟨i1, f1⟩
  step as ⟨rows, _, lr⟩
  replace lr : rows.val.length = 72 * P.k1 := lr.trans (by omega)
  step as ⟨i2, f2⟩
  rw [d8] at f2
  step with Usize.mul_spec (x := i2) (y := k1) (by rw [f2]; scalar_tac) as ⟨i3, f3⟩
  rw [f2, ea] at f3
  step as ⟨v, ev, lv⟩
  replace lv : v.val.length = 16 * P.k1 := lv.trans f3
  step as ⟨J, eJ⟩
  rw [eb, c8, ceilDiv] at eJ
  refine spec_bind (Pₘ := fun s => s.val.length = 16 * P.k1 ∧ ∀ j < 2 * P.k1, SumsAt s.val (8 * j) (64 * J.val)
    fun u => ∑ i ∈ range N, term P c M N (P.second.at j) u i) ?_ fun sums ⟨ls, hs⟩ => ?_
  · unfold fold.first_products_loop0
    refine span_loop _ (fun p (s : alloc.vec.Vec relations.Reader × alloc.vec.Vec U64 × alloc.vec.Vec U128) =>
      Tab (fun a j => ReaderIs c w r 1 a (j * N + min N (8 * p))) s.1.val P.k1 id ∧ s.2.1.val.length = 72 * P.k1 ∧
      s.2.2.val.length = 16 * P.k1 ∧ ∀ j < 2 * P.k1, SumsAt s.2.2.val (8 * j) (64 * p)
        fun u => ∑ i ∈ range (min N (8 * p)), term P c M N (P.second.at j) u i) _ _ _ _ (Nat.zero_le _)
      ⟨by simpa [eb] using hrd, lr, lv, fun j hj => ⟨by dsimp only; omega, fun u hu => ?_⟩⟩ ?_ ?_
    · dsimp only; rw [ev, List.getElem!_replicate _ (by omega)]; simp
    · rintro p it it' ⟨rs, rw', s⟩ - hp e ⟨a1, a2, a3, a4⟩
      dsimp only at a1 a2 a3 a4
      have p8 : 8 * p.val ≤ N := by omega
      rw [min_eq_right p8] at a1
      simp only [fold.first_products_loop0.body, e, secret_deref, secret_deref_mut, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok,
        Std.uncurry_apply_pair]
      refine spec_bind (fill_spec hP hN hc hm k1 k2 p ea eb p8 a2 a1) ?_
      rintro ⟨rs1, rows1⟩ ⟨b1, b2, b3⟩
      dsimp only at b1 b2 b3
      step as ⟨i, ei⟩
      rw [d8, ea] at ei
      step as ⟨low, back, c1, c2, c3⟩
      replace c2 : low.val.length = 8 * P.k1 := c2.trans ei
      refine spec_bind (add_rows_spec (n := P.k1) (k := 64 * p.val) (rows := rows1.deref)
        (a := fun j x => via P (P.second.at j) fun l => cols c M (l * N + 8 * p.val) (N - 8 * p.val) x)
        (g := fun j u => ∑ i ∈ range (min N (8 * p.val)), term P c M N (P.second.at j) u i) (by rw [deref_val, b1]) c2
        (fun j hj => ⟨by omega, fun u hu => ?_⟩) (by omega) fun j hj x hx => ?_) fun low' ⟨d1, d2⟩ => ?_
      · rw [c1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]; exact (a4 j (by omega)).2 u hu
      · beta_reduce; rw [deref_val, via_at hj]; exact (b2 j hj x hx).mono (by decide)
      refine spec_bind (extend_spec (P := P) (table := table.deref) (by rwa [TableIs, deref_val]) _ k1 ea b1 b2) fun rows2 ⟨g1, g2⟩ => ?_
      step as ⟨i', ei'⟩
      rw [d8, ea] at ei'
      have l1 : (back low').val.length = 16 * P.k1 := by rw [c3, List.length_setSlice!, a3]
      have at1 (q : ℕ) : (back low').val[q]! = if 0 ≤ q ∧ q < 0 + low'.val.length then low'.val[q - 0]! else s.val[q]! := by
        rw [c3, get_patch _ _ _ q (by omega)]
      generalize back low' = s1 at *
      step as ⟨high, back', k1', k2', k3'⟩
      replace k2' : high.val.length = 8 * P.k1 := by rw [k1', List.length_drop]; omega
      refine spec_bind (add_rows_spec (n := P.k1) (k := 64 * p.val)
        (a := fun j x => via P (P.second.at (P.k1 + j)) fun l => cols c M (l * N + 8 * p.val) (N - 8 * p.val) x)
        (g := fun j u => ∑ i ∈ range (min N (8 * p.val)), term P c M N (P.second.at (P.k1 + j)) u i) (by rw [deref_val]; exact g1) k2'
        (fun j hj => ⟨by omega, fun u hu => ?_⟩) (by omega) fun j hj x hx => ?_) fun high' ⟨d3, d4⟩ => ?_
      · rw [k1', get_drop, at1, if_neg (by omega), show i'.val + (8 * j + u) = 8 * (P.k1 + j) + u by omega]
        exact (a4 _ (by omega)).2 u hu
      · beta_reduce
        rw [deref_val, show P.second.at (P.k1 + j) = root P.k1 ^ (2 * j + 1) from (if_neg (by omega)).trans (by rw [Nat.add_sub_cancel_left]; rfl)]
        exact g2 j hj x hx
      refine (spec_ok _).2 ⟨_, rfl, b3, g1, by dsimp only; rw [k3']; simp [l1], fun j hj => ⟨by dsimp only; rw [k3']; simp [l1]; omega, fun u hu => ?_⟩⟩
      dsimp only
      rw [k3', get_patch _ _ _ _ (by omega), ← pass_sum p8 hu, Nat.mul_succ]
      by_cases lo : j < P.k1
      · rw [if_neg (by omega), at1, if_pos (by omega), Nat.sub_zero]; exact (d2 j lo).2 u hu
      · obtain ⟨j, rfl⟩ : ∃ i, j = P.k1 + i := ⟨j - P.k1, by omega⟩
        rw [if_pos (by omega), show 8 * (P.k1 + j) + u - i'.val = 8 * j + u by omega]; exact (d4 j (by omega)).2 u hu
    · rintro it it' ⟨rs, rw', s⟩ e ⟨-, -, a3, a4⟩
      simp only [fold.first_products_loop0.body, e, bind_tc_ok]
      rw [min_eq_left (show N ≤ 8 * J.val by omega)] at a4
      exact ⟨_, rfl, a3, a4⟩
  step as ⟨i5, _⟩
  step as ⟨i6, _⟩
  step as ⟨i7, f7⟩
  step as ⟨i8, f8⟩
  unfold fold.first_products_loop1
  refine span_loop _ (fun n (h : alloc.vec.Vec K) => Tab KIs h.val (n - 1) fun m =>
    ({ P.second with size := N } : Fold).H M (algebraMap Fp Kp (P.second.at (m + 1)))) _ _ _ _ (by simp; omega) (Tab.nil _) ?_ ?_
  · intro j it it' h j1 hj e hh
    have j1 : 1 ≤ j.val := j1
    have := hh.len
    simp only [fold.first_products_loop1.body, e, secret_deref, bind_tc_ok]
    step as ⟨i, ei⟩
    rw [d8] at ei
    step as ⟨s, es, _⟩
    refine spec_bind (reduced_spec (sums := s) (v := ({ P.second with size := N } : Fold).H M (algebraMap Fp Kp (P.second.at j.val)))
      (by rw [es, ei]; exact ((hs j (by omega)).mono le_rfl fun u _ => (part_H hc N _ u).symm).drop) (by omega)) fun x hx => ?_
    step as ⟨h', eh⟩
    refine ⟨_, rfl, ?_⟩
    rw [eh, show j.val + 1 - 1 = j.val - 1 + 1 by omega]
    exact hh.push (by rwa [show j.val - 1 + 1 = j.val by omega])
  · intro it it' h e hh
    simp only [fold.first_products_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, (show i8.val - 1 = 2 * P.k1 - 2 by omega) ▸ hh⟩
theorem first_weights (k1 : Usize) (hk : k1.val = P.k1) {rr : K} {ρ : Kp} (hr : KIs rr ρ) :
    fold.first_weights k1 rr ⦃ v => Tab KIs v.val P.k1 fun j => weightAt (range P.k1) P.second.at j ρ ⦄ := by
  unfold fold.first_weights
  refine spec_bind (roots_as_points_spec k1 hk) ?_
  rintro ⟨points, _⟩ ⟨hp, -⟩
  exact weights_at_spec hr (Tab.deref hp)
end Refine.Moulin.Fold
