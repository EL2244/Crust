import Refine.SeedEngine.Proof.Check.Pairs
/-! # The values of a level -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}

theorem vec_at {s : alloc.vec.Vec T} {y : List R} (h : Are good el s.val y) (i : Usize) (hi : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ r => Is good el r (y.getD i.val 0) ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact vec_is h i hi
/-- What the first loop adds at m b + n. -/
def gain (S : List R) (b m n : ℕ) : R :=
  if m = n then S.getD (m * b + m) 0 else if m < n then S.getD (m * b + n) 0 - S.getD (m * b + m) 0 - S.getD (n * b + n) 0 else 0
theorem cell_lt {b m n : ℕ} (hm : m < b) (hn : n < b) : m * b + n < b * b := by nlinarith
theorem cell_inj {b m n m' n' : ℕ} (hn : n < b) (hn' : n' < b) (h : m * b + n = m' * b + n') : m = m' ∧ n = n' := by
  have e1 : ∀ {m n}, n < b → (m * b + n) / b = m := fun {m n} h => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  have : m = m' := by rw [← e1 (m := m) hn, h, e1 hn']
  subst this; exact ⟨rfl, by omega⟩
theorem mul_ok (W : Words64) (a b : Usize) (h : a.val * b.val < 2 ^ 60) : (a * b : Result Usize) ⦃ r => r.val = a.val * b.val ⦄ :=
  Usize.mul_spec (by have := umax W; omega)
theorem add_ok (W : Words64) (a b : Usize) (h : a.val + b.val < 2 ^ 60) : (a + b : Result Usize) ⦃ r => r.val = a.val + b.val ⦄ :=
  Usize.add_spec (by have := umax W; omega)
/-- The place m b + n. -/
theorem place_ok {β} (W : Words64) {m b n : Usize} (hb : b.val ≤ 8) (hm : m.val < b.val) (hn : n.val ≤ b.val) {k : Usize → Result β} {post}
    (h : ∀ i : Usize, i.val = m.val * b.val + n.val → k i ⦃ post ⦄) : (do let i ← m * b; let j ← i + n; k j) ⦃ post ⦄ := by
  have : m.val * b.val ≤ 64 := by nlinarith
  exact spec_bind (mul_ok W _ _ (by omega)) fun i e => spec_bind (add_ok W _ _ (by omega)) fun j e' => h j (by omega)
theorem write_ok {β} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) {k : T × (T → alloc.vec.Vec T) → Result β} {post}
    (h : ∀ a back, (∀ c, (back c).val = v.val.set i.val c) → k (a, back) ⦃ post ⦄) :
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i >>= k) ⦃ post ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_bind (alloc.vec.Vec.index_mut_usize_spec v i hi) ?_
  rintro ⟨a, back⟩ ⟨-, e⟩
  exact h a back fun c => by rw [e]; simp

variable (W : Words64) {B : check.Big T} (h : WholeLaws C good el B.WholeInst) {b : Usize} (hb : b.val ≤ 8)
include W h hb
/-- The cells in Q have their gain, and the others are as at the start. -/
def Gained (good : T → Prop) (el : T → R) (b : ℕ) (S P : List R) (Q : ℕ → ℕ → Prop) (p : List T) : Prop :=
  p.length = b * b ∧ (∀ a ∈ p, good a) ∧ ∀ m < b, ∀ n < b, (Q m n → (p.map el).getD (m * b + n) 0 = P.getD (m * b + n) 0 + gain S b m n) ∧
    (¬ Q m n → (p.map el).getD (m * b + n) 0 = P.getD (m * b + n) 0)
omit W h hb in
theorem Gained.set {b S P Q Q' p p'} (g : Gained good el b S P Q p) {m n c} (hm : m < b) (hn : n < b) (hq : ¬ Q m n)
    (hc : Is good el c ((p.map el).getD (m * b + n) 0 + gain S b m n)) (e : p' = p.set (m * b + n) c)
    (hQ : ∀ m' < b, ∀ n' < b, (Q' m' n' ↔ Q m' n' ∨ (m' = m ∧ n' = n))) : Gained good el b S P Q' p' := by
  subst e
  have a := (are_self (el := el) g.2.1).set hc (m * b + n)
  refine ⟨by simp [g.1], a.1, fun m' hm' n' hn' => ?_⟩
  rw [a.2, getD_set, hQ m' hm' n' hn']
  by_cases e : m' = m ∧ n' = n
  · obtain ⟨rfl, rfl⟩ := e
    rw [if_pos ⟨rfl, by rw [List.length_map, g.1]; exact cell_lt hm hn⟩, (g.2.2 _ hm _ hn).2 hq]
    simp
  · rw [if_neg fun k => e (by have := cell_inj hn hn' k.1; omega)]
    simpa [e] using g.2.2 m' hm' n' hn'
omit W h hb in
theorem Gained.congr {b S P Q Q' p} (g : Gained good el b S P Q p) (hQ : ∀ m < b, ∀ n < b, (Q' m n ↔ Q m n) ∨ n < m) :
    Gained good el b S P Q' p := ⟨g.1, g.2.1, fun m hm n hn => by
  rcases hQ m hm n hn with e | e
  · rw [e]; exact g.2.2 m hm n hn
  · have z : gain S b m n = 0 := by rw [gain, if_neg (by omega), if_neg (by omega)]
    have := g.2.2 m hm n hn
    rw [z, add_zero] at this ⊢
    by_cases k : Q m n
    · exact ⟨fun _ => this.1 k, fun _ => this.1 k⟩
    · exact ⟨fun _ => this.2 k, fun _ => this.2 k⟩⟩

theorem gain_row {S P} {sums : alloc.vec.Vec T} (hs : Are good el sums.val S) (hl : sums.val.length = b.val * b.val) (m a : Usize)
    (hm : m.val < b.val) (ha : a.val = m.val + 1) (p : alloc.vec.Vec T)
    (g : Gained good el b.val S P (fun m' n' => m' < m.val ∨ (m' = m.val ∧ n' < m.val + 1)) p.val) :
    check.Side.values_loop0_loop0 B { start := a, «end» := b } b p sums m ⦃ r => Gained good el b.val S P (fun m' _ => m' < m.val + 1) r.val ⦄ := by
  unfold check.Side.values_loop0_loop0
  refine index_loop _ (fun k r => m.val < k ∧ Gained good el b.val S P (fun m' n' => m' < m.val ∨ (m' = m.val ∧ n' < k)) r.val) _ _ _ _
    (by omega) ⟨by omega, ha ▸ g⟩ ?_ ?_
  · rintro n it it' p hn e ⟨k, g⟩
    simp only [check.Side.values_loop0_loop0.body, e, bind_tc_ok]
    refine place_ok W hb hm hn.le fun i1 e1 => spec_bind (vec_at hs i1 (by rw [e1, hl]; exact cell_lt hm hn)) fun t ht => ?_
    refine place_ok W hb hm hm.le fun i2 e2 => spec_bind (vec_at hs i2 (by rw [e2, hl]; exact cell_lt hm hm)) fun t1 ht1 => ?_
    refine spec_bind (h.minus' ht ht1) fun t2 ht2 => ?_
    refine place_ok W hb hn hn.le fun i3 e3 => spec_bind (vec_at hs i3 (by rw [e3, hl]; exact cell_lt hn hn)) fun t3 ht3 => ?_
    refine spec_bind (h.minus' ht2 ht3) fun t4 ht4 => ?_
    refine place_ok W hb hm hn.le fun i4 e4 => spec_bind (vec_at (are_self (el := el) g.2.1) i4 (by rw [e4, g.1]; exact cell_lt hm hn)) fun t5 ht5 => ?_
    refine spec_bind (h.plus' ht5 ht4) fun t6 ht6 => ?_
    refine place_ok W hb hm hn.le fun i5 e5 => write_ok p i5 (by rw [e5, g.1]; exact cell_lt hm hn) fun _ back hback => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, g.set (c := t6) hm hn (by omega) ?_ (by rw [hback, e5]) fun _ _ _ _ => by omega⟩
    rw [gain, if_neg (by omega), if_pos k, ← e1, ← e2, ← e3, e1, ← e4]
    rwa [show i1.val = i4.val by omega] at ht6
  · rintro it it' p e ⟨k, g⟩
    simp only [check.Side.values_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun _ _ _ _ => by omega⟩

theorem gains_spec {S P} {sums : alloc.vec.Vec T} (hs : Are good el sums.val S) (hl : sums.val.length = b.val * b.val)
    (p : alloc.vec.Vec T) (hp : Are good el p.val P) (hl' : p.val.length = b.val * b.val) :
    check.Side.values_loop0 B { start := 0#usize, «end» := b } b p sums ⦃ r => Gained good el b.val S P (fun _ _ => True) r.val ⦄ := by
  unfold check.Side.values_loop0
  refine index_loop _ (fun k r => Gained good el b.val S P (fun m' _ => m' < k) r.val) _ _ _ _
    (by simp) ⟨hl', hp.1, fun m _ n _ => by simp [hp.2]⟩ ?_ ?_
  · rintro m it it' p hm e g
    simp only [check.Side.values_loop0.body, e, bind_tc_ok]
    refine place_ok W hb hm hm.le fun i1 e1 => spec_bind (vec_at (are_self (el := el) g.2.1) i1 (by rw [e1, g.1]; exact cell_lt hm hm)) fun t ht => ?_
    refine place_ok W hb hm hm.le fun i2 e2 => spec_bind (vec_at hs i2 (by rw [e2, hl]; exact cell_lt hm hm)) fun t1 ht1 => ?_
    refine spec_bind (h.plus' ht ht1) fun t2 ht2 => ?_
    refine place_ok W hb hm hm.le fun i5 e5 => write_ok p i5 (by rw [e5, g.1]; exact cell_lt hm hm) fun _ back hback => ?_
    refine spec_bind (add_ok W m 1#usize (by simp; omega)) fun a ha => ?_
    refine spec_bind (gain_row W h hb hs hl m a hm (by simpa using ha) _
      ((g.set (c := t2) (Q' := fun m' n' => m' < m.val ∨ (m' = m.val ∧ n' = m.val)) hm hm (by omega) ?_ (by rw [hback, e5])
        fun _ _ _ _ => Iff.rfl).congr fun _ _ _ _ => by omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
    rw [gain, if_pos rfl, ← e1]
    rwa [show i2.val = i1.val by omega] at ht2
  · rintro it it' p e g
    simp only [check.Side.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun _ _ _ _ => by simp [*]⟩

theorem diagonal_spec {P} {p : alloc.vec.Vec T} (hp : Are good el p.val P) (hl : p.val.length = b.val * b.val) (h1 : 1 ≤ b.val)
    (out : alloc.vec.Vec T) (ho : out.val = []) : check.Side.values_loop1 { start := 1#usize, «end» := b } b p out
      ⦃ r => Are good el r.val ((List.range' 1 (b.val - 1)).map fun m => P.getD (m * b.val + m) 0) ⦄ := by
  unfold check.Side.values_loop1
  refine index_loop _ (fun k r => 1 ≤ k ∧ Are good el r.val ((List.range' 1 (k - 1)).map fun m => P.getD (m * b.val + m) 0)) _ _ _ _
    (by simpa using h1) ⟨by simp, by simpa [ho] using are_nil⟩ ?_ ?_
  · rintro m it it' out hm e ⟨k, g⟩
    simp only [check.Side.values_loop1.body, e, bind_tc_ok]
    refine place_ok W hb hm hm.le fun i1 e1 => spec_bind (vec_at hp i1 (by rw [e1, hl]; exact cell_lt hm hm)) fun t ht => ?_
    have := g.length
    refine spec_bind (alloc.vec.Vec.push_spec out t (by have := umax W; simp at *; omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    rw [eo, show m.val + 1 - 1 = m.val - 1 + 1 by omega, List.range'_concat, List.map_append, show 1 + 1 * (m.val - 1) = m.val by omega]
    exact g.push (by rwa [e1] at ht)
  · rintro it it' p e g
    simp only [check.Side.values_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.2⟩

theorem inner_spec {P A} {p a : alloc.vec.Vec T} (hp : Are good el p.val P) (hl : p.val.length = b.val * b.val)
    (ha : Are good el a.val A) (hla : a.val.length = b.val) (inner : Array T 8#usize) (hi : ∀ x ∈ inner.val, good x) :
    check.Side.values_loop2_loop0 B { start := 0#usize, «end» := b } b p inner a ⦃ r => (∀ x ∈ r.val, good x) ∧
      ∀ m < b.val, (r.val.map el).getD m 0 = ∑ n ∈ range b.val, A.getD n 0 * P.getD (m * b.val + n) 0 ⦄ := by
  unfold check.Side.values_loop2_loop0
  refine index_loop _ (fun k r => (∀ x ∈ r.val, good x) ∧
      ∀ m < k, (r.val.map el).getD m 0 = ∑ n ∈ range b.val, A.getD n 0 * P.getD (m * b.val + n) 0) _ _ _ _
    (by simp) ⟨hi, by simp⟩ ?_ ?_
  · rintro m it it' r hm e ⟨g1, g2⟩
    simp only [check.Side.values_loop2_loop0.body, e, bind_tc_ok]
    have b1 : (m.val + 1) * b.val ≤ b.val * b.val := Nat.mul_le_mul_right _ hm
    have b2 : b.val * b.val ≤ 64 := by nlinarith
    have b3 : (m.val + 1) * b.val = m.val * b.val + b.val := Nat.succ_mul ..
    refine spec_bind (mul_ok W _ _ (by omega)) fun i ei => spec_bind (add_ok W m 1#usize (by simp; omega)) fun i1 e1 => ?_
    have e1 : i1.val = m.val + 1 := by simpa using e1
    refine spec_bind (mul_ok W _ _ (by rw [e1]; omega)) fun i2 e2 => ?_
    rw [e1] at e2
    step as ⟨s, es⟩
    have hs : Are good el s.val ((P.drop i.val).take b.val) := by
      rw [es, List.slice, show i2.val - i.val = b.val by omega]; exact (hp.drop _).take _
    have ls : s.val.length = b.val := by rw [es, List.slice]; simp; omega
    refine spec_bind (h.dot' (a := a.deref) (by simpa using ha) hs (by simp [hla, ls])) fun t ht => ?_
    step as ⟨r', er⟩
    have k := (are_self (el := el) g1).set ht m.val
    have er' : r'.val = r.val.set m.val t := by rw [er]; simp
    refine ⟨_, rfl, by rw [er']; exact k.1, fun m' hm' => ?_⟩
    rw [er', k.2, getD_set]
    split
    · next c =>
      rw [← c.1, dot_getD _ _ (n := b.val) (by simp)]
      exact sum_congr rfl fun n hn => by rw [getD_take, if_pos (mem_range.1 hn), getD_drop, ei]
    · next c => exact g2 m' (by have := r.property; simp at c this; omega)
  · rintro it it' p e g
    simp only [check.Side.values_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The form of the cells at z. -/
def formAt (C : Checks R) (b : ℕ) (P : List R) (z : R) : R :=
  ∑ m ∈ range b, lag C.nodes b m z * ∑ n ∈ range b, lag C.nodes b n z * P.getD (m * b + n) 0
theorem further_spec {P O} {p : alloc.vec.Vec T} (hp : Are good el p.val P) (hl : p.val.length = b.val * b.val) (h1 : 1 ≤ b.val)
    (out : alloc.vec.Vec T) (ho : Are good el out.val O) (hlo : O.length ≤ 8) (inner : Array T 8#usize) (hi : ∀ x ∈ inner.val, good x)
    (stop : Usize) (hs : stop.val = 2 * b.val - 1) : check.Side.values_loop2 B { start := b, «end» := stop } b p out inner
      ⦃ r _ => Are good el r.val (O ++ (List.range' b.val (b.val - 1)).map fun m => formAt C b.val P (C.nodes m)) ⦄ := by
  unfold check.Side.values_loop2
  refine index_loop _ (fun k r => b.val ≤ k ∧ (∀ x ∈ r.2.val, good x) ∧
      Are good el r.1.val (O ++ (List.range' b.val (k - b.val)).map fun m => formAt C b.val P (C.nodes m))) _ _ _ _
    (by omega) ⟨le_rfl, hi, by simpa using ho⟩ ?_ ?_
  · rintro m it it' ⟨out, inner⟩ hm e ⟨k, g1, g2⟩
    simp only [check.Side.values_loop2.body, e, bind_tc_ok]
    refine spec_bind (h.node m (by omega)) fun t ht => spec_bind (h.basis b t (by omega) ht.1) fun a ha => ?_
    have la : a.val.length = b.val := by simpa using ha.length
    refine spec_bind (inner_spec W h hb hp hl ha la inner g1) fun r hr => ?_
    step as ⟨s, es⟩
    have hs' : Are good el s.val ((r.val.map el).take b.val) := by
      rw [es]; simpa using (are_self hr.1).take b.val
    have ls : s.val.length = b.val := by have := r.property; rw [hs'.length]; simp at this ⊢; omega
    refine spec_bind (h.dot' (a := a.deref) (by simpa using ha) hs' (by simp [la, ls])) fun u hu => ?_
    have := g2.length
    refine spec_bind (alloc.vec.Vec.push_spec out u (by have := umax W; simp at *; omega)) fun o eo =>
      (spec_ok _).2 ⟨_, rfl, by omega, hr.1, ?_⟩
    dsimp only
    rw [eo, show m.val + 1 - b.val = m.val - b.val + 1 by omega, List.range'_concat, List.map_append,
      show b.val + 1 * (m.val - b.val) = m.val by omega, ← List.append_assoc]
    refine g2.push ?_
    refine ⟨hu.1, hu.2.trans (?_ : _ = formAt C b.val P (C.nodes m.val))⟩
    rw [dot_getD _ _ (n := b.val) (by simp), ht.2, formAt]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [getD_range_map, if_pos hi, getD_take, if_pos hi, hr.2 i hi, ht.2]
    exact congrArg _ (sum_congr rfl fun n hn => by rw [getD_range_map, if_pos (mem_range.1 hn)])
  · rintro it it' ⟨out, inner⟩ e ⟨_, _, g⟩
    simp only [check.Side.values_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show stop.val - b.val = b.val - 1 by omega] at g

end Refine.SeedEngine.Batch.Check.Proof
