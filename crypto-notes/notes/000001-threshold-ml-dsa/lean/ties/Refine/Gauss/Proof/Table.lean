import Refine.Gauss.Proof.Base
import Rime.Proof.Lemmas.Sampler.Alias
/-! # Table, by Vose's method -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

/-- The cells of a stack, the last pushed first. -/
def listOf (s : width.Stack) : List ℕ := ((List.range s.len.val).map fun i => (s.cells.val[i]!).val).reverse
theorem listOf_length (s : width.Stack) : (listOf s).length = s.len.val := by simp [listOf]
theorem push_spec (s : width.Stack) (c : U8) (h : s.len.val < 256) :
    width.Stack.push s c ⦃ r => listOf r = c.val :: listOf s ⦄ := by
  unfold width.Stack.push
  step with put_spec as ⟨a, ha⟩
  step as ⟨i, hi⟩
  unfold listOf
  dsimp only
  rw [hi, List.range_succ, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
    List.singleton_append, ha, if_pos rfl]
  congr 2
  exact List.map_congr_left fun j hj => by rw [ha, if_neg (by have := List.mem_range.1 hj; omega)]
theorem pop_spec (s : width.Stack) (x : ℕ) (l : List ℕ) (h : listOf s = x :: l) (hl : s.len.val ≤ 256) :
    width.Stack.pop s ⦃ r => r.1.val = x ∧ listOf r.2 = l ⦄ := by
  have p := listOf_length s
  rw [h, List.length_cons] at p
  unfold width.Stack.pop
  step as ⟨i, hi⟩
  step with at_spec as ⟨c, hc⟩
  unfold listOf at h ⊢
  rw [show s.len.val = i.val + 1 by omega, List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
    List.reverse_singleton, List.singleton_append] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hc ▸ h1, h2⟩
theorem cell_spec : width.CELL ⦃ c => c.val = 2 ^ 96 ⦄ := by
  unfold width.CELL
  step as ⟨c, hc⟩
  rw [hc]; simp [U128.size, U128.numBits]
theorem back_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_mut_usize i ⦃ r => ∀ x j, (r.2 x).val[j]! = if j = i.val then x else a.val[j]! ⦄ := by
  refine spec_mono (Array.index_mut_usize_spec a i (by simpa using h)) ?_
  rintro ⟨y, back⟩ ⟨-, hb⟩ x j
  dsimp only at hb ⊢
  rw [hb, Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem high_val (x y : U128) (hx : x.val < 256) (h : y.val = (x.val <<< (96 : ℤ).toNat) % U128.size) :
    y.val = 2 ^ 96 * x.val := by
  rw [h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  · exact Nat.mul_comm _ _
  · simp only [U128.size, U128.numBits, UScalarTy.numBits, show (96 : ℤ).toNat = 96 from rfl]; omega

theorem first_spec (n e : Array U128 256#usize) (a b : Array U8 256#usize) (w : ℕ → ℤ)
    (hw : ∀ i < 256, ((n.val[i]!).val : ℤ) = w i) :
    width.table_loop0 ⟨0#usize, 256#usize⟩ n e ⟨a, 0#usize⟩ ⟨b, 0#usize⟩ ⦃ r => (∀ c < 256, (r.1.val[c]!).val = 2 ^ 96 * c) ∧
      listOf r.2.1 = ((List.range 256).filter fun i => decide (w i < C96)).reverse ∧
      listOf r.2.2 = ((List.range 256).filter fun i => !decide (w i < C96)).reverse ⦄ := by
  unfold width.table_loop0
  refine range_loop _ 256 (fun i (r : Array U128 256#usize × width.Stack × width.Stack) =>
    (∀ c < i, (r.1.val[c]!).val = 2 ^ 96 * c) ∧ r.2.1.len.val ≤ i ∧ r.2.2.len.val ≤ i ∧
      listOf r.2.1 = ((List.range i).filter fun i => decide (w i < C96)).reverse ∧
      listOf r.2.2 = ((List.range i).filter fun i => !decide (w i < C96)).reverse) _ ⟨0#usize, 256#usize⟩
    (e, ⟨a, 0#usize⟩, ⟨b, 0#usize⟩) rfl
    (by simp) ⟨by simp, le_rfl, le_rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨e, s, l⟩ hi ei ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    simp only [width.table_loop0.body, ei, bind_tc_ok, Std.lift]
    have c1 : (UScalar.cast .U128 i).val = i.val := by rw [UScalar.cast_val_eq]; simp; omega
    have c2 : (UScalar.cast .U8 i).val = i.val := by rw [UScalar.cast_val_eq]; simp; omega
    refine spec_bind (back_spec e i hi) ?_
    rintro ⟨_, back⟩ hb
    dsimp only at hb ⊢
    step as ⟨x, hx⟩
    have ex : x.val = 2 ^ 96 * i.val := c1 ▸ high_val _ _ (by omega) hx
    have cells : ∀ c < i.val + 1, ((back x).val[c]!).val = 2 ^ 96 * c := fun c hc => by
      rw [hb]; split_ifs with k
      · rw [ex, k]
      · exact h1 c (by omega)
    step with at_spec as ⟨v, hv⟩
    refine spec_bind cell_spec fun C hC => ?_
    have ev : (v.val : ℤ) = w i.val := hv ▸ hw _ hi
    split
    · rename_i lt
      have lt : v.val < C.val := lt
      have k : w i.val < C96 := by unfold C96; omega
      refine spec_bind (push_spec s _ (by omega)) fun s1 e1 => ?_
      rw [spec_ok]
      refine ⟨_, rfl, cells, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · rw [← listOf_length, e1, List.length_cons, listOf_length]; omega
      · omega
      · rw [e1, c2, h4, List.range_succ, List.filter_append]; simp [k]
      · rw [h5, List.range_succ, List.filter_append]; simp [k]
    · rename_i lt
      have lt : ¬ v.val < C.val := lt
      have k : ¬ w i.val < C96 := by unfold C96; omega
      refine spec_bind (push_spec l _ (by omega)) fun s1 e1 => ?_
      rw [spec_ok]
      refine ⟨_, rfl, cells, ?_, ?_, ?_, ?_⟩ <;> dsimp only
      · omega
      · rw [← listOf_length, e1, List.length_cons, listOf_length]; omega
      · rw [h4, List.range_succ, List.filter_append]; simp [k]
      · rw [e1, c2, h5, List.range_succ, List.filter_append]; simp [k]
  · rintro it ⟨e, s, l⟩ ei h
    simp only [width.table_loop0.body, ei, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1, h.2.2.2⟩

/-- The arrays and stacks hold the state t. -/
structure Holds (n e : Array U128 256#usize) (s l : width.Stack) (t : TState) : Prop where
  n : ∀ i < 256, ((n.val[i]!).val : ℤ) = t.n.getD i 0
  e : ∀ c < 256, (e.val[c]!).val = (t.thr.getD c 0).toNat + 2 ^ 96 * t.al.getD c 0
  s : listOf s = t.small
  l : listOf l = t.large
theorem large_ne {n0 : List ℤ} {t : TState} (h : Inv n0 t) {x : ℕ} {r : List ℕ} (hs : t.small = x :: r) : t.large ≠ [] := by
  intro hk
  have h1 := h.sumU
  rw [hs, hk, List.append_nil] at h1
  have h2 := sum_lt_of_lt (x :: r) (fun i => t.n.getD i 0) C96 (by simp) fun i hi => (h.small_lt i (by rw [hs]; exact hi)).2
  linarith
theorem large_full {n0 : List ℤ} {t : TState} (h : Inv n0 t) (hs : t.small = []) : ∀ k ∈ t.large, t.n.getD k 0 = C96 := by
  have h1 := h.sumU
  rw [hs, List.nil_append] at h1
  exact eq_of_sum_eq t.large (fun i => t.n.getD i 0) C96 h1 h.large_ge
/-- Each cell of the stack l has the weight 2^96. -/
def Full (n : Array U128 256#usize) (l : width.Stack) : Prop := l.len.val ≤ 256 ∧ ∀ k ∈ listOf l, (n.val[k]!).val = 2 ^ 96
theorem full_spec (n : Array U128 256#usize) (l : width.Stack) (h : Full n l) : width.full n l ⦃ b => b = true ⦄ := by
  unfold width.full width.full_loop
  refine range_loop _ l.len.val (fun _ (b : Bool) => b = true) _ ⟨0#usize, l.len⟩ true rfl (by simp) rfl ?_ ?_
  · rintro i it it' _ hi e rfl
    have := h.1
    simp only [width.full_loop.body, e, bind_tc_ok, Std.lift]
    step with at_spec as ⟨k, hk⟩
    have ek := core.convert.num.FromUsizeU8.from_val_eq k
    have bk : k.val < 256 := k.bv.isLt
    step with at_spec as ⟨x, hx⟩
    refine spec_bind cell_spec fun C hC => ?_
    have ex : x.val = C.val := by
      rw [hx, ek, hC, hk]
      exact h.2 _ (List.mem_reverse.2 (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))
    simp [UScalar.eq_of_val_eq ex]
  · rintro it b e hb
    simp only [width.full_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hb⟩
theorem second_spec (n0 : List ℤ) (fin : TState) (n e : Array U128 256#usize) (s l : width.Stack) (t : TState)
    (hh : Holds n e s l t) (hi : Inv n0 t) (hf : (t.small ++ t.large).length ≤ 256) (run : tableLoop t = some fin) :
    width.table_loop1 n e s l ⦃ r => Full r.1 r.2.2 ∧
      ∀ c < 256, (r.2.1.val[c]!).val = (fin.thr.getD c 0).toNat + 2 ^ 96 * fin.al.getD c 0 ⦄ := by
  unfold width.table_loop1
  refine loop.spec_decr_nat (fun x => x.2.2.1.len.val + x.2.2.2.len.val)
    (fun x => ∃ t, Holds x.1 x.2.1 x.2.2.1 x.2.2.2 t ∧ Inv n0 t ∧ (t.small ++ t.large).length ≤ 256 ∧
      tableLoop t = some fin) _ _ _ ?_ ⟨t, hh, hi, hf, run⟩
  clear hh hi hf run
  rintro ⟨n, e, s, l⟩ ⟨t, hh, hi, hf, run⟩
  dsimp only at hh
  have ls := listOf_length s; have ll := listOf_length l
  rw [hh.s] at ls; rw [hh.l] at ll
  rw [List.length_append] at hf
  unfold width.table_loop1.body
  dsimp only
  split
  swap
  · rename_i z
    have z : ¬ 0 < s.len.val := z
    have hs : t.small = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : t = fin := Option.some.inj ((tableLoop_done hs).symm.trans run)
    rw [spec_ok]
    refine ⟨⟨by dsimp only; omega, fun k hk => ?_⟩, hh.e⟩
    rw [hh.l] at hk
    have a := hh.n k (hi.lt k (List.mem_append_right _ hk))
    rw [large_full hi hs k hk] at a
    have c96 : C96 = 2 ^ 96 := rfl
    dsimp only; omega
  rename_i z
  have z : 0 < s.len.val := z
  obtain ⟨x, sm, hs⟩ := List.exists_cons_of_length_pos (l := t.small) (by omega)
  obtain ⟨k, la, hk⟩ := List.exists_cons_of_ne_nil (large_ne hi hs)
  have hx : x < 256 := hi.lt x (by simp [hs])
  have hk' : k < 256 := hi.lt k (by simp [hk])
  have bx := hi.small_lt x (by simp [hs])
  have bk := hi.large_ge k (by simp [hk])
  rw [hs, List.length_cons] at ls hf; rw [hk, List.length_cons] at ll hf
  rw [tableLoop_pass hs hk] at run
  refine spec_bind (pop_spec s x sm (hh.s.trans hs) (by omega)) ?_
  rintro ⟨u, s1⟩ ⟨eu, es⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (pop_spec l k la (hh.l.trans hk) (by omega)) ?_
  rintro ⟨v, l1⟩ ⟨ev, el⟩
  dsimp only at eu es ev el ⊢
  have eu' : (core.convert.num.FromUsizeU8.from u).val = x := (core.convert.num.FromUsizeU8.from_val_eq u).trans eu
  have ev' : (core.convert.num.FromUsizeU8.from v).val = k := (core.convert.num.FromUsizeU8.from_val_eq v).trans ev
  have ev'' : (core.convert.num.FromU128U8.from v).val = k := (core.convert.num.FromU128U8.from_val_eq v).trans ev
  have nx := hh.n x hx; have nk := hh.n k hk'
  have c96 : C96 = 2 ^ 96 := rfl
  step with at_spec as ⟨a, ha⟩
  step with at_spec as ⟨b, hb⟩
  rw [ev'] at ha; rw [eu'] at hb
  rw [← ha] at nk; rw [← hb] at nx
  refine spec_bind cell_spec fun C hC => ?_
  step as ⟨g, hg⟩
  step as ⟨rest, hr⟩
  step with at_spec as ⟨b', hb'⟩
  rw [eu', ← hb] at hb'
  subst hb'
  step as ⟨y, hy⟩
  have ey : y.val = 2 ^ 96 * k := ev'' ▸ high_val _ _ (by omega) hy
  step as ⟨q, hq⟩
  refine spec_bind (back_spec e _ (by simp; omega)) ?_
  rintro ⟨_, back⟩ hback
  refine spec_bind (back_spec n _ (by simp; omega)) ?_
  rintro ⟨_, back1⟩ hback1
  dsimp only at hback hback1 ⊢
  refine spec_bind cell_spec fun C' hC' => ?_
  have er : (rest.val : ℤ) = t.n.getD k 0 - (C96 - t.n.getD x 0) := by omega
  have hn : ∀ i < 256, (((back1 rest).val[i]!).val : ℤ) = (t.n.set k (t.n.getD k 0 - (C96 - t.n.getD x 0))).getD i 0 :=
    fun i h => by
      rw [hback1, ev', getD_set_eq _ _ _ _ _ (hi.len_n ▸ hk')]
      split_ifs
      · exact er
      · exact hh.n i h
  have he : ∀ c < 256, ((back q).val[c]!).val =
      ((t.thr.set x (t.n.getD x 0)).getD c 0).toNat + 2 ^ 96 * (t.al.set x k).getD c 0 := fun c h => by
    rw [hback, eu', getD_set_eq _ _ _ _ _ (hi.len_thr ▸ hx), getD_set_eq _ _ _ _ _ (hi.len_al ▸ hx)]
    split_ifs
    · rw [← nx, Int.toNat_natCast, hq, ey]
    · exact hh.e c h
  have l1s := listOf_length s1; have l1l := listOf_length l1
  rw [es] at l1s; rw [el] at l1l
  split
  · rename_i lt
    have lt : rest.val < C'.val := lt
    have lt' : t.n.getD k 0 - (C96 - t.n.getD x 0) < C96 := by omega
    rw [if_pos lt'] at run
    refine spec_bind (push_spec s1 v (by omega)) fun s2 e2 => ?_
    have := listOf_length s2
    rw [e2, List.length_cons, es] at this
    rw [spec_ok]
    exact ⟨⟨_, ⟨hn, he, by rw [e2, ev, es], el⟩, inv_step hi hs hk _ _ (.inl ⟨rfl, rfl, lt'⟩),
      by simp only [List.length_append, List.length_cons]; omega, run⟩, by dsimp only; omega⟩
  · rename_i lt
    have lt : ¬ rest.val < C'.val := lt
    have lt' : ¬ t.n.getD k 0 - (C96 - t.n.getD x 0) < C96 := by omega
    rw [if_neg lt'] at run
    refine spec_bind (push_spec l1 v (by omega)) fun l2 e2 => ?_
    have := listOf_length l2
    rw [e2, List.length_cons, el] at this
    rw [spec_ok]
    exact ⟨⟨_, ⟨hn, he, es, by rw [e2, ev, el]⟩, inv_step hi hs hk _ _ (.inr ⟨rfl, rfl, lt'⟩),
      by simp only [List.length_append, List.length_cons]; omega, run⟩, by dsimp only; omega⟩

theorem init_length (n0 : List ℤ) : ((initState n0).small ++ (initState n0).large).length ≤ 256 := by
  have : ∀ (l : List ℕ) (p : ℕ → Bool), ((l.filter p).reverse ++ (l.filter fun i => !p i).reverse).length = l.length :=
    fun l p => by rw [List.length_append, List.length_reverse, List.length_reverse, ← List.length_eq_length_filter_add]
  unfold initState
  exact (this (List.range 256) fun i => decide (n0.getD i 0 < C96)).trans_le (by rw [List.length_range])
theorem table_spec (n : Array U128 256#usize) (n0 thr : List ℤ) (al : List ℕ) (h : WeightsOK n0)
    (hn : ∀ i < 256, ((n.val[i]!).val : ℤ) = n0.getD i 0) (ht : tableOf n0 = some (thr, al)) :
    width.table n ⦃ r => ∀ c < 256, (r.val[c]!).val = (thr.getD c 0).toNat + 2 ^ 96 * al.getD c 0 ⦄ := by
  unfold tableOf at ht
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨fin, run, e⟩ := ht
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  unfold width.table
  refine spec_bind (first_spec n _ _ _ (fun i => n0.getD i 0) hn) ?_
  rintro ⟨e, s, l⟩ ⟨h1, h2, h3⟩
  refine spec_bind (second_spec n0 fin n e s l (initState n0) ⟨hn, fun c hc => ?_, h2, h3⟩ (inv_init n0 h) (init_length n0)
    run) ?_
  · unfold initState
    dsimp only at h1 ⊢
    rw [getD_replicate_zero, getD_range_self _ _ hc, h1 c hc]; simp
  rintro ⟨n1, e1, l1⟩ ⟨k1, k2⟩
  refine spec_bind (full_spec n1 l1 k1) ?_
  rintro _ rfl
  step
  exact k2 _ ‹_›
end Refine.Gauss
