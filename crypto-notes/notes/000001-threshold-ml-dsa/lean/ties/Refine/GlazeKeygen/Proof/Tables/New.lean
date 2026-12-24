import Refine.GlazeKeygen.Proof.Tables.Sums
import Refine.GlazeKeygen.Proof.Class
/-! # Counts of lines, places of sets, and terms -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
namespace Tb
open Refine.Pingo.Sto (bang_set vget sget aget vmut)
open ControlFlow

/-- The differences of the weights W, for each level. -/
def Terms (v : Vec (Vec U64)) (c : Class) (size : ℕ) : Prop := v.length = c.m ∧ ∀ a < c.m, (v.val[a]!).length = min a (c.N - size) + 1 ∧
  ∀ j < min a (c.N - size) + 1, (((v.val[a]!).val[j]!).val : Z64) = dif j (fun j => (c.W size a j : Z64)) 0
structure Made (t : rests.Tables) (k : Held) : Prop where
  facts : Facts k.c
  n : t.n.val = k.c.N - 1
  counts : Counts t (k.c.N - 1) k.c.m
  spots : t.at.val.map (nats ·.val) = (range k.c.m).map fun a => (k.level a).map (spot (k.c.N - 1) a)
  terms : t.terms.length = k.c.sizes.length ∧ ∀ x < k.c.sizes.length,
    (t.terms.val[x]!).1.val = k.c.N - k.c.sizes[x]! ∧ Terms (t.terms.val[x]!).2 k.c k.c.sizes[x]!

theorem dval {T : Type} (v : Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem map_at {α β : Type} [Inhabited α] {l : List α} {f : α → β} {n : ℕ} {g : ℕ → β} (h : l.map f = (range n).map g) :
    l.length = n ∧ ∀ i < n, f l[i]! = g i := by
  have e : l.length = n := by simpa using congrArg List.length h
  refine ⟨e, fun i hi => ?_⟩
  have := congrArg (·[i]?) h
  rw [getElem!_pos l i (by omega)]
  simpa [List.getElem?_eq_getElem (show i < l.length by omega), hi] using this
theorem nats_map {ty} {v : List (UScalar ty)} {l : List ℕ} {g : ℕ → ℕ} (h : nats v = l.map g) :
    v.length = l.length ∧ ∀ i < l.length, (v[i]!).val = g l[i]! := by
  refine ⟨by simpa [nats] using congrArg List.length h, fun i hi => ?_⟩
  rw [Pingo.Sto.nats_at h i (by simpa using hi), List.getElem_map, getElem!_pos l i hi]
theorem snoc_get {α : Type} [Inhabited α] (l : List α) (x : α) (j : ℕ) (h : j ≤ l.length) : (l ++ [x])[j]! = if j = l.length then x else l[j]! := by
  split
  · subst j; simp
  · rw [getElem!_pos _ j (by simp; omega), getElem!_pos l j (by omega), List.getElem_append_left]
theorem mem_level {k : Held} (h : Facts k.c) {a w} : w ∈ k.level a ↔ w < 2 ^ (k.c.N - 1) ∧ cnt w = a := by
  have := h.sizes
  rw [Held.level, mem_lex_range (by omega)]
  exact and_congr_right fun c => by rw [pop_eq (c.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]

variable [pingo.Keys]
theorem counts_spec (r m : Usize) (hr : r.val ≤ 25) (hm : m.val ≤ 25) : rests.counts r m ⦃ v => nats v.val = (range m.val).map (lines r.val) ⦄ := by
  unfold rests.counts rests.counts_loop
  refine index_loop _ (fun k (s : Vec Usize × Usize) => nats s.1.val = (range k).map (lines r.val) ∧ s.2.val = ∑ b ∈ Finset.range k, r.val.choose b)
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' ⟨v, s⟩ hi e ⟨h1, h2⟩
    simp only at h1 h2
    simp only [rests.counts_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have l := (nats_map h1).1
    rw [List.length_range] at l
    have b := (lines_le r.val i.val).trans (Nat.pow_le_pow_right two_pos hr)
    rw [lines, Finset.sum_range_succ] at b
    step with choose_spec r i hr (by omega) as ⟨c, hc⟩
    step as ⟨s', hs⟩
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, by rw [hs, h2, hc, Finset.sum_range_succ]⟩
    rw [hw, List.range_succ, List.map_append, ← h1]; simp [nats, hs, h2, hc, lines, Finset.sum_range_succ]
  · rintro it it' ⟨v, s⟩ e h
    simp only [rests.counts_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    exact h.1

section
variable {n m : ℕ} (l : Slice (Vec Usize)) (hl : l.val.map (nats ·.val) = (range (n + 1)).map fun r => (range m).map (lines r))
  (nu au : Usize) (hn : nu.val = n) (h25 : n ≤ 25) (ha : au.val < m)
include hl hn h25 ha
theorem line_spec (w : U32) (hw : w.val < 2 ^ n) (hc : cnt w.val ≤ au.val) : rests.line l nu w au ⦃ r => r.val = spot n au.val w.val ⦄ := by
  have top := (spot_lt hw hc).trans_le ((lines_le n _).trans (Nat.pow_le_pow_right two_pos h25))
  unfold rests.line rests.line_loop
  refine spec_bind (Pₘ := fun o : Usize => o.val = spot n au.val w.val) ?_ fun o ho => (spec_ok _).2 (by
    rw [Pingo.Sto.cast_small o (by omega) (.inr (.inr rfl)), ho])
  refine index_loop _ (fun p (s : Usize × Usize) => s.1.val + spot (n - p) s.2.val (w.val / 2 ^ p) = spot n au.val w.val ∧
    cnt (w.val / 2 ^ p) ≤ s.2.val ∧ s.2.val ≤ au.val) _ _ _ _ (by simp) (by simp [hc]) ?_ ?_
  · rintro p it it' ⟨o, left⟩ hp e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    simp only [rests.line_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy, _⟩
    have hy : y.val = w.val / 2 ^ p.val := by rw [hy, Nat.shiftRight_eq_div_pow]
    have half : w.val / 2 ^ (p.val + 1) = y.val / 2 := by rw [hy, Nat.div_div_eq_div_mul, pow_succ]
    have bit : (y &&& 1#u32 = 1#u32) ↔ y.val % 2 = 1 := by rw [UScalar.eq_equiv, UScalar.val_and]; simp
    obtain ⟨r, er⟩ : ∃ r, n - p.val = r + 1 := ⟨n - p.val - 1, by omega⟩
    rw [er, ← hy, spot] at h1; rw [← hy] at h2
    split
    · rename_i c
      have c := bit.1 c
      have e2 : cnt y.val = cnt (y.val / 2) + 1 := by rw [← cnt_odd]; congr 1; omega
      rw [if_pos c] at h1
      obtain ⟨ll, hr⟩ := map_at hl
      obtain ⟨lv, hv⟩ := nats_map (hr r (by omega))
      rw [List.length_range] at lv hv
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi3 : i3.val = r := by omega
      step with sget l i3 (by omega) as ⟨v, ev⟩
      rw [hi3] at ev
      step with Pingo.Sto.uget v left (by rw [ev, lv]; omega) as ⟨x, ex⟩
      have ex : x.val = lines r left.val := by rw [ex, ev, hv _ (by omega), getElem!_pos _ _ (by simp; omega), List.getElem_range]
      step as ⟨o', ho⟩
      step as ⟨left', hleft⟩
      exact ⟨_, rfl, by rw [half, show n - (p.val + 1) = r by omega, ho, hleft, ex]; omega, by rw [half]; simp only; omega, by simp only; omega⟩
    · rename_i c
      have c := mt bit.2 c
      have e2 : cnt y.val = cnt (y.val / 2) := by rw [← cnt_even (y.val / 2)]; congr 1; omega
      rw [if_neg c] at h1
      exact (spec_ok _).2 ⟨_, rfl, by rw [half, show n - (p.val + 1) = r by omega]; exact h1, by rw [half]; simp only; omega, h3⟩
  · rintro it it' ⟨o, left⟩ e ⟨h1, -⟩
    simp only [rests.line_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    simpa [hn, spot] using h1
theorem lines_of_spec (s : Slice U32) (hs : ∀ w ∈ s.val, w.val < 2 ^ n ∧ cnt w.val ≤ au.val) :
    rests.lines_of l nu s au ⦃ v => nats v.val = (nats s.val).map (spot n au.val) ⦄ := by
  unfold rests.lines_of rests.lines_of_loop
  refine index_loop _ (fun k (v : Vec U32) => nats v.val = (nats (s.val.take k)).map (spot n au.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' v hi e h
    have hi : i.val < s.val.length := by simpa using hi
    have lv : v.val.length ≤ i.val := by have := (nats_map h).1; simp [nats] at this; omega
    simp only [rests.lines_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    have := hs w (hw ▸ List.getElem_mem _)
    step with line_spec l hl nu au hn h25 ha w this.1 this.2 as ⟨r, hr⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, List.take_succ_eq_append_getElem hi, ← hw]
    simpa [nats, hr] using h
  · rintro it it' v e h
    simp only [rests.lines_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    simpa using h
end

/-- After d rounds, place j holds the difference of order min j d. -/
def Rounds (W : ℕ → Z64) (n d : ℕ) (v : List U64) : Prop := v.length = n ∧ ∀ j < n, ((v[j]!).val : Z64) = dif (min j d) W (j - min j d)
theorem round_spec {W n d} (v : Vec U64) (h : Rounds W n d v.val) (b : Usize) (hb : b.val = n - (d + 1)) :
    rests.terms_loop1_loop0 ⟨0#usize, b⟩ v ⦃ u => Rounds W n (d + 1) u.val ⦄ := by
  unfold rests.terms_loop1_loop0
  refine index_loop _ (fun k (u : Vec U64) => u.val.length = n ∧ ∀ j < n, ((u.val[j]!).val : Z64) =
    if n ≤ j + k then dif (d + 1) W (j - (d + 1)) else dif (min j d) W (j - min j d)) _ _ _ _ (by simp)
    ⟨h.1, fun j hj => by rw [if_neg (by simp; omega), h.2 j hj]⟩ ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    simp only [rests.terms_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    have lu : u.len.val = n := by simpa using h1
    have : 1 ≤ u.len.val := by omega
    step as ⟨a, ha⟩
    have : i.val ≤ a.val := by omega
    step as ⟨j, hj⟩
    have hj : j.val = n - 1 - i.val := by omega
    step with Pingo.Sto.uget u j (by omega) as ⟨x, ex⟩
    have : 1 ≤ j.val := by omega
    step as ⟨j', hj'⟩
    step with Pingo.Sto.uget u j' (by omega) as ⟨y, ey⟩
    step with Pingo.Sto.umut u j (by omega) as ⟨z, back, _, hback⟩
    refine ⟨_, rfl, by simpa [hback] using h1, fun p hp => ?_⟩
    rw [hback, bang_set _ _ _ _ (by omega)]
    split
    · subst p
      rw [u_sub, ex, ey, h2 _ (by omega), h2 _ (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), dif,
        min_eq_right (by omega), min_eq_right (by omega)]
      congr 2 <;> omega
    · rw [h2 p hp]; exact if_congr (by omega) rfl rfl
  · rintro it it' u e ⟨h1, h2⟩
    simp only [rests.terms_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    refine ⟨h1, fun j hj => ?_⟩
    rw [h2 j hj]
    split
    · rw [min_eq_right (by omega)]
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
theorem terms_spec (w : Slice I64) (W : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) (h : ints w.val = (range n).map W) :
    rests.terms w ⦃ v => v.length = n ∧ ∀ j < n, ((v.val[j]!).val : Z64) = dif j (fun j => (W j : Z64)) 0 ⦄ := by
  obtain ⟨lw, hw⟩ := map_at (f := fun x : I64 => x.val) h
  unfold rests.terms rests.terms_loop0 rests.terms_loop1
  refine spec_bind (Pₘ := fun v : Vec U64 => Rounds (fun j => (W j : Z64)) n 0 v.val) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (u : Vec U64) => u.val.length = k ∧ ∀ j < k, ((u.val[j]!).val : Z64) = W j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' u hi e ⟨h1, h2⟩
      have hi : i.val < w.val.length := by simpa using hi
      simp only [rests.terms_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step with sget w i hi as ⟨x, ex⟩
      step as ⟨y, hy⟩
      refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
      rw [hy, snoc_get _ _ _ (by omega)]
      split
      · rw [u_cast, ex, hw _ (by omega), show j = i.val by omega]
      · exact h2 j (by omega)
    · rintro it it' u e ⟨h1, h2⟩
      simp only [rests.terms_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      exact ⟨by simpa [lw] using h1, fun j hj => by simpa [dif] using h2 j (by simpa [lw] using hj)⟩
  · refine index_loop _ (fun k (u : Vec U64) => 1 ≤ k ∧ Rounds (fun j => (W j : Z64)) n (k - 1) u.val) _ _ _ _ (by simp [hv.1, hn]) ⟨le_rfl, hv⟩ ?_ ?_
    · rintro c it it' u hc e ⟨h1, h2⟩
      have hc : c.val < n := by simpa [hv.1] using hc
      have := h2.1
      simp only [rests.terms_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨b, hb⟩
      step with round_spec u h2 b (by scalar_tac) as ⟨y, hy⟩
      exact ⟨_, rfl, by omega, by rwa [show c.val - 1 + 1 = c.val + 1 - 1 by omega] at hy⟩
    · rintro it it' u e ⟨-, h2⟩
      simp only [rests.terms_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      refine ⟨h2.1, fun j hj => ?_⟩
      rw [h2.2 j hj, min_eq_left (by simp [hv.1]; omega), Nat.sub_self]
theorem terms_of_spec {x c} (h : IsClass x c) (size : Usize) (hs : size.val ∈ c.sizes) : rests.terms_of x size ⦃ v => Terms v c size.val ⦄ := by
  have := h.facts.sizes
  unfold rests.terms_of rests.terms_of_loop
  step with h.table size hs as ⟨t, ht⟩
  step with IsClass.m h as ⟨m, hm⟩
  obtain ⟨lt, ht⟩ := map_at ht
  refine index_loop _ (fun k (u : Vec (Vec U64)) => u.val.length = k ∧ ∀ a < k, (u.val[a]!).length = min a (c.N - size.val) + 1 ∧
    ∀ j < min a (c.N - size.val) + 1, (((u.val[a]!).val[j]!).val : Z64) = dif j (fun j => (c.W size.val a j : Z64)) 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    have hi : i.val < c.m := by simpa [lt] using hi
    simp only [rests.terms_of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Pingo.Sto.uget t i (by omega) as ⟨r, er⟩
    refine spec_bind (terms_spec (alloc.vec.Vec.deref r) _ _ (Nat.succ_pos _) (by rw [dval, er]; exact ht _ hi)) fun y hy => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, h1], fun a ha => ?_⟩
    rw [hz, snoc_get _ _ _ (by omega)]
    split
    · rw [show a = i.val by omega]; exact hy
    · exact h2 a (by omega)
  · rintro it it' u e h
    simp only [rests.terms_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    simpa [Terms, lt] using h

theorem new_spec {k : Held} {x} (h : IsClass x k.c) (levels : Slice (Vec U32)) (hl : levels.val.map (nats ·.val) = (range k.c.m).map k.level) :
    rests.Tables.new x levels ⦃ t => Made t k ⦄ := by
  have F := h.facts
  have := F.sizes; have := F.listed
  obtain ⟨ll, hlv⟩ := map_at hl
  obtain ⟨ls, hsz⟩ := nats_map (g := id) (h.rows.2.trans (List.map_id _).symm)
  unfold rests.Tables.new rests.Tables.new_loop0 rests.Tables.new_loop1 rests.Tables.new_loop2
  step with IsClass.n h as ⟨N, hN⟩
  step as ⟨n, hn⟩
  have hn : n.val = k.c.N - 1 := by omega
  step as ⟨n1, hn1⟩
  step as ⟨n2, hn2⟩
  refine spec_bind (Pₘ := fun v : Vec (Vec Usize) => v.val.map (nats ·.val) = (range (k.c.N - 1 + 1)).map fun r => (range k.c.m).map (lines r)) ?_ fun l hl => ?_
  · refine index_loop _ (fun j (v : Vec (Vec Usize)) => v.val.map (nats ·.val) = (range j).map fun r => (range k.c.m).map (lines r)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e hv
      have := (map_at hv).1
      simp only [rests.Tables.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step with IsClass.m h as ⟨m, hm⟩
      step with counts_spec i m (by omega) (by omega) as ⟨y, hy⟩
      step as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, List.range_succ, List.map_append, List.map_append, hv]; simp [hy, hm]⟩
    · rintro it it' v e hv
      simp only [rests.Tables.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      rwa [hn2, hn] at hv
  refine spec_bind (Pₘ := fun v : Vec (Vec U32) => v.val.map (nats ·.val) = (range k.c.m).map fun a => (k.level a).map (spot (k.c.N - 1) a)) ?_ fun s hs => ?_
  · refine index_loop _ (fun j (v : Vec (Vec U32)) => v.val.map (nats ·.val) = (range j).map fun a => (k.level a).map (spot (k.c.N - 1) a)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e hv
      have hi : i.val < k.c.m := by simpa [ll] using hi
      have := (map_at hv).1
      simp only [rests.Tables.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      step with sget levels i (by omega) as ⟨y, ey⟩
      have ey : nats (alloc.vec.Vec.deref y).val = k.level i.val := by rw [dval, ey]; exact hlv _ hi
      step with lines_of_spec (alloc.vec.Vec.deref l) (by rwa [dval]) n i hn (by omega) hi (alloc.vec.Vec.deref y) (fun w hw => by
        have := (mem_level F).1 (show w.val ∈ k.level i.val from ey ▸ List.mem_map_of_mem hw); exact ⟨this.1, this.2.le⟩) as ⟨r, hr⟩
      step as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, List.range_succ, List.map_append, List.map_append, hv]; simp only [List.map_singleton, hr, ey]⟩
    · rintro it it' v e hv
      simp only [rests.Tables.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
      simpa [ll] using hv
  refine spec_bind (Pₘ := fun v : Vec (Usize × Vec (Vec U64)) => v.length = k.c.sizes.length ∧ ∀ x < k.c.sizes.length,
    (v.val[x]!).1.val = k.c.N - k.c.sizes[x]! ∧ Terms (v.val[x]!).2 k.c k.c.sizes[x]!) ?_ fun r hr => (spec_ok _).2 ⟨F, hn, hl, hs, hr⟩
  refine index_loop _ (fun j (v : Vec (Usize × Vec (Vec U64))) => v.val.length = j ∧ ∀ x < j,
    (v.val[x]!).1.val = k.c.N - k.c.sizes[x]! ∧ Terms (v.val[x]!).2 k.c k.c.sizes[x]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < k.c.sizes.length := by simpa [ls] using hi
    have mem := Pingo.Sto.bang_mem hi
    have := F.listed.2.2.2.1 _ mem
    simp only [rests.Tables.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with IsClass.n h as ⟨N', hN'⟩
    step with Pingo.Sto.uget x.sizes i (by omega) as ⟨a, ea⟩
    have ea : a.val = k.c.sizes[i.val]! := by rw [ea]; exact hsz _ hi
    step as ⟨d, hd⟩
    step with Pingo.Sto.uget x.sizes i (by omega) as ⟨b, eb⟩
    have eb : b.val = k.c.sizes[i.val]! := by rw [eb]; exact hsz _ hi
    step with terms_of_spec h b (eb ▸ mem) as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, by simp [hz, h1], fun j hj => ?_⟩
    rw [hz, snoc_get _ _ _ (by omega)]
    split
    · rw [show j = i.val by omega]; exact ⟨by simp only; omega, eb ▸ hy⟩
    · exact h2 j (by omega)
  · rintro it it' v e hv
    simp only [rests.Tables.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left']
    simpa [ls] using hv

end Tb
end Refine.GlazeKeygen
