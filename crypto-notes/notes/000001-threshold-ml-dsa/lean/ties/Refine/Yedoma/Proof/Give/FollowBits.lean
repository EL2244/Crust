import Refine.Yedoma.Proof.Give.Planes
import Refine.Yedoma.Proof.Count
/-! # The points of bits that a party gives -/
noncomputable section
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign
open Refine.SeedEngine (Words64 bit)
open _root_.ExactSeeds (Fp)
open _root_.ExactSeeds.Shares.Engine (tableRow mixed)

theorem top_spec (W : Words64) (m : Usize) (source : Slice U64) (first n : Usize) {e : ℕ} (hm : 0 < m.val ∧ m.val ≤ 8)
    (hl : source.val.length = m.val * e) (he : e < lanes) (hn : first.val + n.val ≤ 64 * e) :
    give.top m source first n ⦃ r => r.val = planes m.val n.val fun c i => i < n.val && plane m.val source.val c (first.val + i) ⦄ := by
  unfold give.top give.top_loop
  have big := usize_big
  simp only [lanes] at he
  step as ⟨w, hw⟩
  step as ⟨e', he'⟩
  have ee : e'.val = e := by rw [he']; simp [hl, hm.1]
  have ew : w.val = upTo n.val 64 := by rw [hw]; rfl
  have we : w.val ≤ e := by omega
  have mw : m.val * w.val ≤ 8 * 2 ^ 24 := Nat.mul_le_mul hm.2 (by omega)
  have me : m.val * e ≤ 8 * 2 ^ 24 := Nat.mul_le_mul hm.2 (by omega)
  step as ⟨k, hk⟩
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => Holds m.val w.val x.val fun c i =>
    c < k && (i < n.val && plane m.val source.val c (first.val + i))) _ _ _ _ (by simp) ⟨by simp [ho, hk], by simp [ho, bit_zeros]⟩ ?_ ?_
  · rintro c it it' x hc h ⟨lx, hx⟩
    have p1 := plane_le (w := w.val) hc
    have p2 := plane_le (w := e) hc
    simp only [give.top_loop.body, h, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have : i1.val * w.val = c.val * w.val + w.val := by rw [hi1, Nat.add_mul, one_mul]
    step as ⟨i2, hi2⟩
    step as ⟨s, back, g1, g2, g3⟩
    have : c.val * e'.val = c.val * e := by rw [ee]
    step as ⟨i3, hi3⟩
    step as ⟨s1, k1, k2⟩
    have ls : s.val.length = w.val := by have : s.val.length = _ := g2; omega
    have l1 : s1.val.length = m.val * e - c.val * e := by rw [k1]; simp; omega
    have zero : ∀ j < 64 * w.val, bit s.val j = false := fun j hj => by
      rw [g1, bit_slice (by omega) (by omega), hi, hx _ hc j hj]; simp
    refine spec_bind (SeedEngine.Proof.copy_bits_spec W s s1 0#usize first n (by omega) (by omega) (by simp; omega) (by omega)
      fun j hj => zero _ (by simp; omega)) ?_
    rintro z ⟨z1, z2⟩
    have ez : (back z).val = x.val.setSlice! i.val z.val := by rw [g3]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
    refine (spec_ok _).2 ⟨_, rfl, by rw [ez, List.length_setSlice!, lx], fun d hd j hj => ?_⟩
    rw [ez, bit_setSlice (by omega), z1, ls, hi]
    rcases lt_trichotomy d c.val with h | rfl | h
    · have := plane_le (w := w.val) h
      rw [if_neg (by omega), hx d hd j hj]; simp [h, h.le]
    · rw [if_pos (by omega), Nat.add_sub_cancel_left, z2, k1, bit_drop, hi3, ee]
      by_cases q : j < n.val <;> simp [q, zero j hj, plane_eq hl hm.1]
    · have := plane_le (w := w.val) h
      rw [if_neg (by omega), hx d hd j hj]; simp [h.not_gt, show ¬ d ≤ c.val by omega]
  · rintro it it' x h hx
    simp only [give.top_loop.body, h, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (ew ▸ hx.congr fun c hc i _ => by simp [hc]).eq⟩

/-- What row number i of the table adds to a factor in slot j. -/
def factor (m : ℕ) (x : Near) (v n j side i c : ℕ) : Bool :=
  if side = 0 then summed m x.high c (entries n j ((mixed (v : Fp))[i]?).toList)
  else summed m x.low c (entries n j (((mixed (v : Fp))[i]?).toList.flatMap fun h => (List.range 32).filter (· ∈ tableRow (v : Fp) h)))

theorem factors_spec {f} (m : Usize) (out : Slice U64) (x : items.Near) (t : count.Table) (side n j : Usize) {v : ℕ} (hm : 0 < m.val)
    (ht : IsTable v t) (ho : Holds m.val (upTo (3 * n.val) 64) out.val f) (hn : n.val ≤ 26) (hj : j.val < n.val)
    (h1 : x.high.val.length = m.val * upTo (n.val * 34) 64) (h2 : x.low.val.length = m.val * upTo (n.val * 32) 64) :
    give.factors m out x t side n j ⦃ r => Holds m.val (upTo (3 * n.val) 64) r.val fun c k =>
      (f c k ^^ (decide (k % n.val = j.val) && factor m.val (.of x) v n.val j.val side.val (k / n.val) c)) ⦄ := by
  unfold give.factors give.factors_loop
  obtain ⟨-, rows, few, low⟩ := ht
  have len : (mixed (v : Fp)).length = t.rows.val.length := by rw [← rows, List.length_map]
  have big := usize_big
  refine index_loop _ (fun i (y : Slice U64) => Holds m.val (upTo (3 * n.val) 64) y.val fun c k =>
    (f c k ^^ (decide (k % n.val = j.val ∧ k / n.val < i) && factor m.val (.of x) v n.val j.val side.val (k / n.val) c))) _ _ _ _ (by simp)
    (ho.congr (by simp)) ?_ ?_
  · rintro i it it' y hi e hy
    have hi : i.val < t.rows.val.length := by simpa using hi
    simp only [give.factors_loop.body, e, bind_tc_ok]
    step as ⟨h, row, hr⟩
    have row_i : (mixed (v : Fp))[i.val]? = some h.val := by rw [← rows, List.getElem?_map, List.getElem?_eq_getElem hi, ← hr]; rfl
    have h34 : h.val < 34 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? row_i)).1
    have a1 : n.val * i.val + n.val ≤ 3 * n.val := by nlinarith
    have a2 : n.val * h.val + n.val ≤ n.val * 34 := by nlinarith
    have place : ∀ k, k = n.val * i.val + j.val ↔ k % n.val = j.val ∧ k / n.val = i.val := fun k =>
      ⟨by rintro rfl; exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj], by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj]; rfl⟩,
        fun ⟨a, b⟩ => by rw [← a, ← b, Nat.div_add_mod]⟩
    have next : ∀ {z : Slice U64} {g : ℕ → Bool}, (∀ c, g c = factor m.val (.of x) v n.val j.val side.val i.val c) →
        Holds m.val (upTo (3 * n.val) 64) z.val (fun c k => ((f c k ^^ (decide (k % n.val = j.val ∧ k / n.val < i.val) &&
          factor m.val (.of x) v n.val j.val side.val (k / n.val) c)) ^^ (decide (k = n.val * i.val + j.val) && g c))) →
        Holds m.val (upTo (3 * n.val) 64) z.val fun c k => (f c k ^^ (decide (k % n.val = j.val ∧ k / n.val < i.val + 1) &&
          factor m.val (.of x) v n.val j.val side.val (k / n.val) c)) := fun eg hz => hz.congr fun c _ k _ => by
      simp only [place, eg]
      rcases lt_trichotomy (k / n.val) i.val with q | q | q
      · simp [q, q.ne, q.le]
      · simp [q]
      · simp [q.ne', q.not_gt, show ¬ k / n.val ≤ i.val by omega]
    split
    · next z =>
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      have : i2.val < 64 * upTo (3 * n.val) 64 := by unfold upTo; omega
      have : i4.val < 64 * upTo (n.val * 34) 64 := by unfold upTo; omega
      refine spec_bind (add_lane_spec m y x.high.deref i2 i4 hm hy (b := upTo (n.val * 34) 64) (by simpa using h1) ‹_› ‹_›) fun y' hy' => ?_
      rw [e2, e1, e4, e3] at hy'
      exact (spec_ok _).2 ⟨_, rfl, next (fun c => by simp [factor, z, row_i, entries, summed, Near.of]) hy'⟩
    · next z =>
      have z : side.val ≠ 0 := fun q => z (UScalar.eq_of_val_eq q)
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      have : i2.val < 64 * upTo (3 * n.val) 64 := by unfold upTo; omega
      have e32 : profile.LOW_ENTRIES.val = 32 := by simp [profile.LOW_ENTRIES]
      have : n.val * profile.LOW_ENTRIES.val ≤ 64 * upTo (n.val * 32) 64 := by rw [e32]; unfold upTo; omega
      refine spec_bind (add_set_spec m y x.low.deref i2 _ n j i3 hm hy (b := upTo (n.val * 32) 64) (by simpa using h2) ‹_› (by omega) hn hj ‹_›)
        fun y' hy' => ?_
      rw [e2, e1, e32] at hy'
      have bits : (List.range 32).filter i3.val.testBit = (List.range 32).filter (· ∈ tableRow (v : Fp) h.val) :=
        List.filter_congr fun l _ => by
          have := low _ (hr ▸ List.getElem_mem hi) l
          rw [show i3.val = row.val by rw [e3]; simp, Bool.eq_iff_iff, this, decide_eq_true_eq]
      exact (spec_ok _).2 ⟨_, rfl, next (fun c => by simp [factor, z, row_i, bits, Near.of]) hy'⟩
  · rintro it it' y e hy
    simp only [give.factors_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy.congr fun c _ k _ => ?_⟩
    by_cases q : k / n.val < t.rows.val.length
    · simp [q]
    · simp [q, factor, List.getElem?_eq_none (show (mixed (v : Fp)).length ≤ k / n.val by omega), entries, summed]

theorem mark_spec (_ : Words64) (m : Usize) (x : items.Near) (v : Slice U32) (side : Usize) {n : ℕ} (hm : 0 < m.val ∧ m.val ≤ 8)
    (hn : n ≤ 26) (hv : Residues 1021 n (nats v.val)) (hs : side.val < 3) (h0 : x.lambda.val.length = m.val * upTo n 64)
    (h1 : x.high.val.length = m.val * upTo (n * 34) 64) (h2 : x.low.val.length = m.val * upTo (n * 32) 64) :
    give.mark m x v side ⦃ r => r.val = markSide m.val (.of x) (nats v.val) side.val ⦄ := by
  have lv : v.val.length = n := by simpa [nats] using hv.1
  have small : ∀ j (h : j < v.val.length), (v.val[j]).val < 2 ^ 31 ∧ (nats v.val)[j]! = (v.val[j]).val := fun j h =>
    ⟨lt_trans (hv.2 _ (List.mem_map_of_mem (List.getElem_mem h))) (by norm_num), by simp [nats, h]⟩
  have big := usize_big
  subst lv
  unfold give.mark
  by_cases two : side = 2#usize
  · subst two
    have copy : alloc.vec.CloneVec.clone core.clone.CloneU64 x.lambda = ok x.lambda := by
      obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := x.lambda.slice) fun _ _ => rfl)
      simp [alloc.vec.CloneVec.clone, e, ← h]
    simp only [if_true, copy, bind_tc_ok, give.mark_loop]
    refine index_loop _ (fun i (y : alloc.vec.Vec U64) => Holds m.val (upTo v.val.length 64) y.val fun c k =>
      (plane m.val x.lambda.val c k ^^ (k < i && summed m.val x.high.val c (entries v.val.length k
        ((List.range 34).filter (tableRow ((nats v.val)[k]! : ℕ) · = Finset.range 32)))))) _ _ _ _ (by simp)
      ⟨h0, fun c _ k _ => by simp [plane_eq h0 hm.1]⟩ ?_ ?_
    · rintro j it it' y hj e hy
      have hj : j.val < v.val.length := by simpa using hj
      simp only [give.mark_loop.body, e, bind_tc_ok, if_true]
      step as ⟨a, ha⟩
      have := small _ hj
      step as ⟨t, ht⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      have e34 : profile.HIGH_ENTRIES.val = 34 := by simp [profile.HIGH_ENTRIES]
      have : j.val < 64 * upTo v.val.length 64 := by unfold upTo; omega
      have : v.len.val * profile.HIGH_ENTRIES.val ≤ 64 * upTo (v.val.length * 34) 64 := by rw [e34]; unfold upTo; simp; omega
      refine spec_bind (add_set_spec m _ x.high.deref j _ v.len j t.full hm.1 hy (b := upTo (v.val.length * 34) 64) (by simpa using h1) ‹_›
        (by omega) (by simpa using hn) (by simpa using hj) ‹_›) fun z hz => (spec_ok _).2 ⟨_, rfl, hz.congr fun c _ k _ => ?_⟩
      have full : (List.range 34).filter t.full.val.testBit = (List.range 34).filter (tableRow ((nats v.val)[j.val]! : ℕ) · = Finset.range 32) :=
        List.filter_congr fun l hl => by
          rw [Bool.eq_iff_iff, ht.1 l, decide_eq_true_eq, (small _ hj).2, ← ha]; simp [List.mem_range.1 hl]
      rw [e34, full]
      rcases lt_trichotomy k j.val with q | rfl | q
      · simp [q, q.ne, q.le]
      · simp
      · simp [q.ne', q.not_gt, show ¬ k ≤ j.val by omega]
    · rintro it it' y e hy
      simp only [give.mark_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simpa [markSide, nats, Near.of] using hy.eq
  · have two' : side.val ≠ 2 := fun q => two (UScalar.eq_of_val_eq q)
    simp only [two, if_false, bind_assoc_eq]
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    have ew : w.val = upTo (3 * v.val.length) 64 := by rw [hw, hi]; simp [upTo]
    have : m.val * w.val ≤ 8 * 2 := Nat.mul_le_mul hm.2 (by rw [ew]; unfold upTo; omega)
    step as ⟨k, hk⟩
    step as ⟨out, ho⟩
    unfold give.mark_loop
    refine index_loop _ (fun i (y : alloc.vec.Vec U64) => Holds m.val (upTo (3 * v.val.length) 64) y.val fun c k =>
      (k % v.val.length < i && factor m.val (.of x) (nats v.val)[k % v.val.length]! v.val.length (k % v.val.length) side.val
        (k / v.val.length) c)) _ _ _ _ (by simp) ⟨by simp [ho, hk, ew], fun c _ k _ => by simp [ho, bit_zeros]⟩ ?_ ?_
    · rintro j it it' y hj e hy
      have hj : j.val < v.val.length := by simpa using hj
      simp only [give.mark_loop.body, e, bind_tc_ok, two, if_false]
      step as ⟨a, ha⟩
      have := small _ hj
      step as ⟨t, ht⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (factors_spec m _ x t side v.len j hm.1 ht hy (by simpa using hn) (by simpa using hj) h1 h2)
        fun z hz => (spec_ok _).2 ⟨_, rfl, hz.congr fun c _ k _ => ?_⟩
      simp only [Slice.len_val]
      rcases lt_trichotomy (k % v.val.length) j.val with q | q | q
      · simp [q, q.ne, q.le]
      · simp [q, (small _ hj).2, ha]
      · simp [q.ne', q.not_gt, show ¬ k % v.val.length ≤ j.val by omega]
    · rintro it it' y e hy
      simp only [give.mark_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      have ln : (nats v.val).length = v.val.length := hv.1
      have row : ∀ k < 64 * upTo (3 * v.val.length) 64, k % v.val.length < v.val.length ∧
          (if k < 3 * v.val.length then (mixed ((nats v.val)[k % v.val.length]! : ℕ))[k / v.val.length]? else none) =
            (mixed ((nats v.val)[k % v.val.length]! : ℕ))[k / v.val.length]? := fun k hk => by
        have pos : 0 < v.val.length := Nat.pos_of_ne_zero fun z => by simp [z, upTo] at hk
        refine ⟨Nat.mod_lt _ pos, ?_⟩
        split
        · rfl
        · exact (List.getElem?_eq_none ((mixed_short _).trans ((Nat.le_div_iff_mul_le pos).2 (by omega)))).symm
      rcases (show side.val = 0 ∨ side.val = 1 by omega) with s | s <;> rw [s] at hy ⊢ <;> simp only [markSide, ln] <;>
        exact (hy.congr fun c _ k hk => by rw [(row k hk).2]; simp [factor, (row k hk).1]).eq

end Refine.Yedoma.Proof.Give
