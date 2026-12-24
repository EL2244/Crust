import Refine.SeedEngine.Proof.Dot.Meet
import Refine.SeedEngine.Proof.Dot.Long
/-! # The planes of a dot under a list of maps -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

/-- Either form. -/
def Lays (m count : ℕ) (d : Dot) (words : List U64) (starts : List (Option Usize)) (T : Table) : Prop :=
  if 64 < d.outer.val then LongLaid m count d words starts T else ShortLaid m count d words T

theorem lay_spec (W : Words64) (planes : Slice U64) (m : Usize) (v : View) (count : Usize) (d : Dot) (w : ℕ)
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hp : planes.val.length = m.val * w) (hw : w < 2 ^ 32) (hv : ViewOk v) (hc : count.val ≤ 2 ^ 20)
    (hi : Size d.inner) (ho : Size d.outer) : terms.dot.lay planes m v count d ⦃ r =>
      Lays m.val count.val d r.words.val.val r.«at».val (sideBit planes.val w v d.outer.val) ⦄ := by
  unfold Lays
  split
  · exact lay_long_spec W planes m v count d w h1 h8 hp hw hv hc hi ho ‹_›
  · exact lay_short_spec W planes m v count d w h1 h8 hp hw hv hc hi ho (by omega)

theorem laysTurn_spec (words : Slice U64) (m len : Usize) (h : U32) {count d starts T} (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hd : DotOk d)
    (hl : len.val = width d) (p : Lays m.val count d words.val starts T) :
    terms.dot.turned words m len h ⦃ r => Lays m.val count d r.val.val starts (turn m.val h T) ⦄ := by
  have pos := (width_le hd.sizes.2.2.2 hd.sizes.1).1
  unfold Lays at p ⊢
  split at p
  · obtain ⟨u, hu, -⟩ := p.2
    refine spec_mono (turned_spec words m len h h1 h8 (by omega) (hl ▸ hu)) fun r q => ?_
    rw [if_pos ‹_›]
    refine p.turn ‹_› fun u' hu' => ?_
    have : u' = u := Nat.eq_of_mul_eq_mul_right h1 (Nat.eq_of_mul_eq_mul_right pos (hu'.symm.trans hu))
    rwa [this, ← hl]
  · refine spec_mono (turned_spec words m len h h1 h8 (by omega) (hl ▸ p.1)) fun r q => ?_
    rw [if_neg ‹_›]
    exact p.turn (hl ▸ q)

theorem meet_all_spec (W : Words64) (a b : Slice U64) (left right : terms.dot.Laid) (m : Usize) (d : Dot) (out : Slice U64) {A B : Table}
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hd : DotOk d) (ha : Lays m.val d.rows.val d a.val left.«at».val A)
    (hb : Lays m.val d.cols.val d b.val right.«at».val B) (hl : out.val.length < 2 ^ 32)
    (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * out.val.length) (hz : ∀ i, bit out.val i = false) :
    terms.dot.meet_all a b left right m d out ⦃ r => r.val.length = out.val.length ∧ ∀ l, bitK (bit r.val l) = meets m.val d A B l ⦄ := by
  have s : terms.dot.SHORT.val = 64 := by simp [terms.dot.SHORT]
  unfold terms.dot.meet_all
  unfold Lays at ha hb
  split
  · have c : 64 < d.outer.val := by scalar_tac
    rw [if_pos c] at ha hb
    exact long_spec W a b left right m d out h1 h8 hd c ha hb hl room hz
  · have c : ¬ 64 < d.outer.val := by scalar_tac
    rw [if_neg c] at ha hb
    exact short_spec W a b d out hd (by omega) ha hb hl room hz

theorem meets_turn (m d h A B l) : meets m d (turn m h A) B l = meets m d A (turn m h B) l := by
  unfold meets turn
  split
  · refine sum_congr rfl fun b _ => ?_
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [Nat.add_comm c a]; ring
  · rfl

theorem image_spec (W : Words64) (left right : terms.dot.Laid) (m : Usize) (h : U32) (d : Dot) (out : Slice U64) {A B : Table}
    (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hd : DotOk d) (ha : Lays m.val d.rows.val d left.words.val.val left.«at».val A)
    (hb : Lays m.val d.cols.val d right.words.val.val right.«at».val B) (hl : out.val.length < 2 ^ 32)
    (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * out.val.length) (hz : ∀ i, bit out.val i = false) :
    terms.dot.image left right m h d out ⦃ r => r.val.length = out.val.length ∧
      ∀ l, bitK (bit r.val l) = meets m.val d A (turn m.val h B) l ⦄ := by
  unfold terms.dot.image
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  rw [← deref_val left.words.val] at ha
  rw [← deref_val right.words.val] at hb
  split
  · refine spec_bind (width_spec W d hd.sizes.2.2.2 hd.sizes.1) fun len hlen => ?_
    refine spec_bind (laysTurn_spec _ m len h h1 h8 hd hlen ha) fun o ho => ?_
    rw [← deref_val o.val] at ho
    exact spec_mono (meet_all_spec W _ _ left right m d out h1 h8 hd ho hb hl room hz) fun r p => ⟨p.1, fun l => by rw [p.2, meets_turn]⟩
  · refine spec_bind (width_spec W d hd.sizes.2.2.2 hd.sizes.1) fun len hlen => ?_
    refine spec_bind (laysTurn_spec _ m len h h1 h8 hd hlen hb) fun o ho => ?_
    rw [← deref_val o.val] at ho
    exact meet_all_spec W _ _ left right m d out h1 h8 hd ha ho hl room hz

theorem held_spec {s : store.Store} {a : Wire} {l : alloc.vec.Vec U64} (h : s.points.val[a.val]? = some (.Words l)) {β : Type}
    {f : Slice U64 → Result β} {post : β → Prop} (hf : ∀ x : Slice U64, x.val = l.val → f x ⦃ post ⦄) :
    (do let d ← store.Store.point s a; let x ← store.Data.words d; f x) ⦃ post ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  have : store.Store.point s a ⦃ d => d = .Words l ⦄ := by
    unfold store.Store.point
    step as ⟨d, hd⟩
    rw [hd, e]
  refine spec_bind this ?_
  rintro _ rfl
  simp only [store.Data.words, bind_tc_ok]
  exact hf _ (by simp)

theorem bits_raw (W : Words64) (s : store.Store) (d : Dot) (m : Usize) (maps : Slice U32) (out : Slice U64) {l l' : alloc.vec.Vec U64}
    {u u' w : ℕ} (h1 : 1 ≤ m.val) (h8 : m.val ≤ 8) (hd : DotOk d) (hl : s.points.val[d.left.wire.val]? = some (.Words l))
    (hr : s.points.val[d.right.wire.val]? = some (.Words l')) (ll : l.val.length = m.val * u) (lr : l'.val.length = m.val * u')
    (hu : u < 2 ^ 32) (hu' : u' < 2 ^ 32) (hw : w < 2 ^ 32) (room : d.rows.val * d.cols.val * d.outer.val ≤ 64 * w)
    (hm : 1 ≤ maps.val.length) (ho : Zeros out.val (maps.val.length * w)) :
    terms.dot.bits s d m maps out ⦃ r => r.val.length = maps.val.length * w ∧ ∀ k < maps.val.length, ∀ i < 64 * w,
      bitK (bit r.val (64 * (k * w) + i)) = meets m.val d (sideBit l.val u d.left d.outer.val)
        (turn m.val maps.val[k]! (sideBit l'.val u' d.right d.outer.val)) i ⦄ := by
  unfold terms.dot.bits terms.dot.bits_loop
  obtain ⟨so, sr, sc, si⟩ := hd.sizes
  have lo : out.val.length = maps.val.length * w := by rw [ho]; simp
  have big : out.val.length ≤ Usize.max := out.property
  refine held_spec hl fun x hx => spec_bind (lay_spec W x m d.left d.rows d u h1 h8 (hx ▸ ll) hu hd.left sr.2 si so) fun left pl => ?_
  refine held_spec hr fun y hy => spec_bind (lay_spec W y m d.right d.cols d u' h1 h8 (hy ▸ lr) hu' hd.right sc.2 si so) fun right pr => ?_
  rw [hx] at pl
  rw [hy] at pr
  have lm : maps.len.val = maps.val.length := by simp
  step as ⟨n, hn⟩
  have hn : n.val = w := by rw [hn, lm, Slice.len_val, Slice.length, lo, Nat.mul_div_cancel_left _ hm]
  rw [← lm] at lo ⊢
  refine run_loop _ maps.len w out _ lo (fun i => by rw [ho, bit_zeros]) ?_ ?_
  · rintro k it it' z hk e lz zz
    have le := plane_le (w := w) hk
    have := maps.property
    simp only [terms.dot.bits_loop.body, e, bind_tc_ok]
    step as ⟨h, hh⟩
    have : k.val * n.val ≤ Usize.max := by rw [hn]; omega
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    have : i2.val * n.val = k.val * w + w := by rw [e2, hn, Nat.add_mul, one_mul]
    step as ⟨i3, e3⟩
    rw [hn] at e1
    step as ⟨into, back, g3, g4, g5⟩
    have li : into.val.length = w := by have : into.val.length = _ := g4; omega
    refine spec_bind (image_spec W left right m h d into h1 h8 hd pl pr (by omega) (by omega)
      fun t => by rw [g3, e1, e3, this, zz]) fun r ⟨p1, p2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, r.val, rfl, by rw [g5, e1]; simp, p1.trans li, fun t _ => ?_⟩
    rw [p2, hh, getElem!_pos maps.val _ (by omega)]
  · rintro it it' z e
    simp [terms.dot.bits_loop.body, e]

end Refine.SeedEngine.Batch.Proof.Dots
