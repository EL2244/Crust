import Refine.Frazil.Proof.List.Base
import Refine.Frazil.Proof.Profile.Served
/-! # The point of the masked number, and the image of a point in K -/
noncomputable section
namespace Refine.Frazil.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.list (Signer Seeds Pass)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P Fp Six inSix sixFrom sixBytes pBytes pointP unpackP RedP RedSix IsP IsSix resP elSix elsSix)
open _root_.MoulinCores (Chal)
open Rust.Scalar Finset
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

theorem elK_low (x : U64) (b : Bool) (h : x.val = b.toNat) :
    elK (Array.make 4#usize [x, 0#u64, 0#u64, 0#u64] : Array U64 4#usize) = (b.toNat : K) := by
  cases b <;> simp [elK, wide, nats, Nat.ofDigits, h]
theorem embed_spec {m : ℕ} (z : Array seed_engine.k.K 8#usize) (a : U8) (hm : Degree m) (hz : ArePowers m z) (ha : a.val < 2 ^ m) :
    list.embed z a ⦃ r => elK r = inE m a.val ⦄ := by
  have h8 : m ≤ 8 := by rcases hm with h | h | h <;> omega
  unfold list.embed list.embed_loop
  refine spec_bind (fill_loop _ (fun c x => elK x = ((a.val.testBit c).toNat : K)) _ _ _ (by simp) (by simp) ?_ ?_) fun bits ⟨hb, _⟩ => ?_
  · intro c it it' x _ hc e _ _
    simp only [list.embed_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hw : w.val = a.val := by rw [hw]; scalar_tac
    have hv : v.val = (a.val.testBit c.val).toNat := by
      rw [hv, UScalar.val_and, hu, hw, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    step as ⟨y, hy⟩
    exact ⟨_, elK_low v _ hv, by rw [hy]⟩
  · intro it it' x e
    simp [list.embed_loop.body, e]
  · simp only [lift, bind_tc_ok]
    refine spec_mono (dotK_spec _ _ (by simp)) fun r hr => ?_
    rw [hr, Gaps.dot_sum (by simp), inE, digits_eq _ ha]
    simp only [Array.val_to_slice, show z.val.length = 8 from z.property]
    rw [← sum_subset (f := fun c => elK z.val[c]! * elK bits.val[c]!) (range_subset_range.2 h8) fun c hc hc' => by
      rw [power_at hz (mem_range.1 hc), if_neg (by simpa using hc'), zero_mul]]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    rw [power_at hz (by omega), if_pos this, hb c (by simp) (by simp; omega), mul_comm]

theorem guess_near {x m : ℕ} (hx : x < 2 ^ 64) (h0 : 0 < m) :
    x * ((2 ^ 64 - 1) / m) / 2 ^ 64 * m ≤ x ∧ x < x * ((2 ^ 64 - 1) / m) / 2 ^ 64 * m + 2 * m := by
  generalize hv : (2 ^ 64 - 1) / m = v
  have a : v * m ≤ 2 ^ 64 - 1 := hv ▸ Nat.div_mul_le_self _ _
  have b : 2 ^ 64 - 1 < v * m + m := hv ▸ Nat.lt_div_mul_add h0
  generalize hg : x * v / 2 ^ 64 = g
  have c : g * 2 ^ 64 ≤ x * v := hg ▸ Nat.div_mul_le_self _ _
  have d : x * v < g * 2 ^ 64 + 2 ^ 64 := hg ▸ Nat.lt_div_mul_add (by norm_num)
  generalize (2 : ℕ) ^ 64 = B at *
  have B0 : 0 < B := by omega
  refine ⟨Nat.le_of_mul_le_mul_right ?_ B0, Nat.lt_of_mul_lt_mul_right (a := B) ?_⟩
  · calc g * m * B = g * B * m := by ring
      _ ≤ x * v * m := Nat.mul_le_mul_right _ c
      _ = x * (v * m) := by ring
      _ ≤ x * B := Nat.mul_le_mul_left _ (by omega)
  · calc x * B ≤ x * (v * m + m) := Nat.mul_le_mul_left _ (by omega)
      _ = x * v * m + x * m := by ring
      _ < (g * B + B) * m + B * m := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right d h0) (Nat.mul_le_mul_right _ hx.le)
      _ = (g * m + 2 * m) * B := by ring
theorem modulo_spec (x m : U64) (h0 : 0 < m.val) (h : m.val < 2 ^ 62) : list.modulo x m ⦃ r => r.val = x.val % m.val ⦄ := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  obtain ⟨lo, hi⟩ := guess_near hx h0
  have hv : (2 ^ 64 - 1) / m.val < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by norm_num)
  have hp : x.val * ((2 ^ 64 - 1) / m.val) < 2 ^ 128 := by
    calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hv
      _ = _ := by norm_num
  unfold list.modulo
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨g, eg⟩
  step as ⟨i5, e5⟩
  step as ⟨t, et⟩
  step as ⟨y, ey⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  have a : i.val = x.val := by rw [ei]; scalar_tac
  have a1 : i1.val = (2 ^ 64 - 1) / m.val := by rw [e1]; rfl
  have a2 : i2.val = i1.val := by rw [e2]; scalar_tac
  have a3 : i3.val = x.val * ((2 ^ 64 - 1) / m.val) := by
    rw [e3, core.num.U128.wrapping_mul, UScalar.wrapping_mul_val_eq, a, a2, a1, size_eq]; exact Nat.mod_eq_of_lt hp
  have a4 : i4.val = x.val * ((2 ^ 64 - 1) / m.val) / 2 ^ 64 := by rw [e4, a3, Nat.shiftRight_eq_div_pow]
  rw [← a4] at lo hi
  have b4 : i4.val < 2 ^ 64 := (Nat.le_mul_of_pos_right _ h0).trans_lt (lo.trans_lt hx)
  have ag : g.val = i4.val := by rw [eg, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt b4
  have a5 : i5.val = i4.val * m.val := by
    rw [e5, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, ag, size_eq]; exact Nat.mod_eq_of_lt (lo.trans_lt hx)
  have at' : t.val = x.val - i4.val * m.val := by
    simp only [et, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, a5]; omega
  have e : i7.val = if t.val < m.val then 1 else 0 := by
    rw [e7, ey]; exact top_of_sub (ty := .U64) (k := 63) rfl (by omega) (by omega)
  have k : Mask i8 (t.val < m.val) := Mask.of_val (by rw [e8, e]; split <;> rfl)
  have a9 : i9.val = if t.val < m.val then m.val else 0 := by rw [e9]; exact k.and_right _
  have r : x.val % m.val = t.val % m.val := by
    rw [show x.val = t.val + i4.val * m.val by omega, Nat.add_mul_mod_self_right]
  simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, ey, core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq,
    Refine.Mldsa.size64, a9, r]
  split
  · rw [Nat.mod_eq_of_lt (a := t.val) ‹_›]; omega
  · rw [Nat.mod_eq_sub_mod (a := t.val) (by omega), Nat.mod_eq_of_lt (a := t.val - m.val) (by omega)]; omega

theorem weighed_spec (n : ℕ) (w : Slice I64) (x : Slice U64) (m : U64) (hn : w.val.length = n) (hl : n ≤ x.val.length)
    (hx : ∀ y ∈ x.val, y.val < m.val) (hb : (∑ i ∈ range n, (w.val[i]!).val.natAbs) * m.val < 2 ^ 64) : list.weighed w x m ⦃ r =>
      r.val ≤ (∑ i ∈ range n, (w.val[i]!).val.natAbs) * m.val ∧
      (r.val : ZMod m.val) = ∑ i ∈ range n, ((w.val[i]!).val : ZMod m.val) * ((nats x.val)[i]! : ℕ) ⦄ := by
  subst hn
  unfold list.weighed list.weighed_loop
  refine index_loop _ (fun k s => s.val ≤ (∑ i ∈ range k, (w.val[i]!).val.natAbs) * m.val ∧
    (s.val : ZMod m.val) = ∑ i ∈ range k, ((w.val[i]!).val : ZMod m.val) * ((nats x.val)[i]! : ℕ)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < w.val.length := by simpa using hi
    have hi' : i.val < x.val.length := by omega
    have lt := hx _ (List.getElem_mem hi')
    have mono : ∑ j ∈ range (i.val + 1), (w.val[j]!).val.natAbs ≤ ∑ j ∈ range w.val.length, (w.val[j]!).val.natAbs :=
      sum_le_sum_of_subset (range_subset_range.2 hi)
    have top := (Nat.mul_le_mul_right m.val mono).trans_lt hb
    rw [sum_range_succ, Nat.add_mul, getElem!_pos w.val i.val hi] at top
    have nx : (nats x.val)[i.val]! = x.val[i.val].val := by simp [nats, hi']
    simp only [list.weighed_loop.body, e, bind_tc_ok, uncurry_apply_pair, Shelf.slice_index_eq w i hi, Shelf.slice_index_eq x i hi', core.num.I64.unsigned_abs, lift]
    have ab : (⟨BitVec.ofNat 64 w.val[i.val].val.natAbs⟩ : U64).val = w.val[i.val].val.natAbs := by
      show (BitVec.ofNat 64 _).toNat = _
      have := w.val[i.val].hBounds
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [IScalarTy.numBits] at this; omega)
    have key : ∀ v : U64, v.val ≤ m.val → (v.val : ZMod m.val) * (w.val[i.val].val.natAbs : ℕ) = (w.val[i.val].val : ZMod m.val) * x.val[i.val].val →
        let s' := core.num.U64.wrapping_add s (core.num.U64.wrapping_mul v ⟨BitVec.ofNat 64 w.val[i.val].val.natAbs⟩)
        s'.val ≤ (∑ j ∈ range (i.val + 1), (w.val[j]!).val.natAbs) * m.val ∧
          (s'.val : ZMod m.val) = ∑ j ∈ range (i.val + 1), ((w.val[j]!).val : ZMod m.val) * ((nats x.val)[j]! : ℕ) := by
      intro v hv ev s'
      have b : v.val * w.val[i.val].val.natAbs ≤ w.val[i.val].val.natAbs * m.val := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hv
      have es : s'.val = s.val + v.val * w.val[i.val].val.natAbs := by
        simp only [s', core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, ab,
          Refine.Mldsa.size64]
        omega
      rw [es, sum_range_succ, sum_range_succ, Nat.add_mul, getElem!_pos w.val i.val hi, nx]
      exact ⟨by omega, by push_cast; rw [h2, ← ev]⟩
    split
    · rename_i neg
      have neg : w.val[i.val].val < 0 := by scalar_tac
      have ev : (core.num.U64.wrapping_sub m x.val[i.val]).val = m.val - x.val[i.val].val := by
        have := m.hBounds
        simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, UScalarTy.numBits] at *; omega
      simp only [bind_tc_ok, spec_ok]
      refine ⟨_, rfl, key _ (by omega) ?_⟩
      rw [ev, Nat.cast_sub lt.le, ZMod.natCast_self, ← Int.cast_natCast (R := ZMod m.val) (Int.natAbs _), Int.ofNat_natAbs_of_nonpos neg.le]
      push_cast; ring
    · rename_i pos
      have pos : 0 ≤ w.val[i.val].val := by scalar_tac
      simp only [bind_tc_ok, spec_ok]
      refine ⟨_, rfl, key _ lt.le ?_⟩
      rw [← Int.cast_natCast (R := ZMod m.val) (Int.natAbs _), Int.natAbs_of_nonneg pos, mul_comm]
  · rintro it it' s e h
    simp only [list.weighed_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩

theorem on_gamma_spec (cc : Array I64 256#usize) (h : ∀ i < 256, |(cc.val[i]!).val| ≤ 49) : list.on_gamma cc profile.GAMMA ⦃ r =>
    ∀ i < 128, (r.val[i]!).val = (if i = 0 then (1 : ℤ) else 2) * (cc.val[i]!).val ⦄ := by
  unfold list.on_gamma list.on_gamma_loop
  refine spec_mono (fill_loop _ (fun i x => x.val = (if i = 0 then (1 : ℤ) else 2) * (cc.val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · intro i it it' x _ hi e _ _
    have hi : i.val < 128 := by simpa using hi
    have b := abs_le.1 (h i.val (by omega))
    rw [getElem!_pos cc.val i.val (by simp; omega)] at b
    simp only [list.on_gamma_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    by_cases z : i = 0#usize
    · rw [if_pos z]
      step as ⟨u, hu⟩
      step as ⟨y, hy⟩
      exact ⟨u, by subst z; simp [hu], by rw [hy]⟩
    · rw [if_neg z]
      have z : i.val ≠ 0 := fun c => z (UScalar.eq_of_val_eq c)
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨y, hy⟩
      exact ⟨v, by rw [if_neg z, hv, hu, getElem!_pos cc.val i.val (by simp; omega)], by rw [hy]⟩
  · intro it it' x e
    simp [list.on_gamma_loop.body, e]

theorem ints_at {n : ℕ} {l : List I64} {c : Fin n → ℤ} (h : IntsAre l c) (i : Fin n) : (l[i.val]!).val = c i := by
  have hl : i.val < l.length := h.length ▸ i.isLt
  have := congrArg (·[i.val]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, List.getElem?_eq_getElem hl, Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i.val hl]; exact this
theorem twice_le {c : Chal} (h1 : ∀ i, |c i| ≤ 1) (h : ∑ i, |c i| ≤ 49) (k : Fin 256) :
    |Common.Negacyclic.mul c (Common.Negacyclic.conj c) k| ≤ 49 := by
  rw [Common.Negacyclic.mul_comm', Common.Negacyclic.mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ?_).trans h)
  have b : |Common.Negacyclic.conj c (k - e)| ≤ 1 := by unfold Common.Negacyclic.conj; split <;> simp [h1]
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  split <;> simpa using b

variable [X : Ext]
theorem number_spec (W : Words64) (s : Signer) (hs : ServedSigner s) (r : moulin_core.pick.Pick) (x : Chosen) (a : stock.Ready) (kit : items.Kit)
    (hr : IsPick r x) (hx : MoulinTables.Fit x.pick.c) (ha : FitAttempt s.share.group.profile a.data)
    (hk : kit.mask.val < m₀ s.share.group.profile) : let p := s.share.group.profile
    Signer.number s r a kit ⦃ v => v.val < m₀ p ∧
      v.val = maskedPoint (m₀ p) x.pick.c (nats a.data.u.val) (nats (if Three p then (working s).gamma else a.data.gamma).val) kit.mask.val ⦄ := by
  intro p
  obtain ⟨-, -, -, hc, hcc⟩ := hr
  obtain ⟨-, h1, h49⟩ := hx
  have hp := hs.share.group.row
  have sz := wide_sizes hp
  have hg : Sized 128 (m₀ p) (if Three p then (working s).gamma else a.data.gamma).val := by
    have := ha.gamma
    unfold m₀ ifTwo at *
    split
    · exact hs.gamma ‹_›
    · rwa [if_neg ‹_›] at this
  have cc49 : ∀ i < 256, |(r.cc.val[i]!).val| ≤ 49 := fun i hi => by rw [ints_at hcc ⟨i, hi⟩]; exact twice_le h1 h49 _
  unfold Signer.number
  step
  step with holds_spec as ⟨b, hb⟩
  simp only [hb, if_true, bind_tc_ok]
  step with on_gamma_spec r.cc cc49 as ⟨w, hw⟩
  step as ⟨m, hm⟩
  have wb : ∑ i ∈ range 128, (w.val[i]!).val.natAbs ≤ 128 * 98 := by
    refine (sum_le_card_nsmul _ _ 98 fun i hi => ?_).trans (by simp)
    have hi := mem_range.1 hi
    have := abs_le.1 (cc49 i (by omega))
    rw [hw i hi]; split <;> omega
  have cb : ∑ i ∈ range 256, (r.c.val[i]!).val.natAbs ≤ 49 := by
    rw [sum_range]
    have : ((∑ i : Fin 256, (r.c.val[i.val]!).val.natAbs : ℕ) : ℤ) ≤ 49 := by
      push_cast; exact (sum_congr rfl fun i _ => by rw [ints_at hc i]).trans_le h49
    exact_mod_cast this
  have mb : m.val < 2 ^ 49 ∧ 0 < m.val := by rw [hm]; omega
  have wm := Nat.mul_le_mul_right m.val wb
  have cm := Nat.mul_le_mul_right m.val cb
  step with three_spec p as ⟨b1, hb1⟩
  refine spec_bind (Pₘ := fun y => y.1 = a ∧ y.2.val ≤ 128 * 98 * m.val ∧ (y.2.val : ZMod m.val) =
      ∑ i ∈ range 128, ((w.val[i]!).val : ZMod m.val) * ((nats (if Three p then (working s).gamma else a.data.gamma).val)[i]! : ℕ)) ?_ ?_
  · have one : ∀ g : alloc.vec.Vec U64, Sized 128 (m₀ p) g.val → list.weighed w.to_slice g.deref m ⦃ y => y.val ≤ 128 * 98 * m.val ∧
        (y.val : ZMod m.val) = ∑ i ∈ range 128, ((w.val[i]!).val : ZMod m.val) * ((nats g.val)[i]! : ℕ) ⦄ := fun g hg =>
      spec_mono (weighed_spec 128 _ _ m (by simp) (by simp [hg.1]) (by simpa [hm] using hg.2)
        (by rw [Array.val_to_slice]; omega)) fun y hy => by
        rw [Array.val_to_slice, deref_val] at hy
        exact ⟨by omega, hy.2⟩
    split
    · rw [if_pos (hb1.1 ‹_›)] at hg ⊢
      simp only [lift, gamma_eq, bind_tc_ok]
      step with one _ hg as ⟨y, y1, y2⟩
      exact ⟨y1, y2⟩
    · rw [if_neg (mt hb1.2 ‹_›)] at hg ⊢
      simp only [lift, bind_tc_ok]
      step with one _ hg as ⟨y, y1, y2⟩
      exact ⟨y1, y2⟩
  · rintro ⟨a', part⟩ ⟨rfl, hp1, hp2⟩
    dsimp only at hp1 hp2
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    step with weighed_spec 256 r.c.to_slice a'.data.u.deref m (by simp) (by simp [ha.u.1]) (by simpa [hm] using ha.u.2)
      (by rw [Array.val_to_slice]; omega) as ⟨y, y1, y2⟩
    simp only [Array.val_to_slice, deref_val] at y1 y2
    refine spec_mono (modulo_spec _ m mb.2 (by omega)) fun v hv => ?_
    have es : (core.num.U64.wrapping_add (core.num.U64.wrapping_add y part) kit.mask).val = y.val + part.val + kit.mask.val := by
      simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64]; omega
    rw [es] at hv
    refine ⟨by rw [hv, ← hm]; exact Nat.mod_lt _ mb.2, ?_⟩
    rw [hv, maskedPoint, ← hm, ← ZMod.val_natCast]
    congr 1
    push_cast
    rw [y2, hp2, MoulinTables.Two.weigh, sum_range, sum_range]
    congr 2
    · exact sum_congr rfl fun i _ => by rw [ints_at hc i]
    · refine sum_congr rfl fun i _ => ?_
      rw [hw i i.isLt, show (r.cc.val[i.val]!).val = _ from ints_at hcc (i.castLE (by norm_num)), MoulinTables.Two.weight]
      simp only [Fin.ext_iff, Fin.val_zero]

end Refine.Frazil.Proof.Lists
