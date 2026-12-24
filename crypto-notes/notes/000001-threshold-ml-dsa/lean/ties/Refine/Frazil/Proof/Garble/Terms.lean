import Refine.Frazil.Proof.Garble.Kit
/-! # The terms of a body -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {r : Modulus} {m : ℕ}

namespace Terms
theorem label_val : items.LABEL.val = 52 := by simp [items.LABEL]
theorem put_get {T : Type} [Inhabited T] (l : List T) {i : ℕ} (v : T) (h : i < l.length) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

/-- The term at place i before its pads. -/
def bare (w v : ZMod m) (all labels steps : List ℕ) (i : ℕ) : ZMod m :=
  if i = 0 then w * v else w * (nth m labels (i - 1) + v * nth m steps (52 * all[(i - 1) / 52]! + (i - 1) % 52))
theorem weigh_spec (h : IsSmallModulus r m) {w : ZMod m} {n : ℕ} (a v : U64) (all : Slice Usize) (labels steps : Slice U32) (x : Slice U64)
    (ha : IsM a w) (hv : v.val < m) (hn : n ≤ 32) (hall : ∀ g ∈ nats all.val, g < n) (hl : labels.val.length = 52 * all.val.length)
    (hs : Sized (52 * n) m steps.val) (hx : x.val.length = 1 + 52 * all.val.length) : garble.weigh r (a, v) all (labels, steps) x ⦃ y =>
      nats y.val = vecMod m x.val.length (bare w v.val (nats all.val) (nats labels.val) (nats steps.val)) ⦄ := by
  have := usize_big
  have h31 := h.2.1
  have la := ha.lt h.1
  have L := label_val
  unfold garble.weigh garble.weigh_loop
  dsimp only
  step with mulM_spec h a v (mul_lt_M (by omega) (by omega)) as ⟨first, hf⟩
  rw [ha.cast h.1] at hf
  have lf := hf.lt h.1
  step as ⟨x1, h1⟩
  have l1 : x1.val.length = x.val.length := by simp [h1]
  step as ⟨i1, e1⟩
  have e1 : i1.val = 52 * all.val.length := by scalar_tac
  refine index_loop _ (fun k (y : Slice U64) => y.val.length = x.val.length ∧
    ∀ j < k + 1, IsM y.val[j]! (bare w v.val (nats all.val) (nats labels.val) (nats steps.val) j)) _ _ _ _ (by simp) ⟨l1, fun j hj => ?_⟩ ?_ ?_
  · obtain rfl : j = 0 := by simpa using hj
    rw [h1, Slice.set_val_eq, put_get _ _ (by simp; omega), if_pos (by simp)]
    exact hf
  · rintro i it it' y hi e ⟨g1, g2⟩
    simp only [garble.weigh_loop.body, e, bind_tc_ok]
    step as ⟨a1, b1⟩
    have c1 : a1.val < all.val.length := by rw [b1, L]; omega
    step as ⟨a2, b2⟩
    have c2 : a2.val < n := b2 ▸ lt_of_nats hall c1
    step as ⟨a3, b3⟩
    step as ⟨a4, b4⟩
    rw [L] at b1 b3 b4
    step as ⟨a5, b5⟩
    have c5 : a5.val < steps.val.length := by rw [hs.1]; omega
    step as ⟨a6, b6⟩
    step as ⟨st, bs⟩
    step as ⟨a7, b7⟩
    step as ⟨a8, b8⟩
    have c6 : st.val < m := by rw [bs, U32.cast_U64_val_eq, b6]; exact hs.2 _ (List.getElem_mem _)
    have c8 : a8.val < 2 ^ 32 := by rw [b8, U32.cast_U64_val_eq]; exact a7.hBounds
    step with mulM_spec h a a8 (mul_lt_M (by omega) c8) as ⟨a9, b9⟩
    step as ⟨a10, b10⟩
    have pr : first.val * st.val ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
    have c10 : a10.val = first.val * st.val := by
      rw [b10, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64]; exact Nat.mod_eq_of_lt (by omega)
    have := b9.lt h.1
    step with addM_spec h a9 a10 (by omega) as ⟨a11, b11⟩
    step as ⟨a12, b12⟩
    step as ⟨y1, hy⟩
    refine ⟨_, rfl, by simp [hy, g1], fun j hj => ?_⟩
    rw [hy, Slice.set_val_eq, put_get _ _ (by omega)]
    split
    · subst j
      convert b11 using 1
      rw [bare, if_neg (by omega), show a12.val - 1 = i.val by omega, nats_get _ (b1 ▸ c1), nth_nats _ (show i.val < _ by omega),
        show 52 * (all.val[i.val / 52]'(b1 ▸ c1)).val + i.val % 52 = a5.val by rw [b5, b3, b4, b2]; simp only [b1],
        nth_nats _ c5, b9.cast h.1, c10, Nat.cast_mul, hf.cast h.1, ha.cast h.1, b8, bs, U32.cast_U64_val_eq, U32.cast_U64_val_eq, b7, b6]
      ring
    · exact g2 j (by omega)
  · rintro it it' y e ⟨g1, g2⟩
    simp only [garble.weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, residues_of g1 fun j hj => g2 j (by omega)⟩

theorem add_pad_spec (h : IsSmallModulus r m) {t l j} (s : mldsa.keccak.Stream) (plus : Bool) (pad x : Slice U64) (hs : Gives s t 0)
    (hp : pad.val.length = x.val.length) (hx : ∀ a ∈ nats x.val, a < m) (e : manyBelowM m t x.val.length 0 = some (l, j)) :
    garble.add_pad r (s, plus) pad x ⦃ s' pad' y => s'.2 = plus ∧ Gives s'.1 t j ∧ pad'.val.length = x.val.length ∧
      nats y.val = vecMod m x.val.length fun i => nth m (nats x.val) i + if plus then nth m l i else -nth m l i ⦄ := by
  unfold garble.add_pad
  step with drawM_spec h s pad hs (hp ▸ e) as ⟨s1, d, g1, g2⟩
  obtain ⟨f1, f2⟩ := manyBelowM_facts (by have := h.1; omega) e
  have ld : d.val.length = x.val.length := by rw [← nats_length, g1, f1]
  cases plus
  · simp only [Bool.false_eq_true, if_false]
    step with subV_spec h x d ld.ge hx (g1 ▸ f2) as ⟨y, hy⟩
    exact ⟨g2, ld, by simp only [hy, g1, sub_eq_add_neg]⟩
  · simp only [if_true]
    step with addV_spec h x d ld.ge hx (g1 ▸ f2) as ⟨y, hy⟩
    exact ⟨g2, ld, by simp only [hy, g1]⟩

theorem add_pads_spec (h : IsSmallModulus r m) (pads : Slice (mldsa.keccak.Stream × Bool)) (t : List (Tape × Bool)) (pad x : Slice U64) {d}
    (ht : List.Forall₂ (fun s t => Gives s.1 t.1 0 ∧ s.2 = t.2) pads.val t) (hp : pad.val.length = x.val.length)
    (hx : ∀ a ∈ nats x.val, a < m) (e : t.mapM (fun t => (manyBelowM m t.1 x.val.length 0).map fun y => (y.1, t.2)) = some d) :
    garble.add_pads r pads pad x ⦃ pads' pad' y => pad'.val.length = x.val.length ∧
      List.Forall₂ (fun s t => s.2 = t.2 ∧ ∃ e ∈ manyBelowM m t.1 x.val.length 0, Gives s.1 t.1 e.2) pads'.val t ∧
      nats y.val = vecMod m x.val.length fun i => nth m (nats x.val) i + (d.map fun y => if y.2 then nth m y.1 i else -nth m y.1 i).sum ⦄ := by
  obtain ⟨ld, hd⟩ := mapM_some e
  obtain ⟨lt, ht⟩ := List.forall₂_iff_get.1 ht
  have m0 : 0 < m := by have := h.1; omega
  unfold garble.add_pads garble.add_pads_loop
  refine index_loop _ (fun k (z : Slice (mldsa.keccak.Stream × Bool) × Slice U64 × Slice U64) => z.1.val.length = t.length ∧
    (∀ o (h1 : o < z.1.val.length) (h2 : o < t.length), z.1.val[o].2 = t[o].2 ∧
      if o < k then ∃ e ∈ manyBelowM m t[o].1 x.val.length 0, Gives z.1.val[o].1 t[o].1 e.2 else Gives z.1.val[o].1 t[o].1 0) ∧
    z.2.1.val.length = x.val.length ∧ nats z.2.2.val = vecMod m x.val.length fun i =>
      nth m (nats x.val) i + ((d.take k).map fun y => if y.2 then nth m y.1 i else -nth m y.1 i).sum) _ _ _ _ (by simp)
    ⟨lt, fun o h1 h2 => ⟨(ht o h1 h2).2, by simpa using (ht o h1 h2).1⟩, hp, by simpa using (residues_nth hx).symm⟩ ?_ ?_
  · rintro o it it' ⟨a, b, y⟩ ho e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have ho : o.val < t.length := by rw [← lt]; simpa using ho
    have ly : y.val.length = x.val.length := by rw [← nats_length, g4, residues_len]
    simp only [garble.add_pads_loop.body, e, bind_tc_ok]
    step as ⟨sp, back, hs, hb⟩
    obtain ⟨s, plus⟩ := sp
    obtain ⟨k1, k2⟩ := g2 o.val (by omega) ho
    rw [if_neg (lt_irrefl _), ← hs] at k2
    rw [← hs] at k1
    obtain ⟨⟨l, j⟩, e1, e2⟩ := Option.map_eq_some_iff.1 (hd o.val ho)
    step with add_pad_spec h s plus b y k2 (g3.trans ly.symm) (g4 ▸ residues_lt m0 _) (ly ▸ e1) as ⟨s', b', y', f1, f2, f3, f4⟩
    refine ⟨_, rfl, by simp [hb, g1], fun o' h1 h2 => ?_, f3.trans ly, ?_⟩
    · simp only [hb, Slice.set_val_eq, List.getElem_set]
      split
      · subst o'
        exact ⟨f1.trans k1, by rw [if_pos (by omega)]; exact ⟨_, e1, f2⟩⟩
      · have := g2 o' (by omega) h2
        refine ⟨this.1, ?_⟩
        by_cases c : o' < o.val
        · rw [if_pos (by omega)]; simpa [c] using this.2
        · rw [if_neg (by omega)]; simpa [c] using this.2
    · dsimp only
      rw [f4, ly]
      refine residues_congr fun i hi => ?_
      rw [g4, nth_residues m0 _ hi, List.take_add_one, List.getElem?_eq_getElem (by omega), ← getElem!_pos d o.val (by omega), ← e2]
      simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        add_assoc, ← k1]
  · rintro it it' ⟨a, b, y⟩ e ⟨g1, g2, g3, g4⟩
    simp only [garble.add_pads_loop.body, e, bind_tc_ok]
    have L : (Slice.len pads).val = t.length := by rw [← lt]; simp
    rw [L] at g2 g4
    refine (spec_ok _).2 ⟨_, rfl, g3, List.forall₂_iff_get.2 ⟨g1, fun o h1 h2 => ?_⟩, by rwa [← ld, List.take_length] at g4⟩
    simpa [h2] using g2 o h1 h2

theorem put_label_spec (h : IsSmallModulus r m) (label room : Slice U64) (out : alloc.vec.Vec U8) (hl : room.val.length ≤ label.val.length)
    (ho : out.val.length + 33 ≤ Usize.max) : garble.put_label r label room out ⦃ room' y => room'.val.length = room.val.length ∧
      bytes y.val = bytes out.val ++ packed m ((List.range room.val.length).map fun i => (nats label.val)[i]! % m) ⦄ := by
  have m0 : 0 < m := by have := h.1; omega
  have h31 := h.2.1
  unfold garble.put_label garble.put_label_loop
  refine spec_bind (slice_loop _ (fun j v => v.val = (nats label.val)[j]! % m) room _ (by simp) ?_ ?_) fun z hz => ?_
  · intro i it it' o hi e h1 _
    simp only [garble.put_label_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with reduceM_spec h a as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    exact ⟨_, c, rfl, by rw [hc, ha, nats_get _ (by omega)], by simp [ho']⟩
  · intro it it' o e
    simp [garble.put_label_loop.body, e]
  have ez := nats_of hz.1 hz.2
  step with packM_spec h z (word_lt (m := m) (by
    rw [ez]; intro a ha; obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact Nat.mod_lt _ m0) (by omega)) as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec out a.to_slice (by simpa using ho) as ⟨y, hy⟩
  exact ⟨hz.1, by rw [hy, bytes_append, to_slice_val, ha, ez]⟩

theorem range_five {α : Type} (F : ℕ → List α) : ∀ c, (List.range (5 * c)).flatMap F =
    (List.range c).flatMap fun g => (List.range 5).flatMap fun t => F (5 * g + t)
  | 0 => rfl
  | c + 1 => by rw [Nat.mul_succ, List.range_add, List.flatMap_append, range_five F c, List.range_succ (n := c), List.flatMap_append,
      List.flatMap_map, List.flatMap_singleton]

theorem put_labels_spec (W : Words64) {w : garble.Walk} (hw : IsWalk w p) (labels room : Slice U64) (out : alloc.vec.Vec U8) {c : ℕ}
    (hc : c ≤ 32) (hl : labels.val.length = 52 * c) (hr : 52 ≤ room.val.length) (ho : out.val.length < 2 ^ 61) :
    garble.put_labels w labels room out ⦃ _ y => bytes y.val = bytes out.val ++ (List.range c).flatMap fun g =>
      (primes p).flatMap fun π => packed π ((List.range (countFor π)).map fun i => (nats labels.val)[52 * g + i]! % π) ⦄ := by
  have := big W
  have L := label_val
  unfold garble.put_labels garble.put_labels_loop
  step as ⟨i1, e1⟩
  have e1 : i1.val = c := by rw [e1, L]; simp [hl]
  step as ⟨i2, e2⟩
  refine index_loop _ (fun k (z : Slice U64 × alloc.vec.Vec U8) => z.1.val.length = room.val.length ∧
    z.2.val.length = out.val.length + 33 * k ∧ bytes z.2.val = bytes out.val ++ (List.range k).flatMap fun i => packed (primeAt p (i % 5))
      ((List.range (countFor (primeAt p (i % 5)))).map fun k => (nats labels.val)[52 * (i / 5) + k]! % primeAt p (i % 5))) _ _ _ _
    (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨a, y⟩ hi e ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    simp only [garble.put_labels_loop.body, e, bind_tc_ok]
    step as ⟨a1, b1⟩
    refine spec_bind (prime_entry hw a1 (by omega)) ?_
    rintro ⟨π, n, o⟩ ⟨k1, k2, -⟩
    have f := primeAt_facts p (show a1.val < 5 by omega)
    dsimp only at k1 k2 ⊢
    step as ⟨a2, b2⟩
    step as ⟨a3, b3⟩
    rw [L] at b3
    step as ⟨s, hs, ls⟩
    step as ⟨s1, back, h1, l1, hb⟩
    have l1 : s1.val.length = n.val := l1
    have ls : s.val.length = labels.val.length - a3.val := ls
    step with put_label_spec k1 s s1 y (by omega) (by omega) as ⟨s2, y1, f1, f2⟩
    refine ⟨_, rfl, by simp [hb, g1], ?_, ?_⟩
    · dsimp only
      rw [← bytes_length, f2]; simp; omega
    · dsimp only
      rw [f2, g3, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, l1, k2, ← b1]
      congr 4
      funext k
      rw [hs, ← b2, ← b3]
      simp [nats, List.getElem!_eq_getElem?_getD]
  · rintro it it' ⟨a, y⟩ e ⟨-, -, g3⟩
    simp only [garble.put_labels_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    show bytes y.val = _
    rw [g3, e2, e1, range_five, primes_eq]
    simp only [List.flatMap_map]
    congr 2
    funext g
    refine List.flatMap_congr fun t ht => ?_
    have ht : t < 5 := List.mem_range.1 ht
    rw [show (5 * g + t) % 5 = t by omega, show (5 * g + t) / 5 = g by omega]
end Terms
open Terms

theorem terms_spec (W : Words64) (h : InTwo p) (j : Usize) (y : items.Attempt) (steps : Slice U32) (z : garble.Answer)
    (pads : Slice (mldsa.keccak.Stream × Bool)) (t : List (Tape × Bool)) (out : alloc.vec.Vec U8) (hj : j.val < p.n.val)
    (hS : z.signers.val < 2 ^ p.n.val) (hG : z.garblers.val < 2 ^ p.n.val) (hl : (rising z.garblers.val).length = late p + 1)
    (hv : z.v.val < M₀ p) (hy : FitAttempt p y) (hs : Sized (52 * p.n.val) (M₀ p) steps.val) (ho : out.val.length < 2 ^ 60)
    (hp : List.Forall₂ (fun s t => Gives s.1 t.1 0 ∧ s.2 = t.2) pads.val t) {b}
    (e : b ∈ bodyTerms p j.val z.signers.val z.garblers.val z.v.val (nats y.labels.val) (nats steps.val) t) :
    garble.terms p j (y, steps) z pads out ⦃ pads' r => bytes r.val = bytes out.val ++ b ∧ List.Forall₂ (fun s t => s.2 = t.2 ∧
      ∃ e ∈ manyBelowM (M₀ p) t.1 (1 + 52 * (late p + 1)) 0, Gives s.1 t.1 e.2) pads'.val t ⦄ := by
  have := big W
  have L := label_val
  obtain ⟨s1, s2, s3, s4, -⟩ := h.sizes
  obtain ⟨w1, w2, w3⟩ := whole_facts p
  simp only [bodyTerms, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, hl] at e
  obtain ⟨d, e, rfl⟩ := e
  unfold garble.terms
  dsimp only
  step with walk_new_spec W h as ⟨w, hw⟩
  step with rising_spec as ⟨all, ha⟩
  have la : all.val.length = late p + 1 := by rw [← nats_length, ha, hl]
  step as ⟨i1, e1⟩
  have e1 : i1.val = 52 * (late p + 1) := by rw [e1, L]; simp [la]
  step as ⟨len, el⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 len rfl as ⟨v, _, lv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 len rfl as ⟨v1, _, lv1⟩
  step with lagrangeM_spec hw.whole (n := p.n.val) (by omega) w1 (fun x a b => w3 x a (by omega)) z.signers j hS hj as ⟨a, hwt⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have lv : v.slice.val.length = 1 + 52 * (late p + 1) := by rw [← e1, ← el]; exact lv
  have lv1 : v1.slice.val.length = 1 + 52 * (late p + 1) := by rw [← e1, ← el]; exact lv1
  have ly : y.labels.val.length = 52 * (late p + 1) := by rw [hy.labels.1, ifTwo, if_neg h.2]
  step with weigh_spec hw.whole a z.v all.deref y.labels.deref steps v.slice hwt hv (by omega : p.n.val ≤ 32)
    (by rw [deref_val, ha]; exact fun g hg => rising_lt hG hg) (by simp [ly, la]) hs (by rw [lv, deref_val, la]) as ⟨x1, h1⟩
  rw [lv, deref_val, deref_val, ha] at h1
  have l1 : x1.val.length = 1 + 52 * (late p + 1) := by rw [← nats_length, h1, residues_len]
  step with add_pads_spec hw.whole pads t v1.slice x1 hp (lv1.trans l1.symm) (h1 ▸ residues_lt (by omega) _) (l1 ▸ e) as ⟨pads', pad, x2, f1, f2, f3⟩
  rw [l1] at f1 f2 f3
  have l2 : x2.val.length = 1 + 52 * (late p + 1) := by rw [← nats_length, f3, residues_len]
  have at2 : ∀ i < 1 + 52 * (late p + 1), (nats x2.val)[i]! = (bare (weight (pointM (M₀ p)) 0 z.signers.val j.val) z.v.val
      (rising z.garblers.val) (nats y.labels.val) (nats steps.val) i +
      (d.map fun y => if y.2 then nth (M₀ p) y.1 i else -nth (M₀ p) y.1 i).sum).val := fun i hi => by
    rw [f3, h1, ← nth_residues (m := M₀ p) (by omega) (bare _ _ _ _ _) hi]
    simp [vecMod, hi]
  have l2' : (⟨x2⟩ : alloc.vec.Vec U64).length = 1 + 52 * (late p + 1) := l2
  step as ⟨i3, e3⟩
  have e3' := at2 0 (by omega)
  rw [nats_get _ (by omega)] at e3'
  have e3 : i3.val = _ := (congrArg UScalar.val e3).trans e3'
  have lt3 : i3.val < M₀ p := by
    haveI : NeZero (M₀ p) := ⟨by omega⟩
    rw [e3]; exact ZMod.val_lt _
  step with extend_spec out (core.num.U32.to_le_bytes (UScalar.cast .U32 i3)).to_slice (by simp; omega) as ⟨o1, ho1⟩
  step as ⟨s9, h9, l9⟩
  have l9 : s9.val.length = 52 * (late p + 1) := by rw [h9]; simp [l2]
  step with put_labels_spec W hw s9 pad o1 (c := late p + 1) (by omega) l9 (by omega) (by rw [ho1]; simp; omega) as ⟨_, o2, g⟩
  refine ⟨?_, f2⟩
  rw [g, ho1, bytes_append, to_slice_val, u32_to_le, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega), e3,
    List.append_assoc]
  congr 2
  refine List.flatMap_congr fun k hk => ?_
  have hk : k < late p + 1 := List.mem_range.1 hk
  rw [primes_eq]
  refine List.flatMap_congr fun π hπ => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hπ
  have c := (primeAt_facts p (List.mem_range.1 hu)).2.2.2.1
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have hi : i < 52 := (List.mem_range.1 hi).trans_le c
  have : (nats s9.val)[52 * k + i]! = (nats x2.val)[1 + (52 * k + i)]! := by
    rw [h9, Nat.add_comm 1]; simp [nats, List.getElem!_eq_getElem?_getD]
  rw [this, at2 _ (by omega), bare, if_neg (by omega), show 1 + (52 * k + i) - 1 = 52 * k + i by omega,
    show (52 * k + i) / 52 = k by omega, show (52 * k + i) % 52 = i by omega]
theorem bodyTerms_length (h : InTwo p) {j S G v labels steps t b} (hl : (rising G).length = late p + 1)
    (e : b ∈ bodyTerms p j S G v labels steps t) : b.length = termsBytes p := by
  simp only [bodyTerms, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, hl] at e
  obtain ⟨d, -, rfl⟩ := e
  rw [h.bytes.2.2.2.2.2, List.length_append, le_length, flatMap_len (n := 33 * 5) fun g _ => by
    rw [flatMap_len (n := 33) fun _ _ => packed_length .., primes_length], List.length_range]
theorem answers_holds : Answers := fun W _ h j y steps z pads t out hj hS hG hl hv hy hs ho hp _ e =>
  ⟨bodyTerms_length h hl e, terms_spec W h j y steps z pads t out hj hS hG hl hv hy hs ho hp e⟩

end Refine.Frazil.Proof
