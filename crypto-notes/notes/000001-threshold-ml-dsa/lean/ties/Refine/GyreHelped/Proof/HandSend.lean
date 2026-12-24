import Refine.GyreHelped.Proof.HandParts
/-! # The sender -/
noncomputable section
namespace Refine.GyreHelped.Hand
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow

theorem nats_at {ty : UScalarTy} {n : ℕ} {v : List (UScalar ty)} {A : List (Fin n)} (h : nats v = A.map Fin.val) {i : ℕ}
    (hi : i < A.length) : v[i]!.val = A[i].val := by
  have lv : v.length = A.length := by simpa using congrArg List.length h
  have := congrArg (·[i]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (lv ▸ hi : i < v.length),
    Option.map_some, Option.some.injEq] at this
  rwa [getElem!_pos v i (lv ▸ hi)]
theorem nats_len {ty : UScalarTy} {n : ℕ} {v : List (UScalar ty)} {A : List (Fin n)} (h : nats v = A.map Fin.val) :
    v.length = A.length := by simpa using congrArg List.length h
theorem forall₂_at {α β : Type} [Inhabited α] {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {i : ℕ}
    (hi : i < m.length) : R l[i]! m[i] := by
  obtain ⟨h1, h2⟩ := List.forall₂_iff_get.1 h
  rw [getElem!_pos l i (h1 ▸ hi)]; exact h2 i (h1 ▸ hi) hi
theorem forall₂_of_at {α β : Type} [Inhabited α] {R : α → β → Prop} {l : List α} {m : List β} (hl : l.length = m.length)
    (h : ∀ i (hi : i < m.length), R l[i]! m[i]) : List.Forall₂ R l m :=
  List.forall₂_iff_get.2 ⟨hl, fun i h1 h2 => by have := h i h2; rwa [getElem!_pos l i h1] at this⟩
theorem forall₂_fin {α : Type} [Inhabited α] {n : ℕ} {R : α → Fin n → Prop} {l : List α} :
    List.Forall₂ R l (List.finRange n) ↔ l.length = n ∧ ∀ i : Fin n, R l[i.val]! i := by
  constructor
  · intro h
    refine ⟨by simpa using h.length_eq, fun i => ?_⟩
    have := forall₂_at h (i := i) (by simp)
    rwa [List.getElem_finRange] at this
  · intro ⟨h1, h2⟩
    exact forall₂_of_at (by simpa using h1) fun i hi => by rw [List.getElem_finRange]; exact h2 ⟨i, by simpa using hi⟩
theorem strings_at {N : Usize} {n : ℕ} {v : List (Array U8 N)} {f : Fin n → Bytes} (h : Strings v (ofFn f)) :
    v.length = n ∧ ∀ i : Fin n, bytes v[i.val]!.val = f i := by
  have lv : v.length = n := by simpa using congrArg List.length h
  refine ⟨lv, fun i => ?_⟩
  have := congrArg (·[i.val]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, dif_pos i.2, List.getElem?_eq_getElem (lv ▸ i.2 : i.val < v.length),
    Option.map_some, Option.some.injEq] at this
  rwa [getElem!_pos v i.val (lv ▸ i.2)]
theorem holds_words {l : List U32} {n : ℕ} (hl : l.length = n) (h : ∀ a ∈ l, a.val < q) :
    Holds l (ofFn fun i : Fin n => (l[i.val]!.val : Fq)) :=
  holds_ofFn hl fun i => is_of_lt (mem_iff_at.1 h i (hl ▸ i.2))
theorem _root_.Refine.GyreHelped.Holds.below {l x} (h : Holds l x) : ∀ a ∈ l, a.val < q := (h.mem (p := (· < q))).2 fun y _ => y.val_lt

theorem fits_spec (x : circuit.Ready) (k : Usize) : hand_off.fits x k ⦃ b => b = true ↔ ∃ g : Ready k.val, IsReady x g ⦄ := by
  unfold hand_off.fits
  have hN := N1_val
  have hN' := N2_val
  have hQ := Q_val
  refine spec_bind (Pₘ := fun y => y = true ↔ x.xi.val.length = 1280 ∧ x.x.val.length = 1536 ∧ x.e.val.length = 1536 ∧
    x.m.val.length = 1280) ?_ fun y1 e1 => ?_
  · simp only [nums, hN, hN']
    split_ifs <;> simp [*]
  refine spec_bind (Pₘ := fun y => y = true ↔ y1 = true ∧ x.d.val.length = k.val ∧ x.void.val.length = k.val) ?_ fun y3 e3 => ?_
  · simp only [nums]
    split_ifs <;> simp [*]
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  step as ⟨b4, hb4⟩
  rw [deref_val, hQ] at hb1 hb2 hb3 hb4
  have loop : ∀ u v, hand_off.fits_loop ⟨0#usize, x.d.len⟩ x.d u v ⦃ l w =>
      (l = true ↔ u = true ∧ ∀ j < x.d.val.length, x.d.val[j]!.val.length = 1536) ∧
      (w = true ↔ v = true ∧ ∀ j < x.d.val.length, ∀ a ∈ x.d.val[j]!.val, a.val < q) ⦄ := fun u v => by
    unfold hand_off.fits_loop
    refine index_loop _ (fun n (z : Bool × Bool) => (z.1 = true ↔ u = true ∧ ∀ j < n, x.d.val[j]!.val.length = 1536) ∧
      (z.2 = true ↔ v = true ∧ ∀ j < n, ∀ a ∈ x.d.val[j]!.val, a.val < q)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨l, w⟩ hi e ⟨h1, h2⟩
      have hi : i.val < x.d.val.length := by simpa using hi
      simp only [hand_off.fits_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      refine spec_bind (Pₘ := fun y => y = true ↔ l = true ∧ x.d.val[i.val]!.val.length = 1536) ?_ fun l' hl => ?_
      · split
        · step with vec_at x.d i hi as ⟨r, hr⟩
          rw [← hr]; simp only [nums, hN']; simp [*]
        · simp [*]
      step with vec_at x.d i hi as ⟨r, hr⟩
      step as ⟨b, hb⟩
      rw [deref_val, hQ, hr] at hb
      simp only at h1 h2
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [hl, h1, Nat.forall_lt_succ_right, and_assoc]
      · simp only [Bool.and_eq_true, hb, h2, Nat.forall_lt_succ_right, and_assoc]
    · rintro it it' ⟨l, w⟩ e h
      simp only [hand_off.fits_loop.body, e, bind_tc_ok]
      rw [vec_len_val] at h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨l, w, hl, hw⟩
  have key : (l = true ∧ w = true) ↔ ∃ g : Ready k.val, IsReady x g := by
    simp only [hl, hw, e3, e1, Bool.and_eq_true, hb1, hb2, hb3, hb4]
    constructor
    · rintro ⟨⟨⟨⟨l1, l2, l3, l4⟩, l5, l6⟩, d1⟩, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, d2⟩
      refine ⟨⟨_, _, _, _, fun s => (x.void.val[s.val]!, fun c => x.d.val[s.val]!.val[c.val]!.val)⟩, holds_words l1 b1,
        holds_words l2 b2, holds_words l3 b3, holds_words l4 b4, forall₂_fin.2 ⟨l5, fun s => ?_⟩, ?_⟩
      · exact holds_words (d1 s (by simp [l5])) (d2 s (by simp [l5]))
      · exact List.ext_getElem (by simp [l6]) fun i h1 h2 => by rw [List.getElem_ofFn]; exact (getElem!_pos x.void.val i h1).symm
    · rintro ⟨g, h1, h2, h3, h4, h5, h6⟩
      obtain ⟨h5, h7⟩ := forall₂_fin.1 h5
      exact ⟨⟨⟨⟨h1.len, h2.len, h3.len, h4.len⟩, h5, by simp [h6]⟩, fun j hj => (h7 ⟨j, h5 ▸ hj⟩).len⟩,
        ⟨⟨⟨h1.below, h2.below⟩, h3.below⟩, h4.below⟩, fun j hj => (h7 ⟨j, h5 ▸ hj⟩).below⟩
  rw [← key]
  cases l <;> simp [ct.open]

theorem fit_spec (x : circuit.Ready) : hand_off.shown_loop0 ⟨0#usize, x.d.len⟩ x.d (x.d.len = x.void.len) ⦃ b =>
    b = true ↔ x.d.val.length = x.void.val.length ∧ ∀ v ∈ x.d.val, v.val.length = 1536 ⦄ := by
  unfold hand_off.shown_loop0
  have hN' := N2_val
  refine spec_mono (all_loop _ (fun j => x.d.val[j]!.val.length = 1536) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' y _ hi e
    simp only [hand_off.shown_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    split
    · step with vec_at x.d i (by simpa using hi) as ⟨r, hr⟩
      rw [← hr]
      exact ⟨_, rfl, by simp only [nums, hN']; simp [*]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' y e
    simp [hand_off.shown_loop0.body, e]
  · rw [h, mem_iff_at]
    simp [nums]
theorem shown_unfit (x : circuit.Ready) (h : x.d.val.length ≠ x.void.val.length ∨ ∃ v ∈ x.d.val, v.val.length ≠ 1536) :
    hand_off.shown x ⦃ b => b.val = [] ⦄ := by
  unfold hand_off.shown
  step with fit_spec x as ⟨b, hb⟩
  rw [if_neg fun t => h.elim (· (hb.1 t).1) fun ⟨v, hv, n⟩ => n ((hb.1 t).2 v hv)]
  exact (spec_ok _).2 rfl

theorem range_flatMap {α β : Type} {n : ℕ} {f : Fin n → α} {g : α → List β} {g' : ℕ → List β} (h : ∀ i : Fin n, g (f i) = g' i) :
    (ofFn f).flatMap g = (List.range n).flatMap g' := by
  rw [List.flatMap_def, List.flatMap_def, List.map_ofFn, ofFn_eq_range (f := g ∘ f) (g := g') h]

theorem shown_spec [Wide] {k : ℕ} {x} {g : Ready k} (hx : IsReady x g) (hk : k ≤ 1024) : hand_off.shown x ⦃ b => bytes b.val = g.shown ⦄ := by
  unfold hand_off.shown
  have hU := usize_max
  have hN := N2_val
  have lv : x.void.val.length = k := by simp [hx.void]
  obtain ⟨ld, hd⟩ := forall₂_fin.1 hx.d
  step with fit_spec x as ⟨ft, hft⟩
  rw [if_pos (hft.2 ⟨ld.trans lv.symm, mem_iff_at.2 fun j hj => (hd ⟨j, ld ▸ hj⟩).len⟩)]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (Pₘ := fun r => bytes r.val = g.shown) ?_ fun r hr => by simpa [ct.open_slice] using hr
  unfold hand_off.shown_loop1
  let L (s : ℕ) : Bytes := if h : s < k then Lane.bytes ((g.lane ⟨s, h⟩).1, fun c => .ofNat 1024 ((g.lane ⟨s, h⟩).2 c).val) else []
  refine spec_mono (append_loop _ byte L _ _ ?_ ?_) fun r hr => ?_
  · intro i it it' y hi e hy
    have hi : i.val < k := by simpa [lv] using hi
    have ly : y.val.length = 3073 * i.val := by
      have := congrArg List.length hy
      rw [List.length_map, List.length_append, flatMap_length (w := 3073) _ _ fun s hs => by
        simp only [L, dif_pos ((List.mem_range.1 hs).trans hi), Lane.bytes_length]] at this
      simpa using this
    simp only [hand_off.shown_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_at x.void i (by omega) as ⟨b, hb⟩
    step as ⟨f, hf⟩
    step as ⟨o1, ho1⟩
    have hs := hd ⟨i, hi⟩
    have ls := hs.len
    let D (c : ℕ) : Bytes := le 2 (x.d.val[i.val]!.val[c]!.val % 1024)
    have inner : hand_off.shown_loop1_loop0 ⟨0#usize, key.N2⟩ x.d o1 i ⦃ r =>
        r.val.map byte = o1.val.map byte ++ (List.range key.N2.val).flatMap D ⦄ := by
      unfold hand_off.shown_loop1_loop0
      refine append_loop _ byte D _ _ ?_ ?_
      · intro c it it' z hc e hz
        have lz : z.val.length = o1.val.length + 2 * c.val := by
          have := congrArg List.length hz
          rwa [List.length_map, List.length_append, flatMap_length (w := 2) _ _ fun s hs => le_length _ _, List.length_map,
            List.length_range] at this
        have lo : o1.val.length = y.val.length + 1 := by simp [ho1]
        simp only [hand_off.shown_loop1_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
        step with vec_at x.d i (by omega) as ⟨v, hv⟩
        step with vec_at v c (by rw [hv]; simp only at ls; omega) as ⟨w, hw⟩
        step as ⟨low, hlow⟩
        step as ⟨a, ha⟩
        step as ⟨z1, hz1⟩
        step as ⟨a2, ha2⟩
        step as ⟨a3, ha3⟩
        step as ⟨z2, hz2⟩
        refine ⟨z2, ?_, rfl⟩
        rw [hz2, hz1, List.append_assoc, List.map_append]
        congr 1
        simp only [D, ← hv, ← hw, ← hlow]
        have : low.val < 1024 := by omega
        have v1 : a.val = low.val % 256 := by rw [ha]; simp [UScalar.cast_val_eq]
        have v3 : a3.val = low.val / 256 % 256 := by rw [ha3]; simp [UScalar.cast_val_eq, ha2, Nat.shiftRight_eq_div_pow]
        simp [le, List.range_succ, Fin.ext_iff, v1, v3]
      · intro it it' z e
        simp [hand_off.shown_loop1_loop0.body, e]
    step with inner as ⟨o2, ho2⟩
    refine ⟨o2, ?_, rfl⟩
    rw [ho2, ho1, List.map_append, List.append_assoc]
    congr 1
    simp only [L, dif_pos hi, List.map_cons, List.map_nil, List.singleton_append]
    unfold Lane.bytes
    refine congrArg₂ _ ?_ ?_
    · have : b = (g.lane ⟨i, hi⟩).1 := by rw [hb, hx.void, getElem!_pos _ i.val (by simpa using hi), List.getElem_ofFn]
      rw [← this]
      refine Fin.ext (hf.trans ?_)
      cases b <;> rfl
    · rw [hN, show 1536 = 6 * 256 from rfl]
      refine (range_flatMap fun c => ?_).symm
      simp only [Fin.val_ofNat]
      rw [hs.ofFn_get c]
  · intro it it' y e
    simp [hand_off.shown_loop1.body, e]
  · rw [bytes, hr, Ready.shown, shownBytes]
    simp only [with_capacity_val, List.map_nil, List.nil_append, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, vec_len_val, lv]
    exact (range_flatMap fun s => by simp only [L, dif_pos s.2]).symm
end Refine.GyreHelped.Hand
