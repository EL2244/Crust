import Refine.SeedEngineFirm.Proof.Dispute.Laws
import Refine.SeedEngineFirm.Proof.Loops
/-! # Weights and curves -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Proof

theorem powers_lt {n : ℕ} : ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ j ∈ l, j < n) → (l.map (2 ^ ·)).sum < 2 ^ n := fun {l} h h' => by
  rw [← List.sum_toFinset _ (h.imp Nat.ne_of_lt)]
  exact Nat.geomSum_lt le_rfl fun j hj => h' j (List.mem_toFinset.1 hj)
theorem set_of_spec (l : Slice Usize) (h : (nats l.val).Pairwise (· < ·)) (h' : ∀ j ∈ nats l.val, j < 32) :
    field.set_of l ⦃ r => r.val = ((nats l.val).map (2 ^ ·)).sum ⦄ := by
  unfold field.set_of field.set_of_loop
  refine index_loop _ (fun k (x : U32) => x.val = (((nats l.val).take k).map (2 ^ ·)).sum) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' x hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    have hi' : i.val < (nats l.val).length := by simpa using hi
    simp only [field.set_of_loop.body, e, lift, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l i hi) fun j ej => ?_
    have ej : (nats l.val)[i.val] = j.val := by simp [nats, ej]
    have lt : j.val < 32 := ej ▸ h' _ (List.getElem_mem _)
    step as ⟨y, ey⟩
    have ey : y.val = 1 * 2 ^ j.val := by
      rw [ey, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; rw [U32.size_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) lt
    have low : x.val < 2 ^ j.val := hx ▸ powers_lt (h.sublist (List.take_sublist ..)) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take, ← ej]
      exact List.pairwise_iff_getElem.1 h _ _ _ _ (by simp at hk; omega)
    refine ⟨_, rfl, ?_⟩
    rw [Rust.Scalar.or_high low ey, List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, ← hx, ej]; simp
  · rintro it it' x e hx
    simp only [field.set_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩

/-- Vectors of good elements that read as y hold y. -/
theorem allAre_of {l : alloc.vec.Vec (alloc.vec.Vec T)} {y : List (List R)} (h : l.val.map (·.val.map C.el) = y)
    (h' : ∀ v ∈ l.val, ∀ a ∈ v.val, C.good a) : AllAre C l y := by
  subst h
  exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v hv => ⟨h' v hv, rfl⟩)
theorem AllAre.get {l : alloc.vec.Vec (alloc.vec.Vec T)} {y : List (List R)} (h : AllAre C l y) (i : Usize) (hi : i.val < y.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec T)) l i ⦃ v => C.Are v.val y[i.val] ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec l i (hi.trans_eq h.length_eq.symm)) fun v e => e ▸ List.Forall₂.get h _ hi
theorem vec_head {β : Type} (v : alloc.vec.Vec β) (i : Usize) (h : i.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice β) v ⟨i⟩ ⦃ s => s.val = v.val.take i.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ v.slice h) fun _ e => e.1.trans (by simp [List.slice]; rfl)

variable {P : Plan} (L : Laws C P I) (hP : Valid P.terms)
include L hP
theorem at_slots_spec (U : U32) (j : Usize) (hU : U.val < 2 ^ P.terms.n.val) (hj : j.val < P.terms.n.val) :
    field.at_slots I P.terms U j ⦃ r => C.Are r.val ((List.range P.terms.slots.val).map (C.weight P.terms U.val j.val)) ⦄ := by
  unfold field.at_slots field.at_slots_loop
  simp only [L.rings.1, field.slots, bind_tc_ok]
  refine spec_bind (L.base hP _ rfl) fun base hb => spec_mono (list_loop _ C.el (C.weight P.terms U.val j.val) C.good _ _ rfl ?_ ?_)
    fun r h => ⟨h.2, h.1⟩
  · intro s it it' x hs e lx
    have S := L.smalls hP base hb
    have := usize_big; have := hP.2.2.1; have := hP.2.2.2.2.2.2
    simp only [field.at_slots_loop.body, e, bind_tc_ok]
    exact spec_bind (S.slot s hs) fun a ha => spec_bind (S.weight U j a _ hU hj (S.near _ _ ha)) fun w hw =>
      spec_bind (L.small base w _ hb (S.near _ _ hw).loose) fun t ht => spec_bind (alloc.vec.Vec.push_spec x t (by omega)) fun x' e' =>
      (spec_ok _).2 ⟨_, _, rfl, e', ht.2.trans (L.weight ..).symm, ht.1⟩
  · intro it it' x e
    simp [field.at_slots_loop.body, e]
theorem weights_spec {base} (hb : IsBase C P base) (U : U32) (l : Slice Usize) (hU : U.val < 2 ^ P.terms.n.val)
    (hl : ∀ j ∈ nats l.val, j < P.terms.n.val) {a y} (ha : C.IsPt a y) :
    field.weights I base U l a ⦃ r => C.Are r.val ((nats l.val).map fun j => C.at' U.val j y) ⦄ := by
  unfold field.weights field.weights_loop
  refine spec_mono (list_loop _ C.el (fun i => C.at' U.val (nats l.val)[i]! y) C.good _ _ rfl ?_ ?_) fun r h => ⟨h.2, h.1.trans ?_⟩
  · intro i it it' x hi e lx
    have S := L.smalls hP base hb
    have hi : i.val < l.val.length := by simpa using hi
    have := l.property
    simp only [field.weights_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l i hi) fun j ej => ?_
    have m : j.val ∈ nats l.val := ej ▸ List.mem_map_of_mem (List.getElem_mem _)
    have ej : (nats l.val)[i.val]! = j.val := by simp [nats, ej, hi]
    exact spec_bind (S.weight U j a _ hU (hl _ m) (S.near _ _ ha)) fun w hw =>
      spec_bind (L.small base w _ hb (S.near _ _ hw).loose) fun t ht => spec_bind (alloc.vec.Vec.push_spec x t (by omega)) fun x' e' =>
      (spec_ok _).2 ⟨_, _, rfl, e', ej ▸ ht.2, ht.1⟩
  · intro it it' x e
    simp [field.weights_loop.body, e]
  · exact List.ext_getElem (by simp) fun i h1 h2 => by
      simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos]
theorem to_slots_spec {base} (hb : IsBase C P base) (U : U32) (l : Slice Usize) (hU : U.val < 2 ^ P.terms.n.val)
    (hl : ∀ j ∈ nats l.val, j < P.terms.n.val) : field.to_slots I P.terms base U l ⦃ r =>
      AllAre C r ((List.range P.terms.slots.val).map fun s => (nats l.val).map fun j => C.at' U.val j (C.slot P.terms s)) ⦄ := by
  unfold field.to_slots field.to_slots_loop
  simp only [field.slots, bind_tc_ok]
  refine spec_mono (list_loop _ (fun v : alloc.vec.Vec T => v.val.map C.el) _ (fun v => ∀ a ∈ v.val, C.good a) _ _ rfl ?_ ?_)
    fun r h => allAre_of h.1 h.2
  · intro s it it' x hs e lx
    have := usize_big; have := hP.2.2.1; have := hP.2.2.2.2.2.2
    simp only [field.to_slots_loop.body, e, bind_tc_ok]
    exact spec_bind ((L.smalls hP base hb).slot s hs) fun a ha => spec_bind (weights_spec L hP hb U l hU hl ha) fun v hv =>
      spec_bind (alloc.vec.Vec.push_spec x v (by omega)) fun x' e' => (spec_ok _).2 ⟨_, _, rfl, e', hv.2, hv.1⟩
  · intro it it' x e
    simp [field.to_slots_loop.body, e]
theorem curve_new (hs : Staffed P.terms (preparers P)) : field.Curve.new I P.terms P.parties.preparers ⦃ r => IsCurve C r P ⦄ := by
  obtain ⟨-, -, -, lt, many⟩ := hs
  have big := usize_big
  have f31 : P.terms.f.val < 32 := by have := hP.2.1; have := hP.2.2.1; omega
  have holders : ∀ j ∈ listed (preparers P), j < P.terms.n.val := fun j hj => by
    by_contra c
    simpa [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] using (mem_listed.1 hj).2
  unfold field.Curve.new field.Curve.new_loop
  simp only [L.rings.1, bind_tc_ok]
  refine spec_bind (L.base hP _ rfl) fun base hb => spec_bind (members_spec _) fun all ea => ?_
  have ea : nats all.val = listed (preparers P) := ea
  have la : all.val.length = (members (preparers P)).card := by rw [← listed_length, ← ea, nats_length]
  have l32 := members_le (preparers P)
  have head {β : Type} {k : Slice Usize → Result β} {post : β → Prop}
      (h : ∀ s : Slice Usize, nats s.val = (listed (preparers P)).take (P.terms.f.val + 1) → k s ⦃ post ⦄) : (do
        let i ← P.terms.f + 1#usize
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Usize) all ⟨i⟩
        k s) ⦃ post ⦄ :=
    spec_bind (Usize.add_spec (by simp; omega)) fun i ei => spec_bind (vec_head all i (by simp at ei; omega)) fun s es =>
      h s (by rw [es, ← ea, show i.val = P.terms.f.val + 1 by simpa using ei]; simp [nats, List.map_take])
  have sorted := (listed_sorted (preparers P)).sublist (List.take_sublist (P.terms.f.val + 1) _)
  have low : ∀ j ∈ (listed (preparers P)).take (P.terms.f.val + 1), j < P.terms.n.val := fun j hj => holders j (List.mem_of_mem_take hj)
  refine head fun s es => spec_bind (set_of_spec s (es ▸ sorted) fun j hj => (mem_listed.1 (List.mem_of_mem_take (es ▸ hj))).1) fun U eU => ?_
  rw [es] at eU
  have hU : U.val < 2 ^ P.terms.n.val := eU ▸ powers_lt sorted low
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i ei => ?_
  have ei : i.val = P.terms.f.val + 1 := by simpa using ei
  refine spec_bind (push_loop (·.val) _ (fun k (v : alloc.vec.Vec T) => C.Are v.val (((listed (preparers P)).take (P.terms.f.val + 1)).map
    fun j => C.at' U.val j (C.point (listed (preparers P))[k]!))) (fun _ _ => True) _ _ _ (by simp; omega) trivial ?_ ?_) ?_
  · intro k it it' x _ hk e lx _
    have hk : k.val < all.val.length := by simpa using hk
    simp only [field.Curve.new_loop.body, e, bind_tc_ok]
    refine head fun s es => ?_
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec all k hk) fun j ej => ?_
    have m : j.val ∈ listed (preparers P) := ea ▸ ej ▸ List.mem_map_of_mem (List.getElem_mem _)
    have ej : (listed (preparers P))[k.val]! = j.val := by simp [← ea, nats, ej, hk]
    exact spec_bind ((L.smalls hP base hb).holder j (holders _ m)) fun a ha => spec_bind (weights_spec L hP hb U s hU (es ▸ low) ha) fun v hv =>
      spec_bind (alloc.vec.Vec.push_spec x v (by simp at lx; omega)) fun x' e' => (spec_ok _).2 ⟨_, _, rfl, e', by rwa [ej, ← es], trivial⟩
  · intro it it' x e
    simp [field.Curve.new_loop.body, e]
  rintro rest ⟨-, l, el, hl⟩
  refine head fun s es => spec_bind (to_slots_spec L hP hb U s hU (es ▸ low)) fun v hv => (spec_ok _).2 ⟨rfl, ?_, by rwa [es, eU] at hv⟩
  have e : (listed (preparers P)).drop (P.terms.f.val + 1) = (List.range' i.val (all.len.val - i.val)).map ((listed (preparers P))[·]!) :=
    List.ext_getElem (by simp [ei, la, listed_length]) fun k h1 h2 => by
      have : P.terms.f.val + 1 + k < (listed (preparers P)).length := by simp at h1; omega
      simp [ei, this]
  rw [AllAre, e, List.map_map, List.forall₂_map_right_iff, show rest.val = l by simpa using el, ← eU]
  exact hl
omit hP in
/-- The inner product of a row of weights with the first f + 1 points. -/
theorem row_dot {f : Usize} {U : ℕ} (many : f.val < (members U).card) (f32 : f.val < 32) {x : Slice T} {y} (h : C.Are x.val y)
    (hl : y.length = (members U).card) {v : alloc.vec.Vec T} {z}
    (hv : C.Are v.val (((listed U).take (f.val + 1)).map fun j => C.at' (((listed U).take (f.val + 1)).map (2 ^ ·)).sum j z))
    {β : Type} {k : T → Result β} {post : β → Prop} (hk : ∀ t, C.Is t (C.through f.val U y z) → k t ⦃ post ⦄) : (do
      let i ← f + 1#usize
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) x ⟨i⟩
      let t ← I.checkBigInst.WholeInst.dot v.deref s
      k t) ⦃ post ⦄ := by
  have big := usize_big
  have lx : x.val.length = y.length := Are.length h
  have lv : v.val.length = f.val + 1 := by rw [Are.length hv]; simp [listed_length]; omega
  refine spec_bind (Usize.add_spec (by simp; omega)) fun i ei => ?_
  have ei : i.val = f.val + 1 := by simpa using ei
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ x (by simp; omega)) fun s ⟨es, _⟩ => ?_
  have es : s.val = x.val.take (f.val + 1) := by simpa [List.slice, ei] using es
  refine spec_bind (L.whole.dot' (a := v.deref) (by rw [deref_val]; exact hv) (es ▸ Are.take h _) (by simp [es]; omega)) fun t ht => hk t ?_
  refine ⟨ht.1, ht.2.trans (congrArg List.sum (List.ext_getElem (by simp [listed_length]; omega) fun k h1 h2 => ?_))⟩
  have : k < y.length := by simp at h1; omega
  simp [this]
theorem curve_fits {a} (ha : IsCurve C a P) (hs : Staffed P.terms (preparers P)) {x : Slice T} {y} (h : C.Are x.val y)
    (hl : y.length = (members (preparers P)).card) : field.Curve.fits I a x ⦃ r => (r = true ↔ C.Fit P.terms.f.val (preparers P) y) ⦄ := by
  obtain ⟨-, -, -, -, many⟩ := hs
  obtain ⟨ef, rest, -⟩ := ha
  have f31 : P.terms.f.val < 32 := by have := hP.2.1; have := hP.2.2.1; omega
  have l32 := members_le (preparers P)
  have big := usize_big
  have lx : x.val.length = y.length := Are.length h
  have lr : a.rest.val.length = (members (preparers P)).card - (P.terms.f.val + 1) := by simpa [listed_length] using rest.length_eq
  unfold field.Curve.fits field.Curve.fits_loop
  rw [ef]
  refine spec_mono (all_loop _ (fun k => C.through P.terms.f.val (preparers P) y (C.point (listed (preparers P))[P.terms.f.val + 1 + k]!) =
    y.getD (P.terms.f.val + 1 + k) 0) _ _ _ (by simp) ?_ ?_) fun r hr => hr.trans ?_
  · intro k it it' g _ hk e
    have hk : k.val < a.rest.val.length := by simpa using hk
    simp only [field.Curve.fits_loop.body, e, bind_tc_ok]
    refine spec_bind (rest.get k (rest.length_eq ▸ hk)) fun v hv => ?_
    rw [List.getElem_map, List.getElem_drop, ← getElem!_pos] at hv
    refine row_dot L (by omega) f31 h hl hv fun t ht => spec_bind (Usize.add_spec (by simp; omega)) fun i ei =>
      spec_bind (Usize.add_spec (by simp at ei; omega)) fun j ej => spec_bind (slice_is h j (by simp at ei; omega)) fun t' ht' =>
      spec_bind (L.same t t' ht.1 ht'.1) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hb, ht.2, ht'.2, ej, show i.val = P.terms.f.val + 1 by simpa using ei]
  · intro it it' g e
    simp [field.Curve.fits_loop.body, e]
  · simp only [true_and, Dead.Fit, vec_len_val, lr]
    constructor
    · intro k b hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have hi' : P.terms.f.val + 1 + i < (listed (preparers P)).length := by simp at hi; omega
      simpa [hi'] using k i (by simp) (by rw [← listed_length]; omega)
    · intro k i _ hi
      have hi' : P.terms.f.val + 1 + i < (listed (preparers P)).length := by rw [listed_length]; omega
      have := k ((listed (preparers P))[P.terms.f.val + 1 + i], P.terms.f.val + 1 + i)
        (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      rwa [getElem!_pos (listed (preparers P)) _ hi']
theorem curve_value {a} (ha : IsCurve C a P) (hs : Staffed P.terms (preparers P)) {x : Slice T} {y} (h : C.Are x.val y)
    (hl : y.length = (members (preparers P)).card) (s : Usize) (h' : s.val < P.terms.slots.val) :
    field.Curve.value I a x s ⦃ r => C.Is r (C.through P.terms.f.val (preparers P) y (C.slot P.terms s.val)) ⦄ := by
  obtain ⟨-, -, -, -, many⟩ := hs
  obtain ⟨ef, -, slots⟩ := ha
  have f31 : P.terms.f.val < 32 := by have := hP.2.1; have := hP.2.2.1; omega
  unfold field.Curve.value
  rw [ef]
  refine spec_bind (slots.get s (by simpa using h')) fun v hv => ?_
  rw [List.getElem_map, List.getElem_range] at hv
  have := row_dot L (k := pure) (post := (C.Is · _)) (by omega) f31 h hl hv fun t ht => (spec_ok _).2 ht
  simpa only [bind_pure] using this

end Refine.SeedEngineFirm.Dispute
