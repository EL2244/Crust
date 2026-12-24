import Refine.GlazeLasting.Proof.Check.Powers
import Refine.GlazeLasting.Proof.Use.Code
/-! # Sums over lanes, column by column -/
noncomputable section
namespace Refine.GlazeLasting.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset

def Scales : Prop := ∀ {a c x X y Y}, IsZ a c → IsCols x X → IsCols y Y → session.scaled a x y ⦃ r => IsCols r (c • X + Y) ⦄
abbrev AreCols (a : List (Std.Array zq.Zq 31#usize)) (v : List Cols) : Prop := List.Forall₂ IsCols a v
theorem rel_of_fun {α β} [Inhabited α] {R : α → β → Prop} {x : List α} {n} {f : ℕ → β} (e : x.length = n) (h : ∀ i < n, R x[i]! (f i)) :
    List.Forall₂ R x ((List.range n).map f) :=
  List.forall₂_of_length_eq_of_get (by simp [e]) fun i h1 h2 => by have := h i (by omega); rw [getElem!_pos x i h1] at this; simpa using this
theorem rel_at {α β} [Inhabited α] {R : α → β → Prop} {x : List α} {n} {f : ℕ → β} (h : List.Forall₂ R x ((List.range n).map f)) {i} (hi : i < n) :
    R x[i]! (f i) := by
  have e : x.length = n := by simpa using h.length_eq
  have := List.Forall₂.get h (i := i) (by omega) (by simpa using hi)
  rw [getElem!_pos x i (by omega)]; simpa using this

variable [Arith.Laws]
theorem zero_cols : IsCols (Std.Array.repeat 31#usize zq.Zq.ZERO) 0 := by
  refine .of_get fun c => ?_
  rw [Array.repeat_val, getElem!_pos _ _ (by simp), List.getElem_replicate]; exact isZ_zero

theorem combined_spec (sc : Scales) {a M} (ha : IsCols a M) (f : Slice zq.Zq) {xi} (hf : AreZ f.val xi) (x : Slice (Std.Array zq.Zq 31#usize)) {X}
    (hx : AreCols x.val X) (hl : X.length ≤ xi.length) : check.combined a f x ⦃ r => IsCols r (M + ∑ l ∈ range X.length, xi[l]! • X[l]!) ⦄ := by
  have := hf.length
  have e0 := hx.length_eq
  unfold check.combined check.combined_loop
  refine index_loop _ (fun k r => IsCols r (M + ∑ l ∈ range k, xi[l]! • X[l]!)) _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · rintro i it it' y hi e h
    have hi' : i.val < x.val.length := by simpa using hi
    have hi2 : i.val < f.val.length := by omega
    simp only [check.combined_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at f i hi2, slice_at x i hi']
    refine spec_bind (sc (hf.get hi2) (rel_get hx hi') h) fun o ho => (spec_ok _).2 ⟨_, rfl, ho.congr ?_⟩
    rw [sum_range_succ]; abel
  · rintro it it' y e h
    simp only [check.combined_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [e0] using h⟩

/-- A loop that sets each place of a list of columns in turn. -/
theorem each_loop {body : Span × alloc.vec.Vec (Std.Array zq.Zq 31#usize) → Result (ControlFlow _ (alloc.vec.Vec (Std.Array zq.Zq 31#usize)))}
    (v : alloc.vec.Vec (Std.Array zq.Zq 31#usize)) {n} {f g : ℕ → Cols} (hv : AreCols v.val ((List.range n).map f))
    (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec (Std.Array zq.Zq 31#usize)) (h : i.val < y.val.length), i.val < n → nextOf it = ok (some i, it') → IsCols y.val[i.val] (f i.val) →
      body (it, y) ⦃ r => ∃ a, IsCols a (g i.val) ∧ r = .cont (it', y.set i a) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) = ok (.done y)) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, v) ⦃ r => AreCols r.val ((List.range n).map g) ⦄ := by
  have e0 : v.val.length = n := by simpa using hv.length_eq
  refine index_loop _ (fun k r => r.val.length = n ∧ ∀ i < n, IsCols r.val[i]! (if i < k then g i else f i)) _ _ _ _ (by simp)
    ⟨e0, fun i hi => by simpa using rel_at hv hi⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi' : i.val < n := by simpa [e0] using hi
    have t := h2 i.val hi'
    rw [if_neg (by omega), getElem!_pos y.val _ (by omega)] at t
    refine spec_mono (hs i it it' y (by omega) hi' e t) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, rfl, by simp [h1], fun j hj => ?_⟩
    have := h2 j hj
    rw [alloc.vec.Vec.set_val_eq]
    rcases Nat.lt_trichotomy j i.val with c | rfl | c
    · rw [if_pos (by omega)] at this ⊢; simpa [List.getElem?_set_ne (Nat.ne_of_gt c)] using this
    · rw [if_pos (by omega)]; simpa [h1, hi'] using ha
    · rw [if_neg (by omega)] at this ⊢; simpa [List.getElem?_set_ne (Nat.ne_of_lt c)] using this
  · rintro it it' y e ⟨h1, h2⟩
    rw [hd it it' y e]
    refine (spec_ok _).2 ⟨_, rfl, rel_of_fun h1 fun i hi => ?_⟩
    simpa [e0, hi] using h2 i hi

variable [Code.Laws]
theorem over_lasting_spec (sc : Scales) (c : check.Call) {Ws n} (hc : List.Forall₂ IsGrouped c.lasting.val Ws) (hn : Ws.length = n) (pos : 0 < n)
    (rows : ∀ W ∈ Ws, W.length = 683) {z w} (hz : IsZ z w) {t T} (ht : IsTable t T) (hT : T.length = 683) :
    check.Call.over_lasting c z t ⦃ r => AreCols r.val ((List.range n).map fun l => w • Code.dot Ws[l]! T 0) ⦄ := by
  unfold check.Call.over_lasting check.Call.over_lasting_loop
  refine spec_bind (Code.Laws.dots _ Ws t T 683 (by simpa using hc) (by rintro rfl; simp at hn; omega) rows ht (by omega) (by omega)) fun v hv => ?_
  refine each_loop v (f := fun l => Code.dot Ws[l]! T 0) ?_ ?_ ?_
  · convert hv using 1
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos Ws i (by simpa using h2)]
  · intro i it it' y h hi e t
    simp only [check.Call.over_lasting_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at y i h, vec_mut y i h]
    exact spec_bind (sc hz t zero_cols) fun a ha => (spec_ok _).2 ⟨a, ha.congr (add_zero _), rfl⟩
  · intro it it' y e
    simp only [check.Call.over_lasting_loop.body, e, bind_tc_ok, uncurry_apply_pair]

theorem with_fresh_spec (sc : Scales) (c : check.Call) {Ws n} (hc : List.Forall₂ IsTable c.fresh.val Ws) (hn : Ws.length = n) {t V} (ht : IsTable t V)
    (rows : ∀ W ∈ Ws, c.first.val + W.length ≤ V.length) (few : V.length ≤ 2 ^ 22) (v) {f : ℕ → Cols} (hv : AreCols v.val ((List.range n).map f)) :
    check.Call.with_fresh c v t ⦃ r => AreCols r.val ((List.range n).map fun l => f l + Code.dot Ws[l]! V c.first.val) ⦄ := by
  have := hc.length_eq
  unfold check.Call.with_fresh check.Call.with_fresh_loop
  refine each_loop v hv ?_ ?_
  · intro i it it' y h hi e t
    have hi' : i.val < c.fresh.val.length := by omega
    have r := rows Ws[i.val]! (by rw [getElem!_pos Ws _ (by omega)]; exact List.getElem_mem _)
    simp only [check.Call.with_fresh_loop.body, e, bind_tc_ok, uncurry_apply_pair, vec_at y i h, vec_mut y i h, vec_at c.fresh i hi']
    refine spec_bind (Code.Laws.dot _ _ _ _ _ (rel_get hc hi') ht r (by omega)) fun d hd => ?_
    exact spec_bind (sc isZ_one hd t) fun a ha => (spec_ok _).2 ⟨a, ha.congr (by rw [one_smul, add_comm]), rfl⟩
  · intro it it' y e
    simp only [check.Call.with_fresh_loop.body, e, bind_tc_ok, uncurry_apply_pair]
end Refine.GlazeLasting.Check
