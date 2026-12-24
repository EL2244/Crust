import Refine.LargeEngine.Proof.Side.Small
/-! # The place of an entry of the stars -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof

/-! ## Steps on numbers -/
section
variable [Fact Words64]
theorem mul_ok {a b : Usize} (h : a.val * b.val < 2 ^ 64) : a * b ⦃ z => z.val = a.val * b.val ⦄ := Usize.mul_spec (by rw [Calls.wide]; omega)
theorem add_ok {a b : Usize} (h : a.val + b.val < 2 ^ 64) : a + b ⦃ z => z.val = a.val + b.val ⦄ := Usize.add_spec (by rw [Calls.wide]; omega)
theorem word_lt (a : Usize) : a.val < 2 ^ 64 := by have := Calls.wide; scalar_tac
end
theorem sub_ok {a b : Usize} (h : b.val ≤ a.val) : a - b ⦃ z => z.val = a.val - b.val ⦄ := spec_mono (Usize.sub_spec h) fun _ h => h.1
theorem min_ok (a b : Usize) : core.cmp.Ord.min.trait_default core.cmp.OrdUsize a b ⦃ r => r.val = min a.val b.val ⦄ := by step*
theorem up_ok (a b : Usize) (h : 0 < b.val) : core.num.Usize.div_ceil a b ⦃ r => r.val = upTo a.val b.val ⦄ := core.num.Usize.div_ceil_spec a b h
theorem le_upTo (a : ℕ) {b : ℕ} (h : 0 < b) : a ≤ b * upTo a b := by
  have := Nat.div_add_mod (a + b - 1) b
  have := Nat.mod_lt (a + b - 1) h
  rw [upTo]; omega
theorem upTo_le (a : ℕ) {b : ℕ} (h : 0 < b) : upTo a b ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | p
  · rw [upTo, Nat.div_eq_of_lt (by omega)]
  · exact Nat.div_le_of_le_mul (by obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt p; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt h; simp; nlinarith)
theorem upTo_pos {a b : ℕ} (h : 0 < b) (p : 0 < a) : 0 < upTo a b := Nat.div_pos (by omega) h
theorem vec_at {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact e
theorem slice_at {α : Type} (v : Slice α) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i = ok v.val[i.val] := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec v i h)
  exact e

/-- The bounds on a layout. -/
structure Bounded (P : Plan) (ρ : Ring) (L : Lay) : Prop where
  blocks : ∀ l < L.blocks.length, 2 ≤ L.blocks[l]! ∧ L.blocks[l]! ≤ 8
  stay : (L.stay = 1 ∨ L.stay = 2) ∧ L.stay ≤ L.blocks.length
  width : L.width ≤ degreeOf ρ
  groups : groupsIn ρ P.steps.val < 2 ^ 35 ∧ (0 < groupsIn ρ P.steps.val → 0 < L.each)
  stars : L.stars < 2 ^ 35
  each : L.each < 2 ^ 35
theorem bounded [W : Fact Words64] {P : Plan} (h : Formed P) (ρ : Ring) : Bounded P ρ (layout P.steps.val ρ) := by
  obtain ⟨-, -, a, -, b, -, c, e, f, g, i, -⟩ := Build.layouts_holds W.out P ρ h.toShaped h.mass
  have := h.mass
  refine ⟨fun l hl => a _ (by rw [getElem!_pos _ l hl]; exact List.getElem_mem hl), ⟨?_, b⟩, c, ⟨by omega, fun p => ?_⟩, by omega, by omega⟩
  · rw [layout]; dsimp only; split <;> simp
  · exact Nat.pos_of_mul_pos_left (p.trans_le e)
theorem block_at {x : check.layout.Layout} {L : Lay} (h : IsLay x L) (l : Usize) (hl : l.val < L.blocks.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) x.blocks l ⦃ b => b.val = L.blocks[l.val]! ⦄ := by
  have e := h.2.2.2.2
  have : l.val < x.blocks.val.length := by simpa [← e, nats] using hl
  rw [vec_at _ _ this, spec_ok, ← e, getElem!_pos _ _ (by simpa [nats])]
  simp [nats]

/-! ## Sets -/
theorem getD_flatMap {α β : Type} (f : α → List β) (z : β) (l : List α) (i : ℕ) (hi : i < l.length) (a : ℕ) (ha : a < (f l[i]).length) :
    (l.flatMap f).getD (((l.map fun x => (f x).length).take i).sum + a) z = (f l[i]).getD a z := by
  induction l generalizing i with
  | nil => exact absurd hi (by simp)
  | cons y l ih =>
    cases i with
    | zero => simpa [List.getD_eq_getElem?_getD] using congrArg (·.getD z) (List.getElem?_append_left ha)
    | succ i =>
      rw [List.flatMap_cons, List.map_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc, List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left]
      exact ih i (by simpa using hi) ha
theorem take_sum_le (l : List ℕ) (i : ℕ) (hi : i < l.length) : (l.take i).sum + l[i] ≤ l.sum := by
  rw [← List.sum_take_succ l i hi]; exact List.Sublist.sum_le_sum (List.take_sublist ..) (by simp)
/-- The entries of a set. -/
abbrev span (x : Star) : ℕ := x.period.val * x.runs.val

theorem find_spec [Fact Words64] {L : Type} (s : Slice (Star × Usize × L)) (e : Usize) (h : e.val < (s.val.map fun x => span x.1).sum)
    (cap : (s.val.map fun x => span x.1).sum < 2 ^ 64) : check.side.find s e ⦃ a b => ∃ ha : a.val < s.val.length, b.val < span s.val[a.val].1 ∧
      ((s.val.map fun x => span x.1).take a.val).sum + b.val = e.val ⦄ := by
  unfold check.side.find check.side.find_loop
  refine loop.spec_decr_nat (fun y : Usize × Usize => s.val.length - y.1.val)
    (fun y => ((s.val.map fun x => span x.1).take y.1.val).sum + y.2.val = e.val) _ _ _ ?_ (by simp)
  rintro ⟨a, b⟩ p
  dsimp only at p
  have ha : a.val < s.val.length := by
    by_contra c
    rw [List.take_of_length_le (by simpa using c)] at p
    omega
  have q := take_sum_le (s.val.map fun x => span x.1) a.val (by simpa)
  have q' := List.sum_take_succ (s.val.map fun x => span x.1) a.val (by simpa)
  rw [List.getElem_map] at q q'
  have len : s.val.length < 2 ^ 64 := by have := Calls.wide; scalar_tac
  have at' := slice_at s a ha
  obtain ⟨⟨st, g, c⟩, hz⟩ : ∃ z, s.val[a.val] = z := ⟨_, rfl⟩
  rw [hz] at at' q q'
  have e : span st = st.period.val * st.runs.val := rfl
  simp only [check.side.find_loop.body, at', bind_tc_ok, Std.uncurry_apply_pair] at q q' ⊢
  refine spec_bind (mul_ok (by omega)) fun i hi => ?_
  split
  · rename_i c
    have c : i.val ≤ b.val := c
    refine spec_bind (mul_ok (by omega)) fun j hj => spec_bind (sub_ok (by omega)) fun b' hb =>
      spec_bind (add_ok (by simp; omega)) fun a' ha' => (spec_ok _).2 ?_
    have ha' : a'.val = a.val + 1 := ha'
    dsimp only
    rw [ha', q']
    omega
  · rename_i c
    have c : ¬ i.val ≤ b.val := c
    exact (spec_ok _).2 ⟨ha, by rw [hz]; dsimp only; omega, p⟩

variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring} {I : Sight ρ L T S G U R}
/-- The code holds the sets, which lie in their wires and have n entries. -/
structure HasSets (I : Sight ρ L T S G U R) (P : Plan) (v : List (Star × Usize × L)) (Z : Sided ρ) (n : ℕ) : Prop where
  sets : List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2.1.val = b.2.1 ∧ I.one a.2.2 b.2.2) v Z.rows.sets
  ok : ∀ x ∈ Z.rows.sets, SetOk P ρ x.1 x.2.1
  total : (Z.rows.sets.map fun x => span x.1).sum = n
  cap : n < 2 ^ 35
/-- Entry e lies in the set st with weight w, at place i of the run from lane a on, and its right factor in this lane. -/
structure Spot (P : Plan) (pts : List Vector) (Z : Sided ρ) (n e a i lane : ℕ) (st : Star) (w : Chk ρ) : Prop where
  ring : ρ ≠ .Q
  period : st.period.val = 128 ∨ st.period.val = 256
  wires : (st.x.val < P.nodes.val.length ∧ (nodeAt P st.x.val).ring = ρ) ∧ st.s.val < P.nodes.val.length ∧ (nodeAt P st.s.val).ring = ρ
  place : i < st.period.val
  run : a + st.period.val ≤ countAt P st.x
  right : lane + (st.period.val - i) ≤ countAt P st.s
  room : e + (st.period.val - i) ≤ n
  entry : ∀ k, i + k < st.period.val → Z.star P pts (e + k) =
    (w, (twice (gridAt pts st.x.val) a st.period.val).part (i + k) st.period.val, ((gridAt pts st.s.val).val · (lane + k)))

theorem star_spec [Fact Words64] {P : Plan} (pts : List Vector) {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ} {n : ℕ}
    (h : HasSets I P x.rows.sets.val Z n) (e : Usize) (he : e.val < n) : check.side.Side.star C x P e ⦃ set a i lane => ∃ st g c w,
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) x.rows.sets set = ok (st, g, c) ∧ I.one c w ∧
      Spot P pts Z n e.val a.val i.val lane.val st w ⦄ := by
  have len := h.sets.length_eq
  have each := (List.forall₂_iff_get.1 h.sets).2
  have same : (x.rows.sets.val.map fun x => span x.1) = Z.rows.sets.map fun x => span x.1 :=
    List.ext_getElem (by simpa) fun i h1 h2 => by
      have := (each i (by simpa using h1) (by simpa using h2)).1
      simp only [List.get_eq_getElem] at this
      simp [this]
  have cap := h.cap
  unfold check.side.Side.star
  refine spec_bind (find_spec _ e (by rw [deref_val, same, h.total]; exact he) (by rw [deref_val, same, h.total]; omega)) ?_
  rintro ⟨set, b⟩ ⟨hs, hb, sum⟩
  simp only [deref_val] at hs hb sum
  obtain ⟨e1, e2, e3⟩ := each set.val hs (len ▸ hs)
  simp only [List.get_eq_getElem] at e1 e2 e3
  have at' := vec_at x.rows.sets set hs
  obtain ⟨ne, per, runs, ⟨_, wx, rx, -⟩, ⟨_, ws, rs, -⟩, fits, right⟩ := h.ok _ (List.getElem_mem (len ▸ hs))
  have room := take_sum_le (Z.rows.sets.map fun x => span x.1) set.val (by simpa [← len])
  have entry := fun a ha => getD_flatMap (fun x : Star × ℕ × Chk ρ => (List.range (span x.1)).map fun k =>
    (x.2.2, (twice (gridAt pts x.1.x.val) (span x.1 * x.2.1 + k / x.1.period.val * x.1.period.val) x.1.period.val).part (k % x.1.period.val)
      x.1.period.val, ((gridAt pts x.1.s.val).val · (if countAt P x.1.s = span x.1 then k else span x.1 * x.2.1 + k))))
    (0, .zero 0 0, 0) Z.rows.sets set.val (len ▸ hs) a ha
  simp only [List.length_map, List.length_range] at entry
  rw [List.getElem_map, h.total] at room
  rw [same] at sum
  generalize Z.rows.sets[set.val] = y at *
  generalize x.rows.sets.val[set.val] = z at *
  obtain ⟨st, g, c⟩ := z
  obtain ⟨st', g', w⟩ := y
  dsimp only at *
  subst e1 e2
  have big : countAt P st.x < 2 ^ 64 := word_lt _
  have pos : 0 < st.period.val := by omega
  have dm := Nat.div_add_mod b.val st.period.val
  have ml := Nat.mod_lt b.val pos
  have up : st.period.val * (b.val / st.period.val) + st.period.val ≤ st.period.val * st.runs.val :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul pos).2 (Nat.mul_comm .. ▸ hb)))
  rw [Nat.mul_succ] at fits
  have node : P.nodes.val[st.s.val].count.val = countAt P st.s := by rw [countAt, nodeAt, List.getD_eq_getElem _ _ ws]
  unfold span at *
  simp only [at', bind_tc_ok, Std.uncurry_apply_pair, vec_at P.nodes st.s ws]
  refine spec_bind (mul_ok (by omega)) fun size hsize => spec_bind (mul_ok (by omega)) fun i hi =>
    spec_bind (mul_ok (by rw [hi]; omega)) fun first hfirst => spec_bind (Pₘ := fun lane : Usize => lane.val =
      if countAt P st.s = st.period.val * st.runs.val then b.val else st.period.val * st.runs.val * g.val + b.val) ?_ fun lane hlane => ?_
  · rw [hi] at hfirst
    simp only [UScalar.eq_equiv, node, hsize]
    split
    · exact (spec_ok _).2 rfl
    · exact spec_mono (add_ok (by omega)) fun _ e => by rw [e, hfirst]
  rw [hi] at hfirst
  refine spec_bind (Usize.div_spec _ pos.ne') fun i2 h2 => spec_bind (mul_ok (by rw [h2, Nat.mul_comm]; omega)) fun i3 h3 => ?_
  rw [h2, Nat.mul_comm] at h3
  refine spec_bind (add_ok (by omega)) fun i4 h4 => spec_bind (Usize.rem_spec _ pos.ne') fun i5 h5 => (spec_ok _).2
    ⟨st, g, c, w, at', e3, ne, per, ⟨⟨wx, rx⟩, ws, rs⟩, by omega, by omega, by rw [hlane]; split <;> omega, by omega, fun k hk => ?_⟩
  have lt : b.val + k < st.period.val * st.runs.val := by omega
  have d1 : (b.val + k) / st.period.val = b.val / st.period.val := by
    rw [show b.val + k = st.period.val * (b.val / st.period.val) + (i5.val + k) by omega, Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero]
  have d2 : (b.val + k) % st.period.val = i5.val + k := by
    rw [show b.val + k = st.period.val * (b.val / st.period.val) + (i5.val + k) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have := entry (b.val + k) lt
  rw [← Nat.add_assoc, sum, List.getD_eq_getElem (List.map _ _) _ (by simpa using lt), List.getElem_map, List.getElem_range, d1, d2] at this
  refine this.trans ?_
  rw [h4, hfirst, h3, hlane, Nat.mul_comm (b.val / _)]
  split <;> simp [Nat.add_assoc]

end Refine.LargeEngine.Sides.Fold
