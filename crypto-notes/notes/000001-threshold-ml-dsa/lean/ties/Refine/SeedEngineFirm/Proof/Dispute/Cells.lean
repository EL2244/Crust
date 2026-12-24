import Refine.SeedEngineFirm.Proof.Dispute.Gap
import Refine.SeedEngineFirm.Proof.Dispute.RowFactor
/-! # The blocks of a vector under the weights of a line -/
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
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- A sum in the making whose table is f. -/
def Fixed (C : Dead R T) (s : sums.Sum T) (y : Sum R) (f : List R) : Prop := Growing C s y f ∧ s.table.val.map C.el = f
/-- Blocks on the table f, among n lanes. -/
def BlocksOk (C : Dead R T) (f : List R) (n : ℕ) (l : List (sums.Block T)) : Prop := ∀ k ∈ l, C.good k.scale ∧ 0 < k.count.val ∧
  (∀ j ∈ k.one.toList ++ k.two.toList, j.val + k.count.val ≤ f.length) ∧ k.first.val + k.count.val ≤ n
/-- The weights w stand in the table f from place a on. -/
def Holds (f : List R) (a : ℕ) (w : List R) : Prop := a + w.length ≤ f.length ∧ f.length < 2 ^ 58 ∧ ∀ i, f.getD (a + i) 0 = w.getD i 0
theorem holds_drop (f w : List R) {k : ℕ} (hk : k ≤ w.length) (h : (f ++ w).length < 2 ^ 58) : Holds (f ++ w) (f.length + k) (w.drop k) :=
  ⟨by simp; omega, h, fun i => by rw [List.getD_append_right _ _ _ _ (by omega), getD_drop]; congr 1; omega⟩
variable {P : Plan} {s : sums.Sum T} {y : Sum R} {f : List R}
theorem Fixed.push (W : Words64) (L : Laws C P I) (h : Fixed C s y f) (a : sums.Block T) (g : C.good a.scale) (h0 : 0 < a.count.val)
    (ha : ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ f.length) (hl : y.terms.length + a.count.val < 2 ^ 56) :
    sums.Sum.push I s a ⦃ r => Fixed C r ⟨y.terms ++ blockTerms C f a, y.constant⟩ f ⦄ :=
  spec_mono (sum_push W L h.1 a g h0 ha hl) fun _ e => ⟨e.1, e.2 ▸ h.2⟩
theorem Fixed.lane (W : Words64) (L : Laws C P I) (h : Fixed C s y f) (w : Wire) (i : Usize) {a x} (ha : C.Is a x) (hl : y.terms.length + 1 < 2 ^ 56) :
    sums.Sum.lane I s w i a ⦃ r => Fixed C r ⟨y.terms ++ [(.lane w.val i.val, x)], y.constant⟩ f ⦄ :=
  spec_mono (sum_lane W L h.1 w i ha hl) fun _ e => ⟨e.1, e.2 ▸ h.2⟩
theorem group_spec (W : Words64) (n p g : Usize) (hn : n.val < cap) (hp : 0 < p.val) (hg : g.val < upto n.val p.val) :
    folds.group n p g ⦃ a c => a.val = p.val * g.val ∧ 0 < c.val ∧ c.val ≤ p.val ∧ a.val + c.val = min (p.val * (g.val + 1)) n.val ⦄ := by
  have := cap_eq
  have := mul_upto_lt n.val hp
  have := Nat.mul_le_mul_left p.val (Nat.succ_le_of_lt hg)
  rw [Nat.mul_succ] at this
  unfold folds.group
  refine spec_bind (mul_ok W p g (by omega)) fun a ea => spec_bind (Usize.sub_spec (by omega)) fun i ⟨ei, _⟩ => ?_
  split
  · next c =>
    have c : i.val < p.val := c
    exact spec_bind (Usize.sub_spec (by omega)) fun j ⟨ej, _⟩ => (spec_ok _).2 ⟨ea, by omega, by omega, by rw [Nat.mul_succ]; omega⟩
  · next c =>
    have c : ¬ i.val < p.val := c
    exact (spec_ok _).2 ⟨ea, hp, le_rfl, by rw [Nat.mul_succ]; omega⟩
theorem lane_of {d : Dot} {g r c o : ℕ} (hr : r < (asRead d g).rows.val) (hc : c < (asRead d g).cols.val) (ho : o < d.outer.val) :
    laneOf d g r c o < d.rows.val * d.cols.val * d.outer.val ∧ laneOf d g r c o % d.outer.val = o ∧ let e := laneOf d g r c o / d.outer.val
      (if Swaps d g then (e % d.cols.val, e / d.cols.val) else (e / d.cols.val, e % d.cols.val)) = (r, c) := by
  unfold laneOf
  simp only [(Dots.split_div ho).1, (Dots.split_div ho).2]
  unfold asRead at hr hc
  split <;> rename_i k <;> simp only [k, if_true, if_false, swapped] at hr hc
  · exact ⟨Dots.block_lt (Dots.block_lt hc hr) ho, trivial, by rw [(Dots.split_div hr).1, (Dots.split_div hr).2]⟩
  · exact ⟨Dots.block_lt (Dots.block_lt hr hc) ho, trivial, by rw [(Dots.split_div hc).1, (Dots.split_div hc).2]⟩
theorem read_sizes (L : Laws C P I) {K : Line} {d} (ok : Slots.LineOk P K) (r : C.narrow K.ring) (e : K.dot = some d) : let a := asRead d C.pack
    Size a.rows ∧ Size a.cols ∧ a.cols.val ≤ C.pack ∧ ViewOk a.left ∧ ViewOk a.right ∧ SideOk P K.ring d a.left ∧ SideOk P K.ring d a.right := by
  obtain ⟨fit, side, -⟩ := ok.2.1 d e
  have := L.dots K d r fit
  obtain ⟨-, ⟨v1, v2, ⟨-, s1, s2, -⟩, -⟩, -, -, s⟩ := fit
  unfold asRead
  split
  · next c => exact ⟨s2, s1, c.2, v2, v1, side, s⟩
  · exact ⟨s1, s2, this, v1, v2, s, side⟩
theorem cells_facts {K : Line} (ok : Slots.LineOk P K) : (cells C K).length = K.count.val ∧ ∀ i ∈ cells C K, i < K.count.val := by
  unfold cells
  cases e : K.dot with
  | none => simp
  | some d =>
    obtain ⟨-, -, c, -⟩ := ok.2.1 d e
    refine ⟨by rw [Option.elim_some]; dsimp only; rw [Check.Proof.flat_length, List.length_range, (read_facts d _).2.2.2, c, mul_comm], fun i hi => ?_⟩
    obtain ⟨n, hn, hi⟩ := List.mem_flatMap.1 hi
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hi
    have hn := List.mem_range.1 hn
    have c0 : 0 < (asRead d C.pack).cols.val := Nat.pos_of_ne_zero fun k => by rw [k] at hn; omega
    exact c ▸ (lane_of ((Nat.div_lt_iff_lt_mul c0).2 hn) (Nat.mod_lt _ c0) (List.mem_range.1 ho)).1
/-- The lanes of a vector under the weights of a line. -/
def onCells (C : Dead R T) (l : Checks R × Line × List R) (x : R) (a : Wire) : List (At × R) :=
  (cells C l.2.1).map fun i => (At.lane a.val i, x * factor C l i)
theorem blocks_spec (W : Words64) (L : Laws C P I) {l} (h : AtLine C P l) (K : Line) (e : K.ring = l.2.1.ring ∧ K.count = l.2.1.count ∧ K.dot = l.2.1.dot)
    (a : Wire) {sign x} (hx : C.Is sign x) {w : Slice T} (hw : C.Are w.val l.2.2) (at' : Usize) (hf : Holds f at'.val l.2.2)
    (hp : C.pack ≤ f.length ∧ ∀ i < C.pack, f.getD i 0 = C.basis ^ i) : folds.blocks I K a sign (w, at') ⦃ r =>
      BlocksOk C f l.2.1.count.val r.val ∧ r.val.flatMap (blockTerms C f) = onCells C l x a ⦄ := by
  obtain ⟨Q, K', y⟩ := l
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := L.pack
  have cnt := h.count
  have c0 := h.ok.1
  have lw : w.val.length = y.length := Are.length hw
  have um := umax W
  have := cap_eq
  obtain ⟨f1, f2, f3⟩ := hf
  unfold folds.blocks onCells
  simp only [uncurry_apply_pair, whole_eq, bind_tc_ok, decide_eq_true_eq, e.1, e.2.1, e.2.2]
  have kind := h.kind
  dsimp only at *
  rcases kind with ⟨r, rfl, d, -, n⟩ | ⟨r, rfl, -, -, -, n⟩
  · rw [if_pos (r ▸ L.shape.2.2.2.2.2.2.2.1)]
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨?_, ?_⟩
    · simpa [BlocksOk, alloc.slice.Slice.into_vec, Array.make] using ⟨hx.1, c0, by omega⟩
    · simp only [cells, d, Option.elim, factor_whole L r d, ← f3, ← hx.2]
      simp [alloc.slice.Slice.into_vec, Array.make, blockTerms]
  rw [if_neg (L.narrow _ r).1]
  cases d : K'.dot with
  | none =>
    rw [d, Option.elim_none] at n
    unfold folds.group_blocks folds.group_blocks_loop
    simp only [hpk, bind_tc_ok, cells, d, Option.elim_none, factor_small d]
    refine spec_bind (core.num.Usize.div_ceil_spec _ pk (by omega)) fun m em => ?_
    have em : m.val = upto K'.count.val C.pack := by rw [em, epk]; rfl
    have := upto_le K'.count.val p0
    refine index_loop _ (fun g x' => x'.val.length = g ∧ BlocksOk C f K'.count.val x'.val ∧ x'.val.flatMap (blockTerms C f) =
      (List.range (min (C.pack * g) K'.count.val)).map fun i => (At.lane a.val i, x * (y.getD (i / C.pack) 0 * C.basis ^ (i % C.pack)))) _ _ _ _
      (by simp) ⟨rfl, by simp [BlocksOk], by simp⟩ ?_ ?_
    · rintro g it it' x' hg e ⟨h1, h2, h3⟩
      simp only [folds.group_blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair, hpk]
      refine spec_bind (group_spec W _ pk g cnt (by omega) (by rw [epk]; omega)) ?_
      rintro ⟨first, c⟩ ⟨g1, g2, g3, g4⟩
      rw [epk] at g1 g3 g4
      refine spec_bind (slice_is hw g (by omega)) fun t ht => spec_bind (L.whole.times' hx ht) fun sc hs => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x1 e1 => (spec_ok _).2 ⟨_, rfl, by simp [e1, h1], ?_, ?_⟩
      · intro k hk
        rcases List.mem_append.1 (e1 ▸ hk) with hk | hk
        exacts [h2 k hk, List.mem_singleton.1 hk ▸ ⟨hs.1, g2, by simp; omega, by dsimp only; omega⟩]
      · rw [e1, List.flatMap_append, h3, ← g4, min_eq_left (by omega), g1, List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
        refine congrArg _ (List.map_congr_left fun i hi => ?_)
        have hi : i < C.pack := (List.mem_range.1 hi).trans_le g3
        simp only [Function.comp, g1, hs.2, Option.elim, show (0#usize).val = 0 from rfl, zero_add, hp.2 i hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
          Nat.mul_add_div p0, Nat.div_eq_of_lt hi, add_zero, mul_one, mul_assoc]
    · rintro it it' x' e ⟨-, h2, h3⟩
      simp only [folds.group_blocks_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h2, by rwa [em, min_eq_right (le_mul_upto _ p0)] at h3⟩
  | some d' =>
    rw [d, Option.elim_some] at n
    obtain ⟨fit, -, c, -⟩ := h.ok.2.1 d' d
    have c : K'.count.val = _ := c
    obtain ⟨⟨-, r2⟩, ⟨c1, c2⟩, c3, -⟩ := read_sizes L h.ok r d
    obtain ⟨⟨o1, o2⟩, -, ⟨-, c4⟩, -⟩ := fit.2.1.sizes
    obtain ⟨a1, -, -, a2⟩ := read_facts d' C.pack
    have big : d'.rows.val * d'.cols.val ≤ K'.count.val := c ▸ Nat.le_mul_of_pos_right _ o1
    unfold folds.dot_blocks folds.dot_blocks_loop
    simp only [hpk, bind_tc_ok, cells, d, Option.elim_some, factor, List.map_flatMap, List.map_map]
    refine spec_bind (Dots.checked_read W d' pk c4) ?_
    rintro ⟨_, own⟩ ⟨rfl, ho⟩
    rw [epk] at ho ⊢
    simp only [uncurry_apply_pair, a1]
    refine spec_bind (mul_ok W _ _ (by omega)) fun m em => ?_
    refine list_loop (List.range ((asRead d' C.pack).rows.val * (asRead d' C.pack).cols.val)) _ (fun m x' => x'.val.length = m.length ∧
      BlocksOk C f K'.count.val x'.val ∧ x'.val.flatMap (blockTerms C f) = m.flatMap _) _ _ _ (by simp [em]) ⟨rfl, by simp [BlocksOk], rfl⟩ ?_
      fun it it' x' e hx' => by simp only [folds.dot_blocks_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hx'.2⟩
    rintro k it it' x' hk e ⟨h1, h2, h3⟩ -
    have hk : k.val < (asRead d' C.pack).rows.val * (asRead d' C.pack).cols.val := by simpa using hk
    simp only [folds.dot_blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.getElem_range]
    refine spec_bind (Usize.div_spec _ (by omega)) fun i ei => spec_bind (Usize.rem_spec _ (by omega)) fun j ej => ?_
    have hi : i.val < (asRead d' C.pack).rows.val := ei ▸ (Nat.div_lt_iff_lt_mul c1).2 hk
    have hj : j.val < (asRead d' C.pack).cols.val := ej ▸ Nat.mod_lt _ c1
    obtain ⟨n', n1, n2⟩ := ho.2 _ hi _ hj
    have n3 := Dots.block_lt (entryOf_lt n1) (Nat.sub_one_lt (Nat.ne_zero_of_lt o1))
    have n4 := Dots.block_lt hi (Nat.sub_one_lt (Nat.ne_zero_of_lt o1))
    refine spec_bind (mul_ok W _ _ (by omega)) fun m' em' => spec_bind (Batch.Proof.Dots.entry_spec W own j i m' ho.1 (by omega) (by omega) (by omega)) fun o eo => ?_
    rw [em', a2, n1] at eo
    obtain ⟨o, rfl, rfl⟩ := Option.map_eq_some_iff.1 eo
    simp only [lift, bind_tc_ok, core.option.Option.unwrap_or]
    refine spec_bind (mul_ok W o _ (by omega)) fun first e1 => spec_bind (L.power j (by omega)) fun t ht => spec_bind (L.whole.times' hx ht) fun sc hs => ?_
    refine spec_bind (mul_ok W i _ (by omega)) fun i5 e5 => spec_bind (add_ok W _ _ (by omega)) fun i6 e6 => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp at h1; omega)) fun x1 e2 => (spec_ok _).2 ⟨_, rfl, by simp [e2, h1], ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 (e2 ▸ hk) with hk | hk
      exacts [h2 k hk, List.mem_singleton.1 hk ▸ ⟨hs.1, o1, by simp; omega, by dsimp only; omega⟩]
    · rw [e2, List.flatMap_append, List.flatMap_append, h3, List.flatMap_singleton, List.flatMap_singleton]
      refine congrArg _ (List.map_congr_left fun z hz => ?_)
      obtain ⟨-, q1, q2⟩ := lane_of hi hj (List.mem_range.1 hz)
      simp only [Function.comp, ← ei, ← ej, q1, q2, hs.2, Option.elim, e6, e5, add_assoc, f3, e1, ← n2, mul_one]
      congr 1; ring
theorem add_blocks_spec (W : Words64) (L : Laws C P I) (h : Fixed C s y f) {n} (l : Slice (sums.Block T)) (ok : BlocksOk C f n l.val)
    (hl : y.terms.length + (l.val.flatMap (blockTerms C f)).length < 2 ^ 56) :
    folds.add_blocks I s l ⦃ r => Fixed C r ⟨y.terms ++ l.val.flatMap (blockTerms C f), y.constant⟩ f ⦄ := by
  unfold folds.add_blocks folds.add_blocks_loop
  refine sum_loop l.val _ (fun c _ => c) (fun _ x y => Fixed C x y f) _ _ _ _ y (by simp) h hl ?_ ?_
  · intro k it it' x y hk e h1 hb
    obtain ⟨k1, k2, k3, -⟩ := ok _ (List.getElem_mem hk)
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    simp only [folds.add_blocks_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek]
    exact spec_bind (h1.push W L _ k1 k2 k3 (by rwa [blockTerms_length] at hb)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x e h1
    simp only [folds.add_blocks_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [foldl_same] at h1⟩
def laneNo : At → ℕ
  | .lane _ i => i
  | .carried _ => 0
theorem foldl_sum {α : Type} (l : List α) (g : α → R) (x : R) : l.foldl (fun c a => c + g a) x = x + (l.map g).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [ih, add_assoc]
theorem add_reply_spec (h : On C I u b) (hs : Fixed C s y f) (hy : y.terms.length < 2 ^ 56) (K : Line) (p : Public) (hr : K.ring = C.whole ∨ C.narrow K.ring)
    (hc : K.count.val < cap) (hp : Slots.Replied b.P p.val K.ring K.count.val) (hv : ∀ l, b.x.publics p.val ≠ .lanes l) (l : Slice (sums.Block T))
    (ok : BlocksOk C f K.count.val l.val) : folds.add_reply I s u K p l ⦃ r => Fixed C r ⟨y.terms, y.constant +
      ((l.val.flatMap (blockTerms C f)).map fun t => t.2 * C.lane K.ring (b.x.publics p.val) (laneNo t.1)).sum⟩ f ⦄ := by
  have lp : p.val < u.store.publics.val.length := h.sees.2.2.2.1 ▸ hp.1
  have vec := hp.vec h.sees.2.2.2 hv
  rw [getElem!_pos u.store.publics.val p.val lp] at vec
  unfold folds.add_reply folds.add_reply_loop
  refine sum_loop l.val (fun _ => []) (fun c k => c + ((blockTerms C f k).map fun t => t.2 * C.lane K.ring (b.x.publics p.val) (laneNo t.1)).sum)
    (fun _ x y => Fixed C x y f) _ _ _ _ y (by simp) hs (by simpa using hy) ?_ ?_
  · intro k it it' x y hk e h1 _
    obtain ⟨k1, k2, k3, k4⟩ := ok _ (List.getElem_mem hk)
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    simp only [folds.add_reply_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek]
    refine spec_bind (Batch.Proof.public_spec _ p lp) fun d ed => ?_
    refine spec_bind (sum_weigh (u := u) h hr (.inl rfl) (ed ▸ vec) (h.facts.shown _ hp.1) hc h1.1.1.table.1 _ k1 (by simpa [← h1.2] using k3) 0#usize _
      (by simp) le_rfl k4 (by omega)) fun t ht => spec_bind (h.laws.whole.plus' h1.1.1.2.2.2.1 ht) fun t1 e1 => (spec_ok _).2 ⟨_, rfl, ?_, h1.2⟩
    rw [List.append_nil]
    refine h1.1.constant ⟨e1.1, e1.2.trans ?_⟩
    rw [blockTerms_eq, List.map_map, h1.2]
    simp only [show (0#usize).val = 0 from rfl, zero_add, tsub_zero]; rfl
  · intro it it' x e h1
    simp only [folds.add_reply_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [foldl_sum] at h1
    simpa [List.map_flatMap, List.flatMap_def, List.sum_flatten, Function.comp_def] using h1

end Refine.SeedEngineFirm.Dispute
