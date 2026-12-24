import Refine.MoulinUnaided.Proof.Engine.OpenOf
/-! # src/engine/openings.rs: the claims of toss 2 -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G} {ph : Fin 176 → O}

theorem flat_at {α : Type} [Inhabited α] (N : ℕ) (f : ℕ → Fin N → α) (n : ℕ) :
    ((List.range n).flatMap fun k => List.ofFn (f k)).length = N * n ∧
      ∀ k < n, ∀ i : Fin N, ((List.range n).flatMap fun k => List.ofFn (f k))[N * k + i.val]? = some (f k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, List.length_ofFn, Nat.mul_succ], fun k hk i => ?_⟩
    by_cases c : k = n
    · rw [List.getElem?_append_right (by rw [ih.1, c]; omega), ih.1, c, Nat.add_sub_cancel_left, List.getElem?_ofFn]; simp
    · have : N * k + N ≤ N * n := Nat.mul_succ N k ▸ Nat.mul_le_mul_left N (by omega)
      rw [List.getElem?_append_left (by rw [ih.1]; omega)]; exact ih.2 k (by omega) i
theorem holding_at {l : List U64} {a b : ℕ} {f : Fin 176 → Cell → Fp} {g : Fin 192 → Cell → Fp} (h : Holding l (slotted a f ++ slotted b g)) :
    l.length = 16384 * (a + b) ∧ ∀ v < a + b, ∀ i : Cell, Word l[16384 * v + i.val]! ((if v < a then nth f v else nth g (v - a)) i) := by
  have A := flat_at 16384 (nth f) a; have B := flat_at 16384 (nth g) b
  have len : l.length = 16384 * (a + b) := by
    have := congrArg List.length h
    rw [nats, List.length_map, List.length_map, List.length_append] at this
    rw [this, Nat.mul_add]; exact congrArg₂ _ A.1 B.1
  refine ⟨len, fun v hv i => ?_⟩
  have lt : 16384 * v + i.val < l.length := by have := i.isLt; omega
  have e := congrArg (·[16384 * v + i.val]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some] at e
  rw [getElem!_pos l _ lt]
  split_ifs with c
  · rw [List.getElem?_append_left (by rw [show (slotted a f).length = _ from A.1]; have := i.isLt; omega),
      show (slotted a f)[16384 * v + i.val]? = _ from A.2 v c i] at e
    exact Option.some.inj e
  · rw [List.getElem?_append_right (by rw [show (slotted a f).length = _ from A.1]; omega), show (slotted a f).length = _ from A.1,
      show 16384 * v + i.val - 16384 * a = 16384 * (v - a) + i.val by omega,
      show (slotted b g)[16384 * (v - a) + i.val]? = _ from B.2 _ (by omega) i] at e
    exact Option.some.inj e
theorem SumsPart.grow {T} {A B : Finset (Fin 176)} (h : SumsPart D T fun _ => A) (sub : A ⊆ B) (z : ∀ k ∈ B, k ∉ A → ∀ l < 3, single D l k = 0) :
    SumsPart D T fun _ => B := by
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  obtain ⟨⟨x, h1, h2⟩, h3⟩ := h.2.2 j hj
  refine ⟨⟨x, h1, fun i hi => (h2 i hi).trans (sum_subset sub fun k a b => ?_)⟩, h3.trans (sum_subset sub fun k a b => ?_)⟩
  · rw [z k a b _ (by omega), nega]; simp [co_zero]
  · rw [one, z k a b _ (by omega), nega_zero_left _ fun i _ => co_zero i]
theorem own_le (hp : ∀ p ∈ D.pairs, size (ph (D.pair p).1) ≤ 2 ^ 52 ∧ size (ph (D.pair p).2) ≤ 2 ^ 52) (c : ℕ) :
    |∑ p ∈ D.pairs, own D ph p c| < 2 ^ 150 := by
  refine (abs_sum_le _ _ card_pairs (b := 16384 * (22 * (16384 * (2 ^ 52 * 2 ^ 52)))) (by positivity) fun p h => ?_).trans_lt (by norm_num)
  rw [own, co_mul_one _ _ (by decide)]
  refine nega_abs_le (x := co _) (fun _ hi => co_digit_le _ _ _ hi) (fun i hi => ?_) (by decide)
  rw [Scene.dot, co_mul_one _ _ hi]
  exact nega_abs_le (fun _ _ => by exact_mod_cast abs_co_le (hp p h).1 _) (fun _ _ => by exact_mod_cast abs_co_le (hp p h).2 _) hi
theorem own_eq (c : ℕ) : ∑ p ∈ D.pairs, own D ph p c = co (D.weigh (c / 8) (c % 8) (fun p => D.dot p ph ph) 0) 0 := by
  rw [weigh_eq, co_fold_zero]
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, ite_self, add_zero, co_sum, own]
/-- The 24 maps, the public sides and the lanes' totals of the scene. -/
def Are (o : Openings) (D : Scene G) : Prop := MapsAre D o.maps ∧
  Residues o.public .Q1 24 (fun c => co (D.weigh (c / 8) (c % 8) D.J0 D.ct) 0) ∧
  o.totals.val.length = 3 ∧ ∀ l < 3, Word o.totals.val[l]! ((nth D.lane l).2 - (nth D.lane l).1.2)

variable [X : Ext] {H : Calls} {P : Signer G} {c : crs.Crs}
theorem three_lens {α β : Type} [Inhabited α] {L : alloc.vec.Vec Lane} (hl : L.val.length = 3) (f : Lane → alloc.vec.Vec (alloc.vec.Vec α))
    {i : Usize} (hi : ∀ l < 3, i.val < (f L.val[l]!).val.length ∧ (f L.val[l]!).val[i.val]!.val.length ≤ 16384) {k : Usize → Result β} {Q : β → Prop}
    (next : ∀ s : Usize, (¬ s > 0#usize → ∀ l < 3, (f L.val[l]!).val[i.val]!.val = []) → k s ⦃ z => Q z ⦄) : (do
      let l ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Lane) L 0#usize
      let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (f l) i
      let l1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Lane) L 1#usize
      let v1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (f l1) i
      let a ← v.len + v1.len
      let l2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Lane) L 2#usize
      let v2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) (f l2) i
      let s ← a + v2.len
      k s) ⦃ z => Q z ⦄ := by
  have h0 := hi 0 (by decide); have h1 := hi 1 (by decide); have h2 := hi 2 (by decide)
  refine spec_bind (At.vec L (by simp [hl])) fun l e => spec_bind (At.vec _ (e ▸ h0.1)) fun v ev => ?_
  refine spec_bind (At.vec L (by simp [hl])) fun l1 e1 => spec_bind (At.vec _ (e1 ▸ h1.1)) fun v1 ev1 => ?_
  have a0 : v = (f L.val[0]!).val[i.val]! := e ▸ ev
  have a1 : v1 = (f L.val[1]!).val[i.val]! := e1 ▸ ev1
  rw [← a0] at h0; rw [← a1] at h1
  refine spec_bind (add_is (n := v.val.length + v1.val.length) (by simp) (by omega)) fun a ha => spec_bind (At.vec L (by simp [hl])) fun l2 e2 => ?_
  refine spec_bind (At.vec _ (e2 ▸ h2.1)) fun v2 ev2 => ?_
  have a2 : v2 = (f L.val[2]!).val[i.val]! := e2 ▸ ev2
  rw [← a2] at h2
  refine spec_bind (add_is (n := v.val.length + v1.val.length + v2.val.length) (by simp [ha]) (by omega)) fun s hs => next s fun q l hl => ?_
  have : s.val = 0 := by scalar_tac
  interval_cases l <;> [rw [← a0]; rw [← a1]; rw [← a2]] <;> exact List.length_eq_zero_iff.1 (by omega)
theorem lanes_spec (hH : Serves H) (caps : D.L.cts ≤ 176 ∧ D.L.pairs.length ≤ 192) (t) {p weigh} (hw : Weighed H D p (coinOf t) weigh)
    (lanes : D.lane = fun i : Fin 3 => weigh ((coinOf t).stream H (12 + i) 0)) {ct : Slice ring.residues.Residues} (hct : ct.val.length = D.L.cts) :
    Openings.new_loop0 ⟨0#usize, engine.params.LANES⟩ t p ct (alloc.vec.Vec.new _) ⦃ L => LanesAre D L.val ⦄ := by
  unfold Openings.new_loop0
  refine index_loop _ (fun l (L : alloc.vec.Vec Lane) => L.val.length = l ∧ ∀ l' < l, LaneIs D l' L.val[l']!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro l it it' L hl e ⟨h1, h2⟩
    rw [lanes_val] at hl
    have y : nth D.lane l = weigh ((coinOf t).stream H (12 + l) 0) := by rw [nth, dif_pos hl, lanes]
    simp only [Openings.new_loop0.body, e, bind_tc_ok, engine.openings.weigh, counts.2.1, LawfulMonad.bind_assoc]
    refine spec_bind (add_is (n := 12 + l) rfl (by omega)) fun a ha => spec_bind (coin_stream hH t (by omega) (by simp)) fun s hs => ?_
    rw [hs, ha]
    refine spec_bind (hw ⟨l, hl⟩) fun ⟨w, tot⟩ ⟨w1, w2⟩ => ?_
    rw [show weigh _ = nth D.lane l from y.symm] at w1 w2
    obtain ⟨len, at'⟩ := holding_at w1
    refine spec_bind (lane_new (w := w.deref) (cts := D.L.cts) (m := D.L.pairs.length) (by simpa using hct) (by omega) (by rw [deref_val]; exact len)
      (deref_val w ▸ at') tot) fun n ⟨n1, n2, n3, n4, n5⟩ => ?_
    refine spec_bind (push_is L n (by omega)) fun L' hL => (spec_ok _).2 ⟨_, rfl, by simp [hL, h1], fun l' h => ?_⟩
    rw [hL, bang_push, h1]
    split_ifs with q
    · subst q
      refine ⟨n2, n3, fun k hk => ?_, fun p hp => ?_, n1 ▸ w2⟩
      · simpa [mem_cts.1 hk, nth, single] using n4 k (mem_cts.1 hk)
      · simpa [nth, weight] using n5 p (by simpa [Scene.pairs] using hp)
    · exact h2 l' (by omega)
  · rintro it it' L e h
    simp only [Openings.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [lanes_val] at h⟩
variable (hP : InPlace P D) (hc : CrsIs P D c) {ct : Slice ring.residues.Residues} (hct : CtsAre ct.val D) {l : Slice I64}
  (hp : PhasesAre l.val D ph) {L : alloc.vec.Vec Lane} (hL : LanesAre D L.val)
include hP in
theorem pair_cts {p} (h : p ∈ D.pairs) : (D.pair p).1 ∈ D.cts ∧ (D.pair p).2 ∈ D.cts := by
  have lt : p.val < D.L.pairs.length := by simpa [Scene.pairs] using h
  rw [Scene.pair, List.getD_eq_getElem _ _ lt]
  exact hP.laid.caps.2.2 _ (List.getElem_mem lt)
include hP hc hct hp hL
theorem pairs_loop {T : Totals} (h : SidePart D ph T [] 0 ∧ SinglePart D T ∅ ∧ PairPart D ph T ∅) {n : Usize} (hn : n.val = D.L.pairs.length) :
    Openings.new_loop1 ⟨0#usize, n⟩ c ct l P.s.layout L T ⦃ S => (∃ held time A, time ≤ 384 ∧ SidePart D ph S held time ∧ SinglePart D S A) ∧
      PairPart D ph S D.pairs ⦄ := by
  have cap := hP.laid.caps.2.1
  unfold Openings.new_loop1
  refine index_loop _ (fun i (S : Totals) => (∃ held time A, time ≤ 2 * i ∧ SidePart D ph S held time ∧ SinglePart D S A) ∧
    PairPart D ph S (D.pairs.filter (·.val < i))) _ _ _ _ (by simp) ⟨⟨_, _, _, le_rfl, h.1, h.2.1⟩, by simpa using h.2.2⟩ ?_ ?_
  · rintro i it it' S hi e ⟨⟨held, time, A, ht, h1, h2⟩, h3⟩
    let p : Fin 192 := ⟨i, by omega⟩
    have mp : p ∈ D.pairs := by simpa [Scene.pairs, p, hn] using hi
    have next : D.pairs.filter (·.val < i.val + 1) = insert p (D.pairs.filter (·.val < i.val)) := by
      ext q; simp only [mem_filter, mem_insert, Fin.ext_iff, p]
      exact ⟨fun h => (eq_or_ne q.val i.val).imp id fun c => ⟨h.1, by omega⟩, fun h => h.elim
        (fun e => ⟨(Fin.ext e : q = p) ▸ mp, by omega⟩) fun h => ⟨h.1, by omega⟩⟩
    have new : p ∉ D.pairs.filter (·.val < i.val) := by simp [p]
    obtain ⟨k1, k2⟩ := pair_cts hP mp
    have hL' : LanesAre D L.deref.val := by simpa using hL
    simp only [Openings.new_loop1.body, e, bind_tc_ok]
    refine three_lens hL.1 (·.digits) (fun j hj => ⟨by rw [(hL.2 j hj).ld]; omega, ((hL.2 j hj).digits p mp).elim (fun h => by
      rw [show _ = [] from h.1]; simp) fun h => h.1.le⟩) fun s hs => ite_spec (fun _ => ?_) fun q => (spec_ok _).2
        ⟨_, rfl, ⟨held, time, A, by omega, h1, h2⟩, next ▸ h3.skip new fun j hj => ?_⟩
    swap
    · refine (((hL.2 j hj).digits p mp).resolve_right fun h => ?_).2
      have := h.1; rw [show _ = [] from hs q j hj] at this; simp at this
    have word {a : Array Usize 2#usize} (ha : nats a.val = [(D.pair p).1.val, (D.pair p).2.val]) :
        a.val[0]!.val = (D.pair p).1.val ∧ a.val[1]!.val = (D.pair p).2.val := by
      have l2 : a.val.length = 2 := by simp
      obtain ⟨x, y, e⟩ := List.length_eq_two.1 l2
      simpa [nats, e] using ha
    refine spec_bind (hP.laid.pair p mp i rfl) fun a ha => spec_bind (At.arr a (by decide)) fun u hu => ?_
    refine spec_bind (side_spec hc hct hL' k1 (hu ▸ (word ha).1) hp h1 (by omega) h2) fun ⟨x, S1⟩ ⟨a1, a2, held1, a3, a4, a5, a6, _⟩ => ?_
    refine spec_bind (hP.laid.pair p mp i rfl) fun a' ha' => spec_bind (At.arr a' (by decide)) fun v hv => ?_
    refine spec_bind (side_spec hc hct hL' k2 (hv ▸ (word ha').2) hp a3 (by omega) a2) fun ⟨y, S2⟩ ⟨b1, b2, held2, b3, b4, _, _, b7⟩ => ?_
    have lx := (List.getElem?_eq_some_iff.1 a4).1
    have keep := (b7 x lx a5 fun s' h c => Nat.lt_succ_of_le (a6 s' h c)).trans a4
    have lx' := (List.getElem?_eq_some_iff.1 keep).1
    have ly := (List.getElem?_eq_some_iff.1 b4).1
    refine spec_bind (add_pair_spec (b1.pairs (a1.pairs h3)) hL' mp new rfl (b3.2.1 ▸ lx') (b3.2.1 ▸ ly) (b3.2.2 x lx' _ k1 keep)
      (b3.2.2 y ly _ k2 b4)) fun S3 ⟨c1, c2⟩ => (spec_ok _).2 ⟨_, rfl, ⟨held2, time + 1 + 1, insert (D.pair p).2 (insert (D.pair p).1 A), by omega, by rw [c1]; exact b3,
        by rw [c1]; exact b2⟩, next ▸ c2⟩
  · rintro it it' S e ⟨⟨held, time, A, ht, h1⟩, h3⟩
    simp only [Openings.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨held, time, A, by omega, h1⟩, by
      rwa [filter_true_of_mem fun p hp => by simpa [Scene.pairs, hn] using hp] at h3⟩
theorem singles_loop {T : Totals} {held time A} (ht : time ≤ 384) (h1 : SidePart D ph T held time) (h2 : SinglePart D T A) :
    Openings.new_loop2 ⟨0#usize, ct.len⟩ c ct l L T ⦃ S => Kept T S ∧ SumsPart D S fun _ => D.cts ⦄ := by
  have cap := hP.laid.caps.1
  have len : ct.len.val = D.L.cts := by simpa using hct.1
  unfold Openings.new_loop2
  refine index_loop _ (fun i (S : Totals) => Kept T S ∧ ∃ held time A, time ≤ 384 + i ∧ SidePart D ph S held time ∧ SinglePart D S A ∧
    ∀ k ∈ D.cts, k.val < i → k ∉ A → ∀ j < 3, single D j k = 0) _ _ _ _ (by simp)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, held, time, A, ht, h1, h2, by simp⟩ ?_ ?_
  · rintro i it it' S hi e ⟨h0, held, time, A, ht, h1, h2, h3⟩
    let k : Fin 176 := ⟨i, by omega⟩
    have mk : k ∈ D.cts := mem_cts.2 (len ▸ hi)
    simp only [Openings.new_loop2.body, e, bind_tc_ok]
    refine spec_bind (At.vec _ (by rw [h2.1]; omega)) fun b hb => ite_spec (fun q => (spec_ok _).2
      ⟨_, rfl, h0, held, time, A, by omega, h1, h2, fun k' a1 a2 a3 => h3 k' a1 ?_ a3⟩) fun _ => ?_
    · have : k ∈ A := (h2.2.1 k mk).1 (hb ▸ q)
      exact lt_of_le_of_ne (by omega) fun e => a3 ((Fin.ext e : k' = k) ▸ this)
    refine three_lens hL.1 (·.singles) (fun j hj => ⟨by rw [(hL.2 j hj).ls]; omega, ((hL.2 j hj).singles k mk).elim (fun h => by
      rw [show _ = [] from h.1]; simp) fun h => h.1.le⟩) fun s hs => ite_spec (fun _ => ?_) fun q => (spec_ok _).2
        ⟨_, rfl, h0, held, time, A, by omega, h1, h2, fun k' a1 a2 a3 j hj => ?_⟩
    · refine spec_bind (side_spec hc hct (L := L.deref) (by simpa using hL) mk rfl hp h1 (by omega) h2) fun ⟨x, S1⟩ ⟨a1, a2, held1, a3, _⟩ =>
        (spec_ok _).2 ⟨_, rfl, ⟨a1.1.trans h0.1, a1.2.1.trans h0.2.1, a1.2.2.1.trans h0.2.2.1, a1.2.2.2.1.trans h0.2.2.2.1,
          a1.2.2.2.2.trans h0.2.2.2.2⟩, held1, _, _, by omega, a3, a2, fun k' b1 b2 b3 => h3 k' b1 ?_ fun m => b3 (mem_insert_of_mem m)⟩
      exact lt_of_le_of_ne (by omega) fun e => b3 ((Fin.ext e : k' = k) ▸ mem_insert_self _ _)
    · by_cases e : k'.val = i.val
      · obtain rfl : k' = k := Fin.ext e
        refine (((hL.2 j hj).singles k mk).resolve_right fun h => ?_).2
        have := h.1; rw [show _ = [] from hs q j hj] at this; simp at this
      · exact h3 k' a1 (by omega) a3 j hj
  · rintro it it' S e ⟨h0, held, time, A, -, -, h2, h3⟩
    simp only [Openings.new_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, h2.2.2.2.grow h2.2.2.1 fun k hk => h3 k hk (len ▸ mem_cts.1 hk)⟩
omit hP hc hct hp hL
theorem less_ms {o : Openings} {x y : ℕ → ℤ} (h : Residues o.public .Q1 24 x) {r} (hr : Residues r .Q1 (128 * 24) y) :
    Openings.new_loop3 ⟨0#usize, 4#usize⟩ o r ⦃ o' => o'.maps = o.maps ∧ o'.totals = o.totals ∧
      Residues o'.public .Q1 24 fun c => x c - y (128 * c) ⦄ := by
  unfold Openings.new_loop3
  refine index_loop _ (fun g (o' : Openings) => (o'.maps = o.maps ∧ o'.totals = o.totals) ∧
    RowsAre o'.public .Q1 24 fun g' c => (if g' < g then x c - y (128 * c) else x c) % prime g') _ _ _ _ (by simp)
    ⟨⟨rfl, rfl⟩, rows_congr (residues_iff.1 h) fun g _ c _ => by simp [first]⟩ ?_ ?_
  · rintro g it it' s hg e ⟨h1, h2⟩
    have hg : g.val < 4 := hg
    simp only [Openings.new_loop3.body, e, bind_tc_ok]
    refine spec_bind openings_val fun m hm => ?_
    unfold Openings.new_loop3_loop0
    refine spec_bind (cells_loop (fun o : Openings => o.public) (fun o' => o'.maps = o.maps ∧ o'.totals = o.totals) _ (g := g)
      (fun c => (x c - y (128 * c)) % prime g) h2 h1 hm (fun c it it' s F hc e j hF e1 => ?_) fun it it' s e => ?_) fun s' h' =>
        (spec_ok _).2 ⟨_, rfl, h'.1, rows_congr h'.2 fun g' _ c _ => ?_⟩
    · simp only [Openings.new_loop3_loop0.body, e, bind_tc_ok]
      refine spec_bind (row_spec hF g (q1 hg)) fun row hrow => spec_bind (At.slice row (hrow.1 ▸ hc)) fun u hu => prime_at hg fun p hp => ?_
      refine spec_bind (row_spec (residues_iff.1 hr) g (q1 hg)) fun w hw => spec_bind (mul_is (n := 128 * c) (by rw [base_val]) (by omega)) fun a ha => ?_
      refine spec_bind (At.slice w (by rw [hw.1]; omega)) fun v hv => ?_
      have eu : (u.val : ℤ) = x c % prime g := by rw [hu, hrow.2 c hc]; exact e1.trans (by rw [if_neg (lt_irrefl _)])
      have ev : (v.val : ℤ) = y (128 * c) % prime g := by
        rw [hv, hw.2 a (by omega), ha, show first .Q1 + (g - first .Q1) = g from zero_add _]
      refine spec_bind (prime_sub hp u v (word_lt eu) (word_lt ev)) fun z hz => spec_bind (row_mut_spec hF g (q1 hg)) fun ⟨s2, back⟩ ⟨r1, r2⟩ => ?_
      refine spec_bind (At.slice_set s2 (r1.1 ▸ hc) z) fun s3 h3 => (spec_ok _).2 ⟨_, rfl, j, r2 s3 _ (h3 ▸ Words.set r1 hc ?_)⟩
      rw [hz, eu, ev, ← Int.sub_emod]
    · simp only [Openings.new_loop3_loop0.body, e, bind_tc_ok]; rfl
    · rw [Function.update_apply]
      by_cases q : g' = g.val
      · rw [if_pos q, q, if_pos (Nat.lt_succ_self _)]
      · rw [if_neg q, if_congr (show g' < g + 1 ↔ g' < g by omega) rfl rfl]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [Openings.new_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.1, h1.2, h2.residues fun g hg c _ => by rw [if_pos (show g < (4#usize).val from hg), show first .Q1 + g = g from zero_add g]⟩
include hP hc hct hp
theorem new_spec (hH : Serves H) (t) {p weigh} (hw : Weighed H D p (coinOf t) weigh)
    (lanes : D.lane = fun i : Fin 3 => weigh ((coinOf t).stream H (12 + i) 0)) {ms : Slice I64} (hm : Short ms.val 1 1 (fun _ => D.Ω 0) (2 ^ 50)) :
    Openings.new P.s c t p ct ms l ⦃ r => Are r.1 D ∧ Bigs r.2.val 24 (fun c => co (D.weigh (c / 8) (c % 8) (fun p => D.dot p ph ph) 0) 0) ∧
      ∀ c < 24, |co (D.weigh (c / 8) (c % 8) (fun p => D.dot p ph ph) 0) 0| < 2 ^ 150 ⦄ := by
  have caps := hP.laid.caps
  have len : ct.len.val = D.L.cts := by simpa using hct.1
  have small (k : Fin 176) (hk : k ∈ D.cts) : size (ph k) ≤ 2 ^ 52 := by simpa [nth] using hp.small k (mem_cts.1 hk)
  have bound := own_le (ph := ph) fun p h => ⟨small _ (pair_cts hP h).1, small _ (pair_cts hP h).2⟩
  unfold Openings.new
  refine spec_bind hP.laid.sizes.2 fun a ha => ?_
  rw [show massert (a ≤ MOST_PAIRS) = ok () by unfold MOST_PAIRS; simp [massert]; scalar_tac, bind_tc_ok]
  dsimp only
  rw [show massert (ct.len ≤ MOST_CIPHERTEXTS) = ok () by unfold MOST_CIPHERTEXTS; simp [massert]; scalar_tac, bind_tc_ok]
  refine spec_bind (lanes_spec hH ⟨caps.1, caps.2.1⟩ t hw lanes hct.1) fun L hL => spec_bind (totals_new (ph := ph) len) fun T hT => ?_
  refine spec_bind hP.laid.sizes.2 fun n hn => spec_bind (pairs_loop hP hc hct hp hL hT hn) fun T1 ⟨⟨held, time, A, a1, a2, a3⟩, a4⟩ => ?_
  refine spec_bind (singles_loop hP hc hct hp hL a1 a2 a3) fun T2 ⟨b1, b2⟩ => ?_
  obtain ⟨⟨w, d, m, acc, c1, c2, c3, c4, c5⟩, c6, c7⟩ := b1.pairs a4
  refine spec_bind (gather_spec c1.le c2 c3 c4) fun T3 ⟨d1, d2⟩ => ?_
  refine spec_bind (Pₘ := fun o => o = T3.own) (of_eq ?_) fun ow eo => ?_
  · obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := ring.int192.I192.Insts.CoreCloneClone.clone) (s := T3.own.slice)
      fun _ _ => rfl)
    show (do let v ← alloc.vec.CloneVec.clone _ T3.own; ok v) = _
    simp [alloc.vec.CloneVec.clone, e, ← h]
  refine spec_bind (At.vec L (by simp [hL.1])) fun l0 e0 => spec_bind (At.vec L (by simp [hL.1])) fun l1 e1 => ?_
  refine spec_bind (At.vec L (by simp [hL.1])) fun l2 e2 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (of_spec d2 c5 (by rw [d1]; exact c6) (by rw [d1]; exact b2) _) fun o ⟨o1, o2, o3⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z hz => ?_
  refine spec_bind (on_maps o1 (sk := 0) ⟨hm.ints, hm.inside, fun k h => (hm.small k h).trans (by norm_num)⟩
    ⟨⟨by rw [deref_val, hz.1, List.length_replicate, n_val], fun i hi => ?_⟩, fun _ _ => In_all _, fun _ _ => by rw [Moulin.Engine.size_eq_zero.2 rfl]; simp⟩)
    fun r hr => spec_bind (less_ms o2 hr.res) fun o' ⟨f1, f2, f3⟩ => (spec_ok _).2 ⟨⟨f1 ▸ o1, f3.congr fun c hc => ?_, ?_⟩,
      ⟨by rw [eo, d1]; exact c7.1, fun c hc => ?_⟩, fun c _ => own_eq (D := D) c ▸ bound c⟩
  · rw [deref_val, hz.1, getElem!_pos _ i (by rw [List.length_replicate, n_val]; exact hi), List.getElem_replicate, coefs, co_zero]; rfl
  · rw [side_eq, coefs, show 16384 / 128 = 128 from rfl, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  · rw [f2, o3]
    refine ⟨rfl, fun j hj => ?_⟩
    have := (hL.2 j hj).total
    interval_cases j
    exacts [e0 ▸ this, e1 ▸ this, e2 ▸ this]
  · rw [eo, d1]; exact (big_eq (c7.2 c hc) (bound c)).trans (own_eq c)
end Refine.MoulinUnaided.Engine.Op
