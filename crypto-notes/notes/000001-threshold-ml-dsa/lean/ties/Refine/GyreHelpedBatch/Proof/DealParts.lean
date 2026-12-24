import Refine.GyreHelpedBatch.Statement.Deal
import Refine.GyreHelpedBatch.Proof.Stream
import Refine.GyreHelpedBatch.Proof.Shows
import Refine.GyreHelped.Proof.HandSend
import GyreHelped.Engine.Proof.Deal.Batch
import GyreHelped.Engine.Proof.Deal.Maps
/-! # The tables and streams of a dealing -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)
open Refine.GyreHelped.Hand (forall₂_at forall₂_fin nats_at nats_len)

/-! ## Cycles -/
section
variable {M s n : ℕ}
theorem deal_cycle_eq (hM : 0 < M) : cycle M s n = (List.range n).map fun t => ⟨(s + t) % M, Nat.mod_lt _ hM⟩ := by
  rw [cycle, ← List.filterMap_eq_map]
  exact List.filterMap_congr fun t _ => dif_pos _
theorem cycle_length (hM : 0 < M) : (cycle M s n).length = n := by simp [deal_cycle_eq hM]
theorem deal_mem_cycle (hn : n ≤ M) (b : Fin M) : b ∈ cycle M s n ↔ b ∈ Deal.within M s n := by
  have hM : 0 < M := b.pos
  have hs : s % M < M := Nat.mod_lt _ hM
  rw [deal_cycle_eq hM, Deal.mem_within, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht : t < n := List.mem_range.1 ht
    dsimp only
    rwa [← Nat.mod_add_mod, Deal.offset_of_add hs (by omega)]
  · intro h
    exact ⟨_, List.mem_range.2 h, Fin.ext (by dsimp only; rw [← Nat.mod_add_mod, Deal.add_of_offset hs b.2])⟩
theorem deal_cycle_nodup (hM : 0 < M) (hn : n ≤ M) : (cycle M s n).Nodup := by
  have hs : s % M < M := Nat.mod_lt _ hM
  rw [deal_cycle_eq hM]
  refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
  have ha : a < n := List.mem_range.1 ha
  have hb : b < n := List.mem_range.1 hb
  have e : (s + a) % M = (s + b) % M := congrArg Fin.val e
  rw [← Deal.offset_of_add hs (show a < M by omega), ← Deal.offset_of_add hs (show b < M by omega), Nat.mod_add_mod,
    Nat.mod_add_mod, e]
end

theorem map_at {α β : Type} [Inhabited α] {n : ℕ} {l : List α} {f : α → β} {g : Fin n → β} (h : l.map f = ofFn g) :
    l.length = n ∧ ∀ i : Fin n, f l[i.val]! = g i := by
  have lv : l.length = n := by simpa using congrArg List.length h
  refine ⟨lv, fun i => ?_⟩
  have := congrArg (·[i.val]?) h
  simp only [List.getElem?_map, List.getElem?_ofFn, dif_pos i.2, List.getElem?_eq_getElem (lv ▸ i.2 : i.val < l.length),
    Option.map_some, Option.some.injEq] at this
  rwa [getElem!_pos l i.val (lv ▸ i.2)]
theorem rows_at {n : ℕ} {l} {x : Fin n → List Fq} : Rows l (ofFn x) ↔ l.length = n ∧ ∀ i : Fin n, Holds l[i.val]!.val (x i) := by
  rw [Rows, List.ofFn_eq_map, List.forall₂_map_right_iff, forall₂_fin]
theorem clone_words (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem sum_map_map {α : Type} (l : List α) (f g : α → Fq) :
    ∑ i ∈ range (l.map f).length, (l.map f).getD i 0 * (l.map g).getD i 0 = (l.map fun b => f b * g b).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.map_cons, List.length_cons, sum_range_succ']; simp only [List.getD_cons_succ, ih]; simp [add_comm]

theorem mem_take_succ {α : Type} {l : List α} {t : ℕ} (h : t < l.length) (b : α) : b ∈ l.take (t + 1) ↔ b ∈ l.take t ∨ b = l[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.mem_append]; simp only [Option.toList_some, List.mem_singleton]

/-! ## The geometry -/
variable {geo : pack.Geometry} {g : Geometry}
theorem IsGeometry.dims (h : IsGeometry geo g) : geo.m.val = g.M ∧ geo.h.val = g.h ∧ geo.k.val = g.κ ∧ geo.d.val = g.D₀ := by
  simpa [nats] using h.shape
theorem Valid.facts (h : Valid g) : 1 ≤ g.κ ∧ g.κ ≤ g.M ∧ g.D₀ + 2 ≤ g.M ∧ g.h < g.M ∧ g.M ≤ 128 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  unfold Geometry.D₀ at *
  omega
theorem Valid.not_seeded (h : Valid g) (i : Fin g.M) : i ∉ Deal.seeded g i := by
  have := h.facts
  have hi := i.2
  rw [Deal.seeded, Deal.mem_within, Deal.mod_lt_two (x := i.val + 1) (by omega)]
  split_ifs <;> rw [Deal.mod_lt_two (by omega)] <;> split_ifs <;> omega
theorem Valid.solved (h : Valid g) (i : Fin g.M) : i ∈ Deal.solved g i := by
  have := h.facts
  rw [Deal.solved, Deal.mem_within, Nat.mod_eq_of_lt i.2, show i.val + g.M - i.val = g.M by omega, Nat.mod_self]; omega
/-- The helpers that dealer `i` seeds, and those whose points it solves, in order. -/
abbrev seeds (g : Geometry) (i : Fin g.M) := cycle g.M (i + 1) (g.D₀ + 1)
abbrev solves (g : Geometry) (i : Fin g.M) := cycle g.M i g.κ
theorem Valid.mem_seeds (h : Valid g) {i j : Fin g.M} : j ∈ seeds g i ↔ j ∈ Deal.seeded g i :=
  deal_mem_cycle (by have := h.facts; omega) j
theorem Valid.mem_solves (h : Valid g) {i j : Fin g.M} : j ∈ solves g i ↔ j ∈ Deal.solved g i :=
  deal_mem_cycle (by have := h.facts; omega) j

theorem random_eq (h : Valid g) (st : Deal.Streams g.M) (i j : Fin g.M) (u : ℕ) :
    ((seeds g i).map fun b => helperWeight (Deal.seeded g i) b (helperPt j) * st i b (Deal.place .random u)).sum =
      (Deal.randomPoly g st i u).eval (helperPt j) := by
  rw [← List.sum_toFinset _ (deal_cycle_nodup i.pos (by have := h.facts; omega)),
    show (seeds g i).toFinset = Deal.seeded g i from Finset.ext fun b => List.mem_toFinset.trans h.mem_seeds]
  rw [Deal.randomPoly]
  convert sum_helperWeight (Deal.seeded g i) (fun b => st i b (Deal.place .random u)) (helperPt j)
theorem deal_cover_eq (st : Deal.Streams g.M) (i a : Fin g.M) (u : ℕ) :
    ∑ j, coverWeight g i a j * (if j ∈ Deal.solved g i then 0 else st i j (Deal.place .cover u)) =
      (Deal.coverPoly g st i u).eval (helperPt a) := by
  rw [Deal.coverPoly, Deal.interpolate_congr _ _ (r' := ∑ j, (if j ∈ Deal.solved g i then 0 else st i j (Deal.place .cover u)) •
    Sum.elim (Pi.single j 1) 0), map_sum, Polynomial.eval_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [map_smul, Polynomial.eval_smul, coverWeight]
    split_ifs <;> simp [mul_comm]
  · rintro (b | s) hb
    · have : b ∉ Deal.solved g i := by simpa using hb
      simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inl, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, if_pos (mem_univ _), if_neg this]
    · simp only [Finset.sum_apply, Pi.smul_apply, Sum.elim_inr, Pi.zero_apply, smul_zero, sum_const_zero]

theorem seeded_spec (h : IsGeometry geo g) {a b : Fin g.M} (i j : Usize) (hi : i.val = a) (hj : j.val = b) :
    deal.seeded geo i j ⦃ r => r = true ↔ b ∈ Deal.seeded g a ⦄ := by
  obtain ⟨l, row⟩ := map_at h.seeded
  have row := row a
  have lr := nats_len row
  unfold deal.seeded deal.seeded_loop
  simp only [alloc.vec.Vec.index_slice_index]
  step with vec_get geo.seeded i (by omega) as ⟨v, hv⟩
  rw [← hi, ← hv] at row lr
  rw [hi] at row lr
  refine index_loop _ (fun k (r : Bool) => r = true ↔ b ∈ (seeds g a).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r ht e hr
    have ht : t.val < v.val.length := by simpa using ht
    have ht' : t.val < (seeds g a).length := lr ▸ ht
    simp only [deal.seeded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get geo.seeded i (by omega) as ⟨v', hv'⟩
    rw [← hv] at hv'; subst hv'
    step with vec_get as ⟨x, hx⟩
    have hx : x.val = (seeds g a)[t.val].val := hx ▸ nats_at row ht'
    simp only [mem_take_succ ht']
    split
    · rename_i c
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      have : (seeds g a)[t.val] = b := Fin.ext (by rw [← hx, c, hj])
      simp [this]
    · rename_i c
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      have : b ≠ (seeds g a)[t.val] := fun k => c (UScalar.eq_of_val_eq (by rw [hx, hj, k]))
      simp [this, hr]
  · intro it it' r e hr
    simp only [deal.seeded_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, List.take_of_length_le (by simp [lr]), h.valid.mem_seeds]
theorem solved_spec (h : IsGeometry geo g) {a b : Fin g.M} (i j : Usize) (hi : i.val = a) (hj : j.val = b) :
    deal.solved_at geo i j ⦃ r => r < geo.k ↔ b ∈ Deal.solved g a ⦄ := by
  obtain ⟨l, row⟩ := map_at h.solved
  have row := row a
  have lr := nats_len row
  have lk : (solves g a).length = geo.k.val := by rw [cycle_length a.pos, h.dims.2.2.1]
  unfold deal.solved_at deal.solved_at_loop
  refine index_loop _ (fun k (r : Usize) => r < geo.k ↔ b ∈ (solves g a).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro t it it' r ht e hr
    have ht' : t.val < (solves g a).length := lk ▸ ht
    simp only [deal.solved_at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step with vec_get geo.solved i (by omega) as ⟨v, hv⟩
    rw [hi] at hv
    rw [← hv] at row lr
    step with vec_get v t (lr ▸ ht') as ⟨x, hx⟩
    have hx : x.val = (solves g a)[t.val].val := hx ▸ nats_at row ht'
    simp only [mem_take_succ ht']
    split
    · rename_i c
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      have : (solves g a)[t.val] = b := Fin.ext (by rw [← hx, c, hj])
      have : t < geo.k := ht
      simp [*]
    · rename_i c
      refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
      have : b ≠ (solves g a)[t.val] := fun k => c (UScalar.eq_of_val_eq (by rw [hx, hj, k]))
      simp [this, hr]
  · intro it it' r e hr
    simp only [deal.solved_at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, List.take_of_length_le lk.le, h.valid.mem_solves]

theorem sentCount_eq (c : Deal.Count) (a b : Fin g.M) : sentCount c a b = if a = b then 0 else
    (if b ∈ Deal.seeded g a then 0 else Deal.dealings g c.random) + if b ∈ Deal.solved g a then Deal.dealings g c.cover else 0 := by
  unfold sentCount Deal.sent
  split_ifs <;> simp
theorem dealings_le (h : Valid g) (n : ℕ) : Deal.dealings g n ≤ n := by
  have := h.facts
  unfold Deal.dealings
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.div_eq_of_lt (by omega)]
  · refine Nat.div_le_of_le_mul ?_
    obtain ⟨k, hk⟩ : ∃ k, g.M - g.h = k + 1 := ⟨g.M - g.h - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hk]
    have : (k + 1) * (m + 1) = k * m + k + m + 1 := by ring
    omega
theorem dealings_spec (h : IsGeometry geo g) (n : Usize) : deal.dealings geo n ⦃ r => r.val = Deal.dealings g n ⦄ := by
  have := h.valid.facts
  have := h.dims
  unfold deal.dealings
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, Deal.dealings, show i.val = g.M - g.h by omega]
theorem sent_spec [Wide] (h : IsGeometry geo g) {a b : Fin g.M} (i j r c : Usize) (hi : i.val = a) (hj : j.val = b)
    (hr : r.val < 2 ^ 32) (hc : c.val < 2 ^ 32) : deal.sent geo i j r c ⦃ n => n.val = if a = b then 0 else
      (if b ∈ Deal.seeded g a then 0 else r.val) + if b ∈ Deal.solved g a then c.val else 0 ⦄ := by
  have := Wide.max
  unfold deal.sent
  split
  · rename_i e
    rw [if_pos (Fin.ext (by rw [← hi, ← hj, e]))]; simp
  rename_i e
  rw [if_neg fun k => e (UScalar.eq_of_val_eq (by rw [hi, hj, k]))]
  step with seeded_spec h i j hi hj as ⟨x, hx⟩
  by_cases c1 : b ∈ Deal.seeded g a
  · rw [if_pos (hx.2 c1), if_pos c1, bind_tc_ok]
    step with solved_spec h i j hi hj as ⟨y, hy⟩
    by_cases c2 : b ∈ Deal.solved g a
    · rw [if_pos (hy.2 c2), if_pos c2, bind_tc_ok]; step as ⟨z, hz⟩; simpa using hz
    · rw [if_neg (mt hy.1 c2), if_neg c2, bind_tc_ok]; step as ⟨z, hz⟩; simpa using hz
  · rw [if_neg (mt hx.1 c1), if_neg c1, bind_tc_ok]
    step with solved_spec h i j hi hj as ⟨y, hy⟩
    by_cases c2 : b ∈ Deal.solved g a
    · rw [if_pos (hy.2 c2), if_pos c2, bind_tc_ok]; step as ⟨z, hz⟩; simpa using hz
    · rw [if_neg (mt hy.1 c2), if_neg c2, bind_tc_ok]; step as ⟨z, hz⟩; simpa using hz
theorem sent_count [Wide] (h : IsGeometry geo g) {a b : Fin g.M} {n : Deal.Count} (i j r c : Usize) (hi : i.val = a) (hj : j.val = b)
    (hr : r.val = Deal.dealings g n.random) (hc : c.val = Deal.dealings g n.cover) (sr : r.val ≤ 2 ^ 24) (sc : c.val ≤ 2 ^ 24) :
    deal.sent geo i j r c ⦃ x => x.val = sentCount n a b ⦄ := by
  rw [sentCount_eq, ← hr, ← hc]
  exact sent_spec h i j r c hi hj (by omega) (by omega)

/-! ## Streams -/
variable [X : Streams] {O : Oracles}
/-- The model's name of a use. -/
def dealUse : deal.Use → Deal.Use | .Random => .random | .Cover => .cover | .Pad => .pad
theorem pair_spec (hX : Draws X O) (hg : Valid g) {me a b : Fin g.M} {key : Fin g.M → Bytes} (k : Array U8 32#usize) (rid phase what)
    (i j : Usize) (hi : i.val = a) (hj : j.val = b) (hk : bytes k.val = key (if a = me then b else a)) :
    deal.pair_stream k rid phase what i j ⦃ s =>
      Yields X s fun n => streams O me key (bytes rid.val) phase.val a b (Deal.place (dealUse what) (n + 0)) ⦄ := by
  have := hg.facts
  have ca : (UScalar.cast .U32 i).val = a := by
    rw [UScalar.cast_val_eq, hi]; exact Nat.mod_eq_of_lt (by have := a.2; simp; omega)
  have cb : (UScalar.cast .U32 j).val = b := by
    rw [UScalar.cast_val_eq, hj]; exact Nat.mod_eq_of_lt (by have := b.2; simp; omega)
  have core (tag : U8) (l : Slice U8) (s : Slice (Slice U8)) (e2 : tag.val = (dealUse what).tag) (el : bytes l.val = label "deal")
      (e : s.val = [k.to_slice, rid.to_slice, (Array.make 2#usize [phase, tag]).to_slice,
        (core.num.U32.to_le_bytes (UScalar.cast .U32 i)).to_slice, (core.num.U32.to_le_bytes (UScalar.cast .U32 j)).to_slice]) :
      hash.stream l s ⦃ s => Yields X s fun n =>
        streams O me key (bytes rid.val) phase.val a b (Deal.place (dealUse what) (n + 0)) ⦄ := by
    have ll : l.val.length = 16 := by have := congrArg List.length el; rw [bytes_length] at this; exact this
    refine WP.spec_mono (hX.stream l s ⟨⟨fun c => by simp [c] at ll, by simp [GyreHelped.Small, ll]⟩, ?_⟩) fun r hr => ?_
    · simp only [e, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl) <;> simp [GyreHelped.Small]
    · simp only [streams, Deal.place, Nat.unpair_pair, Nat.add_zero, ← hk, ← ca, ← cb, ← u32_to_le, ← e2]
      rw [e, el] at hr
      convert hr using 3
      have (x : U8) : Fin.ofNat 256 x.val = byte x := Fin.ext (Nat.mod_eq_of_lt (by scalar_tac))
      simp only [this]
      simp [parts, bytes]
  unfold deal.pair_stream
  cases what <;> simp only [Std.lift, bind_tc_ok] <;> exact core _ _ _ rfl (by decide) rfl
/-- The cell holds a stream that stands at place `k` of `f`. -/
def Stands (o : Option X.Stream) (f : ℕ → Fq) (k : ℕ) : Prop := ∃ s, o = some s ∧ Yields X s fun n => f (n + k)
theorem draw_spec {o : Option X.Stream} {f k} (h : Stands o f k) : deal.draw o ⦃ v o' => Is v (f k) ∧ Stands o' f (k + 1) ⦄ := by
  obtain ⟨s, rfl, h⟩ := h
  unfold deal.draw
  step with Yields.next h as ⟨v, s', h1, h2⟩
  exact ⟨h1, s', rfl, h2⟩
end Refine.GyreHelpedBatch
