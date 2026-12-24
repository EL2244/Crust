-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Generators
import Refine.FlatRegistered.Proof.Same.PrimeSums
import Rust.FlatVerifyRegistered.Funs.Link
/-! # Sums over leaves: parts, segments and sides -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR)
open Rust (range_loop all_loop)

instance : Inhabited planes.Part := ⟨⟨0#usize, 0#usize, 0#u32⟩⟩
/-- A part as numbers: plane, segment and weight. -/
def partN (p : planes.Part) : ℕ × ℕ × ℕ := (p.plane.val, p.segment.val, p.weight.val)

theorem take_step {α : Type} (l : List α) {i : ℕ} (h : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] :=
  List.take_succ_eq_append_getElem h

theorem parts_of_spec (ps : Slice planes.Part) (m : Usize) :
    link.plain.parts_of ps m ⦃ v => v.val.map partN = (ps.val.map partN).filter fun p => p.2.1 = m.val ⦄ := by
  unfold link.plain.parts_of link.plain.parts_of_loop
  refine range_loop _ ps.length (fun i (v : alloc.vec.Vec planes.Part) => v.val.length ≤ i ∧
    v.val.map partN = ((ps.val.take i).map partN).filter fun p => p.2.1 = m.val) _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ⟨hl, hv⟩
    simp only [link.plain.parts_of_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    rw [take_step _ hi, List.map_append, List.filter_append, ← hv, ← hp]
    split
    · rename_i c
      step as ⟨q, hq⟩
      have : v.val.length < Usize.max := by scalar_tac
      step as ⟨w, hw⟩
      exact ⟨w, rfl, by simp [hw]; omega, by simp [hw, hq, ← hp, partN, c]⟩
    · rename_i c
      have : ¬ p.segment.val = m.val := fun h => c (UScalar.eq_of_val_eq h)
      exact (WP.spec_ok _).2 ⟨v, rfl, by omega, by simp [partN, this]⟩
  · intro it v e hv
    simp only [link.plain.parts_of_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, by simpa using hv.2⟩

theorem weight_bits_spec (ps : Slice planes.Part) :
    link.plain.weight_bits ps ⦃ r => ∀ p ∈ ps.val, p.weight.val ≤ r.val ⦄ := by
  unfold link.plain.weight_bits link.plain.weight_bits_loop
  refine range_loop _ ps.length (fun i (r : U32) => ∀ p ∈ ps.val.take i, p.weight.val ≤ r.val) _ _ _ (by simp) (by simp)
    (by simp) ?_ ?_
  · intro i it it' r hi e hr
    simp only [link.plain.weight_bits_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, fun q hq => ?_⟩
    rw [take_step _ hi, List.mem_append, List.mem_singleton, ← hp] at hq
    rw [hz, UScalar.val_or]
    exact hq.elim (fun h => (hr q h).trans Nat.left_le_or) fun h => h ▸ Nat.right_le_or
  · intro it r e hr
    simp only [link.plain.weight_bits_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, by simpa using hr⟩

/-- The squares that exponents up to bits need. -/
def Squares (a : Array e.E 32#usize) (g : L) (bits : ℕ) : Prop := ∀ b < 32, 2 ^ b ≤ bits → toL a.val[b]! = g ^ 2 ^ b

theorem squares_spec (g : e.E) (bits : U32) : link.plain.squares g bits ⦃ a => Squares a (toL g) bits.val ⦄ := by
  unfold link.plain.squares link.plain.squares_loop
  step as ⟨one, h1⟩
  refine range_loop _ 32 (fun i (s : Array e.E 32#usize × e.E) => (2 ^ i ≤ bits.val → toL s.2 = toL g ^ 2 ^ i) ∧
    ∀ b < i, 2 ^ b ≤ bits.val → toL s.1.val[b]! = toL g ^ 2 ^ b) _ _ _ rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, x⟩ hi e ⟨hx, ha⟩
    simp only [link.plain.squares_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    have c : k.val ≠ 0 ↔ 2 ^ i.val ≤ bits.val := by
      rw [hk, Nat.shiftRight_eq_div_pow, Nat.div_ne_zero_iff]; simp
    have up : 2 ^ (i.val + 1) ≤ bits.val → 2 ^ i.val ≤ bits.val := fun h => (Nat.pow_le_pow_right (by norm_num) (by omega)).trans h
    split
    · have h2 : 2 ^ i.val ≤ bits.val := c.1 (by scalar_tac)
      step as ⟨a', ha'⟩
      step as ⟨y, hy⟩
      refine ⟨(a', y), rfl, fun _ => by rw [hy, hx h2, ← pow_mul, ← pow_succ], fun b hb h => ?_⟩
      have hl : a.val.length = 32 := by simp
      rw [ha', Array.set_val_eq, set_get (by omega)]
      split
      · subst b; exact hx h2
      · exact ha b (by omega) h
    · have h2 : ¬ 2 ^ i.val ≤ bits.val := fun h => c.2 h (by scalar_tac)
      refine (WP.spec_ok _).2 ⟨(a, x), rfl, fun h => absurd (up h) h2, fun b hb h => ha b ?_ h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h' | rfl
      · exact h'
      · exact absurd h h2
  · rintro it ⟨a, x⟩ e h
    simp only [link.plain.squares_loop.body, e, bind_tc_ok]
    exact ⟨a, rfl, h.2⟩

theorem power_spec {a : Array e.E 32#usize} {g : L} {bits : ℕ} (ha : Squares a g bits) (w : U32) (hw : w.val ≤ bits) :
    link.plain.power a w ⦃ r => toL r = g ^ w.val ⦄ := by
  unfold link.plain.power link.plain.power_loop
  step as ⟨one, h1⟩
  refine range_loop _ 32 (fun i (s : e.E × Bool) => toL s.1 = g ^ (w.val % 2 ^ i) ∧ (s.2 = true → toL s.1 = 1)) _ _ _ rfl
    (by simp) (by simp [h1, Nat.mod_one]) ?_ ?_
  · rintro i it it' ⟨x, f⟩ hi e ⟨hx, hf⟩
    simp only [link.plain.power_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨c, hc⟩
    have ec : c.val = w.val / 2 ^ i.val % 2 := by
      rw [hc, UScalar.val_and, hk, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    split
    · have h1 : w.val / 2 ^ i.val % 2 = 1 := by rw [← ec]; scalar_tac
      have h2 : 2 ^ i.val ≤ bits := by
        refine le_trans ?_ hw
        by_contra h
        rw [Nat.div_eq_of_lt (by omega)] at h1
        omega
      have e2 : g ^ (w.val % 2 ^ (i.val + 1)) = toL x * toL a.val[i.val]! := by
        rw [Nat.mod_pow_succ, h1, Nat.mul_one, pow_add, hx, ha i hi h2]
      split
      · rename_i t
        step with array_get a i hi as ⟨u, hu⟩
        exact ⟨(u, false), rfl, by rw [e2, hf t, one_mul, hu], by simp⟩
      · step with array_get a i hi as ⟨u, hu⟩
        step as ⟨z, hz⟩
        exact ⟨(z, false), rfl, by rw [e2, ← hu]; exact hz, by simp⟩
    · have h1 : w.val / 2 ^ i.val % 2 = 0 := by
        have : c.val ≠ 1 := by scalar_tac
        omega
      exact (WP.spec_ok _).2 ⟨(x, f), rfl, by rw [Nat.mod_pow_succ, h1, Nat.mul_zero, Nat.add_zero]; exact hx, hf⟩
  · rintro it ⟨x, f⟩ e h
    simp only [link.plain.power_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, by rw [h.1, Nat.mod_eq_of_lt (show _ < 2 ^ 32 from w.hBounds)]⟩

variable {np ne : ℕ} {pl en : ℕ → L}

theorem part_leaves_spec {a : Array e.E 32#usize} {g : L} {bits : ℕ} (ha : Squares a g bits) (ps : Slice planes.Part)
    (hw : ∀ p ∈ ps.val, p.weight.val ≤ bits) (v : Slice e.E) (hv : Pt IsL v.val np pl) (hp : ∀ p ∈ ps.val, p.plane.val < np) :
    link.plain.leaves a ps v ⦃ r => toL r = ((ps.val.map partN).map fun p => pl p.1 * (1 + g ^ p.2.2)).sum ⦄ := by
  unfold link.plain.leaves link.plain.leaves_loop
  step as ⟨s, hs⟩
  refine WP.spec_bind (range_loop _ ps.length (fun i x => accL x = (((ps.val.take i).map partN).map fun p => pl p.1 * (1 + g ^ p.2.2)).sum)
    (fun x => accL x = ((ps.val.map partN).map fun p => pl p.1 * (1 + g ^ p.2.2)).sum) _ _ (by simp) (by simp) (by simp [hs]) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [link.plain.leaves_loop.body, e, bind_tc_ok]
    step as ⟨p, hp'⟩
    have mem : p ∈ ps.val := hp' ▸ List.getElem_mem _
    step with slice_get hv p.plane (hp p mem) as ⟨u, hu⟩
    step as ⟨q, hq⟩
    obtain rfl : q = p := hq.trans hp'.symm
    step with power_spec ha q.weight (hw q mem) as ⟨y, hy⟩
    step as ⟨y1, hy1⟩
    step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, hx, hu, hy1, hy, take_step _ hi, ← hp']
    simp [partN]
  · intro it x e hx
    simp only [link.plain.leaves_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, by simpa using hx⟩
  · intro x hx
    step as ⟨y, hy⟩
    rw [hy, hx]

theorem segment_spec {count : ℕ} {base : ℕ → L} (bs : Slice e.E) (hb : Pt IsL bs.val count base) (ps : Slice planes.Part)
    (v : Slice e.E) (hv : Pt IsL v.val np pl) (hp : ∀ p ∈ ps.val, p.plane.val < np) (u : Slice e.E) (hu : Pt IsL u.val ne en)
    (hc : count ≤ ne) :
    link.plain.segment bs ps v u ⦃ r => toL r = sideSum (ps.val.map partN) pl en count fun _ => base ⦄ := by
  unfold link.plain.segment link.plain.segment_loop
  step with weight_bits_spec as ⟨bits, hbits⟩
  step as ⟨s, hs⟩
  refine WP.spec_bind (range_loop _ count (fun i x => accL x = sideSum (ps.val.map partN) pl en i fun _ => base)
    (fun x => accL x = sideSum (ps.val.map partN) pl en count fun _ => base) _ _ (by simpa using hb.1) (by simp)
    (by simp [hs, sideSum]) ?_ ?_) ?_
  · intro i it it' x hi e hx
    simp only [link.plain.segment_loop.body, e, bind_tc_ok]
    step with slice_get hu i (by omega) as ⟨y, hy⟩
    step with slice_get hb i hi as ⟨g, hg⟩
    step with squares_spec as ⟨a, ha⟩
    step with part_leaves_spec ha ps hbits v hv hp as ⟨t, ht⟩
    step as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hx, hy, ht, hg, sideSum, sideSum, sum_range_succ]⟩
  · intro it x e hx
    simp only [link.plain.segment_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩
  · intro x hx
    step as ⟨y, hy⟩
    rw [hy, hx]

theorem segments_plus_spec (u v : e.E) : e.E.Insts.CoreOpsArithAddAssignE.add_assign u v ⦃ r => toL r = toL u + toL v ⦄ := add_spec u v
theorem Pt.deref {α β : Type} [Inhabited α] {I : α → β → Prop} {v : alloc.vec.Vec α} {n : ℕ} {p : ℕ → β} (h : Pt I v.val n p) :
    Pt I (alloc.vec.Vec.deref v).val n p := by rwa [Rust.deref_val]
theorem sum_total_spec {n : ℕ} {p : ℕ → L} (v : Slice e.E) (hv : Pt IsL v.val n p) :
    link.plain.total v ⦃ r => toL r = ∑ i ∈ range n, p i ⦄ := by
  unfold link.plain.total link.plain.total_loop
  refine range_loop _ n (fun i x => toL x = ∑ j ∈ range i, p j) _ _ _ (by simpa using hv.1) (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro i it it' x hi e hx
    simp only [link.plain.total_loop.body, e, bind_tc_ok]
    step with slice_get hv i hi as ⟨y, hy⟩
    step with segments_plus_spec as ⟨z, hz⟩
    exact ⟨z, rfl, by rw [hz, hx, hy, sum_range_succ]⟩
  · intro it x e hx
    simp only [link.plain.total_loop.body, e, bind_tc_ok]
    exact ⟨x, rfl, hx⟩

/-- The share has the parts ps, c weights w, and a point q of n coordinates on entries. -/
def ShareIs {T R : Type} [Inhabited T] (I : T → R → Prop) (sh : link.Share T) (ps : List (ℕ × ℕ × ℕ)) (c : ℕ) (w : ℕ → R)
    (n : ℕ) (q : ℕ → R) : Prop := sh.parts.val.map partN = ps ∧ Pt I sh.weights.val c w ∧ Pt I sh.entry.val n q
/-- The tables of eq on planes and on entries, and the count of entries in use. -/
def EqTablesAre (w : link.plain.Weights) (np ne count : ℕ) (pl en : ℕ → L) : Prop :=
  Pt IsL w.planes.val np pl ∧ Pt IsL w.entries.val ne en ∧ w.count.val = count ∧ count ≤ ne

variable {g : link.plain.Generators} {d count c n : ℕ} {η : ℕ → L} {ps : List (ℕ × ℕ × ℕ)} {wt : link.plain.Weights}

theorem mem_filter_plane {v : List planes.Part} {m : ℕ} (h : v.map partN = ps.filter fun p => p.2.1 = m) (hp : ∀ p ∈ ps, p.1 < np) :
    ∀ p ∈ v, p.plane.val < np := fun _ hm => hp _ (List.mem_of_mem_filter (h ▸ List.mem_map_of_mem hm))
theorem vec_index {α β : Type} [Inhabited α] {I : α → β → Prop} {v : alloc.vec.Vec α} {p : ℕ → β} (h : Pt I v.val n p)
    (i : Usize) (hi : i.val < n) : v.index_usize i ⦃ x => I x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl

theorem ring_segment_spec (hg : GenIs g d η) (h0 : dq ≤ d) {sh : link.Share fq.F} {w q t : ℕ → Fq}
    (hs : ShareIs IsF sh ps c w n q) (en' : Slice fq.F) {k : ℕ} (ht : Pt IsF en'.val k t) (hk : count ≤ k)
    (hw : EqTablesAre wt np ne count pl en) (hp : ∀ p ∈ ps, p.1 < np) (m : Usize) (hm : m.val < c) :
    link.plain.ring_segment g sh en' wt m ⦃ r =>
      toL r = sideSum (ps.filter fun p => p.2.1 = m.val) pl en count fun _ x => baseOf A η 0 (w m.val * t x) ⦄ := by
  unfold link.plain.ring_segment
  step with parts_of_spec as ⟨v, hv⟩
  rw [Rust.deref_val, hs.1] at hv
  step as ⟨b, hb⟩
  split
  · have : v.val = [] := by simp_all
    rw [WP.spec_ok, toL_ZERO, ← hv, this, List.map_nil, sideSum_nil]
  · step with vec_index hs.2.1 m hm as ⟨f, hf⟩
    step with ring_bases_spec hg h0 hf en' ht wt.count (hw.2.2.1 ▸ hk) as ⟨bs, hbs⟩
    rw [hw.2.2.1] at hbs
    refine WP.spec_mono (segment_spec _ (by simpa using hbs) _ _ (by simpa using hw.1)
      (by simpa using mem_filter_plane hv hp) _ (by simpa using hw.2.1) hw.2.2.2) fun r h => ?_
    rw [h, Rust.deref_val, hv]
theorem ring_sum_spec {R : Type} (rn : run.Runner R) (r : R) (hg : GenIs g d η) {sh : link.Share fq.F} {w q : ℕ → Fq}
    (hs : ShareIs IsF sh ps c w n q) (hn : n ≤ 31) (h0 : c = 0 ∨ dq ≤ d ∧ count ≤ 2 ^ n)
    (hw : EqTablesAre wt np ne count pl en) (hp : ∀ p ∈ ps, p.1 < np ∧ p.2.1 < c) :
    link.plain.ring_sum rn r g sh wt ⦃ x =>
      toL x = sideSum ps pl en count fun m x => baseOf A η 0 (w m * eqR n q x) ⦄ := by
  unfold link.plain.ring_sum link.plain.ring_sum_loop
  step with fq_eq_table_spec _ (Pt.deref hs.2.2) hn as ⟨t, ht⟩
  refine WP.spec_bind (range_loop _ c (fun i (v : alloc.vec.Vec e.E) => Pt IsL v.val i fun m =>
      sideSum (ps.filter fun p => p.2.1 = m) pl en count fun _ x => baseOf A η 0 (w m * eqR n q x))
    (fun v => Pt IsL v.val c fun m =>
      sideSum (ps.filter fun p => p.2.1 = m) pl en count fun _ x => baseOf A η 0 (w m * eqR n q x)) _ _
    (by simpa using hs.2.1.1) (by simp) Pt.nil ?_ ?_) ?_
  · intro m it it' v hm e hv
    simp only [link.plain.ring_sum_loop.body, e, bind_tc_ok]
    have h1 := h0.resolve_left (by omega)
    step with ring_segment_spec hg h1.1 hs _ (Pt.deref ht) h1.2 hw (fun p m => (hp p m).1) m hm as ⟨z, hz⟩
    have : v.val.length < Usize.max := by have := hv.1; have := hs.2.1.1; scalar_tac
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu]
    exact (hv.push hz).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.ring_sum_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩
  · intro v hv
    refine WP.spec_mono (sum_total_spec _ (by simpa using hv)) fun x hx => ?_
    rw [hx, sum_segments (fun p m => (hp p m).2) pl en count fun m x => baseOf A η 0 (w m * eqR n q x)]

theorem digest_segment_spec (hg : GenIs g d η) (h0 : dq + dp ≤ d) {sh : link.Share fp.Fp} {w q t : ℕ → Fp}
    (hs : ShareIs IsG sh ps c w n q) (en' : Slice fp.Fp) {k : ℕ} (ht : Pt IsG en'.val k t) (hk : count ≤ k)
    (hw : EqTablesAre wt np ne count pl en) (hp : ∀ p ∈ ps, p.1 < np) (m : Usize) (hm : m.val < c) :
    link.plain.digest_segment g sh en' wt m ⦃ r =>
      toL r = sideSum (ps.filter fun p => p.2.1 = m.val) pl en count fun _ x => baseOf B η dq (w m.val * t x) ⦄ := by
  unfold link.plain.digest_segment
  step with parts_of_spec as ⟨v, hv⟩
  rw [Rust.deref_val, hs.1] at hv
  step as ⟨b, hb⟩
  split
  · have : v.val = [] := by simp_all
    rw [WP.spec_ok, toL_ZERO, ← hv, this, List.map_nil, sideSum_nil]
  · step with vec_index hs.2.1 m hm as ⟨f, hf⟩
    step with digest_bases_spec hg h0 hf en' ht wt.count (hw.2.2.1 ▸ hk) as ⟨bs, hbs⟩
    rw [hw.2.2.1] at hbs
    refine WP.spec_mono (segment_spec _ (by simpa using hbs) _ _ (by simpa using hw.1)
      (by simpa using mem_filter_plane hv hp) _ (by simpa using hw.2.1) hw.2.2.2) fun r h => ?_
    rw [h, Rust.deref_val, hv]
theorem digest_sum_spec {R : Type} (rn : run.Runner R) (r : R) (hg : GenIs g d η) {sh : link.Share fp.Fp} {w q : ℕ → Fp}
    (hs : ShareIs IsG sh ps c w n q) (hn : n ≤ 31) (h0 : c = 0 ∨ dq + dp ≤ d ∧ count ≤ 2 ^ n)
    (hw : EqTablesAre wt np ne count pl en) (hp : ∀ p ∈ ps, p.1 < np ∧ p.2.1 < c) :
    link.plain.digest_sum rn r g sh wt ⦃ x =>
      toL x = sideSum ps pl en count fun m x => baseOf B η dq (w m * eqR n q x) ⦄ := by
  unfold link.plain.digest_sum link.plain.digest_sum_loop
  step with fp_eq_table_spec _ (Pt.deref hs.2.2) hn as ⟨t, ht⟩
  refine WP.spec_bind (range_loop _ c (fun i (v : alloc.vec.Vec e.E) => Pt IsL v.val i fun m =>
      sideSum (ps.filter fun p => p.2.1 = m) pl en count fun _ x => baseOf B η dq (w m * eqR n q x))
    (fun v => Pt IsL v.val c fun m =>
      sideSum (ps.filter fun p => p.2.1 = m) pl en count fun _ x => baseOf B η dq (w m * eqR n q x)) _ _
    (by simpa using hs.2.1.1) (by simp) Pt.nil ?_ ?_) ?_
  · intro m it it' v hm e hv
    simp only [link.plain.digest_sum_loop.body, e, bind_tc_ok]
    have h1 := h0.resolve_left (by omega)
    step with digest_segment_spec hg h1.1 hs _ (Pt.deref ht) h1.2 hw (fun p m => (hp p m).1) m hm as ⟨z, hz⟩
    have : v.val.length < Usize.max := by have := hv.1; have := hs.2.1.1; scalar_tac
    step as ⟨u, hu⟩
    refine ⟨u, rfl, ?_⟩
    rw [hu]
    exact (hv.push hz).congr fun j _ => by rw [Function.update_eq_self]
  · intro it v e hv
    simp only [link.plain.digest_sum_loop.body, e, bind_tc_ok]
    exact ⟨v, rfl, hv⟩
  · intro v hv
    refine WP.spec_mono (sum_total_spec _ (by simpa using hv)) fun x hx => ?_
    rw [hx, sum_segments (fun p m => (hp p m).2) pl en count fun m x => baseOf B η dq (w m * eqR n q x)]

theorem weighed_spec (v : Slice planes.Part) (k : Usize) :
    link.weighed v k ⦃ r => r = true ↔ ∀ p ∈ v.val.map partN, p.2.1 < k.val ⦄ := by
  unfold link.weighed link.weighed_loop
  refine WP.spec_mono (all_loop _ (fun j => v.val[j]!.segment.val < k.val) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro i it it' x _ hi e
    simp only [link.weighed_loop.body, e, bind_tc_ok]
    have hl : i.val < v.val.length := by simpa using hi
    step as ⟨p, hp⟩
    rw [getElem!_pos v.val i.val hl, ← hp]
    split
    · exact (WP.spec_ok _).2 ⟨false, rfl, by simp; scalar_tac⟩
    · exact (WP.spec_ok _).2 ⟨x, rfl, by simp; scalar_tac⟩
  · intro it it' x e
    simp only [link.weighed_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl
  · rw [h, List.forall_mem_map, List.forall_mem_iff_forall_getElem]
    simp only [true_and, partN]
    refine ⟨fun c j hj => ?_, fun c j _ hj => ?_⟩
    · rw [← getElem!_pos v.val j hj]; exact c j (by simp) (by simpa using hj)
    · have hj' : j < v.val.length := by simpa using hj
      rw [getElem!_pos v.val j hj']; exact c j hj'

/-- The two sums of a side. A share with no weights needs no tables. -/
theorem side_sums_spec {R : Type} (rn : run.Runner R) (r : R) (sd : link.Side) (hg : GenIs g d η) {pp pe : ℕ → L}
    (hpl : Pt IsL sd.plane.val np pp) (hen : Pt IsL sd.entry.val ne pe) (h31 : np ≤ 31 ∧ ne ≤ 31)
    (hc : 8 * sd.vectors.val = count) (hce : count ≤ 2 ^ ne) {qs : List (ℕ × ℕ × ℕ)} {c' n' : ℕ} {w q : ℕ → Fq} {w' q' : ℕ → Fp}
    (hF : ShareIs IsF sd.ring ps c w n q) (hG : ShareIs IsG sd.digest qs c' w' n' q') (hn : n ≤ 31 ∧ n' ≤ 31)
    (h1 : c = 0 ∨ dq ≤ d ∧ count ≤ 2 ^ n) (h2 : c' = 0 ∨ dq + dp ≤ d ∧ count ≤ 2 ^ n')
    (hp : ∀ p ∈ ps, p.1 < 2 ^ np ∧ p.2.1 < c) (hq : ∀ p ∈ qs, p.1 < 2 ^ np ∧ p.2.1 < c') :
    link.Side.sums rn sd r g ⦃ out => ∃ a, out = .Ok a ∧
      toL a.val[0]! = sideSum ps (eqv np pp) (eqv ne pe) count (fun m x => baseOf A η 0 (w m * eqR n q x)) ∧
      toL a.val[1]! = sideSum qs (eqv np pp) (eqv ne pe) count fun m x => baseOf B η dq (w' m * eqR n' q' x) ⦄ := by
  unfold link.Side.sums
  step with weighed_spec as ⟨b, hb⟩
  have tb : b = true := hb.2 fun p m => by
    have := hF.2.1.1
    have := (hp p (by simpa [hF.1] using m)).2
    scalar_tac
  subst tb
  rw [if_pos rfl]
  simp only [bind_assoc_eq, bind_tc_ok]
  step with weighed_spec as ⟨b, hb⟩
  have tb : b = true := hb.2 fun p m => by
    have := hG.2.1.1
    have := (hq p (by simpa [hG.1] using m)).2
    scalar_tac
  subst tb
  simp only [need_eq, if_true, bind_tc_ok, branch_ok]
  unfold link.plain.sums
  step with eq_table_spec _ (Pt.deref hpl) h31.1 as ⟨v, hv⟩
  step with eq_table_spec _ (Pt.deref hen) h31.2 as ⟨u, hu⟩
  have : 2 ^ ne ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h31.2
  step as ⟨k, hk⟩
  have hw : EqTablesAre ⟨v, u, k⟩ (2 ^ np) (2 ^ ne) count (eqv np pp) (eqv ne pe) := ⟨hv, hu, by simp only; omega, hce⟩
  step with ring_sum_spec rn r hg hF hn.1 h1 hw hp as ⟨x, hx⟩
  step with digest_sum_spec rn r hg hG hn.2 h2 hw hq as ⟨y, hy⟩
  exact ⟨_, rfl, by simpa using hx, by simpa using hy⟩

end Refine.FlatRegistered.Code
