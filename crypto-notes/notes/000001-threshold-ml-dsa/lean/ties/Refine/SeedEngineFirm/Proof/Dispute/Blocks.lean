import Refine.SeedEngineFirm.Proof.Dispute.Cache
/-! # Sums: blocks and terms -/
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

/-- A term names a lane of this class, or a carried value. -/
def Named (C : Dead R T) (b : Seen) : At → Prop
  | .lane w i => w < b.P.nodes.val.length ∧ i < (node b.P w).count.val ∧ classOf (node b.P w).ring = C.cls
  | .carried n => n < cap ∧ Carries C b n
/-- All terms do, and there are not too many. -/
def Sum.Ok (C : Dead R T) (b : Seen) (S : Sum R) : Prop := S.terms.length < 2 ^ 56 ∧ ∀ a ∈ S.terms, Named C b a.1
/-- A sum in the making has no carried term yet, and its table starts with f. -/
def Growing (C : Dead R T) (s : sums.Sum T) (y : Sum R) (f : List R) : Prop :=
  IsSum C s y ∧ s.carried.val = [] ∧ f <+: s.table.val.map C.el ∧ s.blocks.val.length ≤ y.terms.length ∧ s.table.val.length < 2 ^ 58

/-! ## Lists -/
theorem range'_nil {α : Type} (l : List α) {a z : ℕ} (h : z ≤ a) : range' l a z = [] := by simp [range', Nat.sub_eq_zero_of_le h]
theorem range'_length {α : Type} (l : List α) {a z : ℕ} (h : z ≤ l.length) : (range' l a z).length = z - a := by simp [range']; omega
theorem range'_all {α : Type} (l : List α) : range' l 0 l.length = l := by simp [range']
theorem range'_append {α : Type} (l : List α) {a m z : ℕ} (h : a ≤ m) (h' : m ≤ z) : range' l a z = range' l a m ++ range' l m z := by
  unfold range'
  rw [show z - a = m - a + (z - m) by omega, List.take_add, List.drop_drop, show a + (m - a) = m by omega]
theorem range'_succ {α : Type} (l : List α) {a k : ℕ} (h : a ≤ k) (hk : k < l.length) : range' l a (k + 1) = range' l a k ++ [l[k]] := by
  rw [range'_append l h (Nat.le_succ k)]
  simp [range', List.take_one, List.head?_drop, hk]
theorem mem_range' {α : Type} {l : List α} {a z : ℕ} {x : α} (h : x ∈ range' l a z) : x ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)
theorem range'_left {α : Type} (l m : List α) {a z : ℕ} (h : z ≤ l.length) : range' (l ++ m) a z = range' l a z := by
  by_cases c : z ≤ a
  · rw [range'_nil _ c, range'_nil _ c]
  unfold range'
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem range'_right {α : Type} (l m : List α) {a z : ℕ} (h : l.length ≤ a) : range' (l ++ m) a z = range' m (a - l.length) (z - l.length) := by
  unfold range'
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]
  congr 1; omega
theorem range'_range {α : Type} (n : ℕ) (g : ℕ → α) {a z : ℕ} (h : z ≤ n) : range' ((List.range n).map g) a z = (List.range' a (z - a)).map g := by
  refine List.ext_getElem (by rw [range'_length _ (by simpa)]; simp) fun i h1 h2 => ?_
  simp [range']
/-- The items before number k, as a count. -/
def before {α : Type} (l : List α) (size : α → ℕ) (k : ℕ) : ℕ := ((l.take k).map size).sum
theorem before_succ {α : Type} (l : List α) (size : α → ℕ) {k : ℕ} (h : k < l.length) : before l size (k + 1) = before l size k + size l[k] := by
  rw [before, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, before]; simp
theorem before_mono {α : Type} (l : List α) (size : α → ℕ) {k n : ℕ} (h : k ≤ n) : before l size k ≤ before l size n := by
  unfold before
  rw [show n = k + (n - k) by omega, List.take_add, List.map_append, List.sum_append]; omega
theorem before_all {α : Type} (l : List α) (size : α → ℕ) {k : ℕ} (h : l.length ≤ k) : before l size k = (l.map size).sum := by
  rw [before, List.take_of_length_le h]
theorem before_le_sum {α : Type} (l : List α) (size : α → ℕ) (k : ℕ) : before l size k ≤ (l.map size).sum :=
  before_all l size (le_max_right k _) ▸ before_mono l size (le_max_left ..)
theorem flat_len {α β : Type} (l : List α) (g : α → List β) {size : α → ℕ} (h : ∀ a, (g a).length = size a) :
    (l.flatMap g).length = (l.map size).sum := by simp [List.length_flatMap, h]
/-- A range inside item k of a list of lists. -/
theorem range'_flat {α β : Type} (l : List α) (g : α → List β) {size : α → ℕ} (h : ∀ a, (g a).length = size a) {k a z : ℕ} (hk : k < l.length)
    (ha : before l size k ≤ a) (hz : z ≤ before l size k + size l[k]) :
    range' (l.flatMap g) a z = range' (g l[k]) (a - before l size k) (z - before l size k) := by
  have e : ((l.take k).flatMap g).length = before l size k := flat_len _ _ h
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk, List.flatMap_append, List.flatMap_cons]
  rw [range'_right _ _ (e ▸ ha), e, range'_left _ _ (by rw [h]; omega)]

theorem bind_ok_self {α : Type} (x : Result α) : (x >>= ok) = x := bind_pure x
theorem vec_get {α : Type} (l : alloc.vec.Vec α) (i : Usize) (h : i.val < l.val.length) : l.index_usize i ⦃ x => x = l.val[i.val] ⦄ :=
  alloc.vec.Vec.index_usize_spec l i h

/-! ## Blocks -/
theorem blockTerms_length (f : List R) (a : sums.Block T) : (blockTerms C f a).length = a.count.val := by simp [blockTerms]
/-- The factor of lane i of a block, less its scale. -/
def inTable (f : List R) (a : sums.Block T) (i : ℕ) : R := a.one.elim 1 (fun k => f.getD (k.val + i) 0) * a.two.elim 1 fun k => f.getD (k.val + i) 0
theorem blockTerms_eq (f : List R) (a : sums.Block T) : blockTerms C f a =
    (List.range a.count.val).map fun i => (.lane a.wire.val (a.first.val + i), C.el a.scale * inTable f a i) := by
  simp [blockTerms, inTable, mul_assoc]
theorem blockTerms_prefix {f g : List R} (h : f <+: g) (a : sums.Block T) (ha : ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ f.length) :
    blockTerms C g a = blockTerms C f a := by
  obtain ⟨t, rfl⟩ := h
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have e : ∀ o : Option Usize, (∀ k ∈ o, k ∈ a.one.toList ++ a.two.toList) →
      o.elim 1 (fun k => (f ++ t).getD (k.val + i) 0) = o.elim 1 fun k => f.getD (k.val + i) 0 := by
    rintro (_ | k) hk
    · rfl
    · have := ha k (hk k rfl)
      exact List.getD_append _ _ _ _ (by omega)
  rw [e _ (by simp +contextual), e _ (by simp +contextual)]
variable {s : sums.Sum T} {y : Sum R}
theorem IsSum.length (h : IsSum C s y) : y.terms.length = (s.blocks.val.map (·.count.val)).sum + s.carried.val.length := by
  rw [h.2.2.2.2, List.length_append, flat_len _ _ (blockTerms_length _), List.length_map]
theorem IsSum.starts (h : IsSum C s y) : s.starts.val.length = s.blocks.val.length + 1 := by simpa using congrArg List.length h.2.1
theorem IsSum.start (h : IsSum C s y) {k : ℕ} (hk : k ≤ s.blocks.val.length) : (nats s.starts.val)[k]! = before s.blocks.val (·.count.val) k := by
  rw [h.2.1, getElem!_pos _ _ (by simp; omega)]; simp [before]
theorem IsSum.start_at (h : IsSum C s y) (k : Usize) (hk : k.val ≤ s.blocks.val.length) :
    s.starts.index_usize k ⦃ r => r.val = before s.blocks.val (·.count.val) k.val ⦄ := by
  have l : k.val < (nats s.starts.val).length := by rw [nats_length, h.starts]; omega
  exact spec_mono (nats_at rfl k l) fun r e => by rw [e, ← h.start hk, getElem!_pos (nats s.starts.val) k.val l]
theorem IsSum.total (h : IsSum C s y) : s.starts.index_usize s.blocks.len ⦃ r => r.val = (s.blocks.val.map (·.count.val)).sum ⦄ :=
  spec_mono (h.start_at _ (by simp)) fun r e => by rw [e, before_all _ _ (by simp)]
/-- The block of term i. -/
theorem IsSum.find (h : IsSum C s y) (i : Usize) : sums.last_to s.starts.deref i ⦃ k => i.val < (s.blocks.val.map (·.count.val)).sum →
    ∃ hk : k.val < s.blocks.val.length, before s.blocks.val (·.count.val) k.val ≤ i.val ∧
      i.val < before s.blocks.val (·.count.val) k.val + s.blocks.val[k.val].count.val ⦄ := by
  refine spec_mono (last_to_spec _ i ?_ (List.ne_nil_of_length_pos (by simp [h.starts])) (by simp [h.start (Nat.zero_le _), before])) ?_
  · rw [deref_val, h.2.1, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun hk => before_mono _ _ hk.le
  · rintro k ⟨h1, h2, h3⟩ hi
    simp only [deref_val, h.starts] at h1 h2 h3
    rw [h.start (by omega)] at h2
    have hk : k.val < s.blocks.val.length := by
      by_contra c
      rw [before_all _ _ (by omega)] at h2; omega
    exact ⟨hk, h2, by rw [← before_succ, ← h.start hk]; exact h3 (by omega)⟩
theorem IsSum.block (h : IsSum C s y) {a} (ha : a ∈ s.blocks.val) :
    C.good a.scale ∧ ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ s.table.val.length :=
  ⟨h.1 _ (by simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨a, ha, rfl⟩)), h.2.2.1 a ha⟩
theorem IsSum.table (h : IsSum C s y) : C.Are s.table.val (s.table.val.map C.el) := ⟨fun a ha => h.1 a (by simp [ha]), rfl⟩
/-- A sum with another constant. -/
theorem Growing.constant {f c x} (h : Growing C s y f) (hc : C.Is c x) : Growing C { s with constant := c } ⟨y.terms, x⟩ f :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, hc, h.1.2.2.2.2⟩, h.2⟩
/-- An empty sum with a table. -/
theorem Growing.fill (h : Growing C s ⟨[], 0⟩ []) (t : alloc.vec.Vec T) {f} (ht : C.Are t.val f) (hl : f.length < 2 ^ 58) :
    Growing C { s with table := t } ⟨[], 0⟩ f := by
  have e : s.blocks.val = [] := List.eq_nil_of_length_eq_zero (by simpa using h.2.2.2.1)
  exact ⟨⟨by simpa [e, h.2.1] using ht.1, h.1.2.1, by simp [e], h.1.2.2.2.1, by simp [e, h.2.1]⟩, h.2.1, ht.2 ▸ List.prefix_refl _, by simp [e],
    by rwa [Are.length ht]⟩

variable {P : Plan} (W : Words64) (L : Laws C P I)
include W L
omit W in
theorem Laws.one : I.checkBigInst.WholeInst.node 1#usize ⦃ r => C.Is r 1 ⦄ :=
  spec_mono (L.whole.node 1#usize (by simp)) fun r h => by rwa [show (1#usize).val = 1 from rfl, L.whole.nodes.2] at h
theorem sum_new : sums.Sum.new I ⦃ s => Growing C s ⟨[], 0⟩ [] ∧ s.table.val = [] ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold sums.Sum.new
  simp only [hz, lift, bind_tc_ok, spec_ok]
  exact ⟨⟨⟨by simp, by simp [nats, alloc.slice.Slice.into_vec, Array.make], by simp, zero, by simp⟩, by simp, by simp, by simp, by simp⟩, by simp⟩
omit L in
/-- A block goes before the carried terms. -/
theorem push_any {l c x} (h : IsSum C s ⟨l ++ c, x⟩) (hc : c.length = s.carried.val.length) (a : sums.Block T) (g : C.good a.scale)
    (ha : ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ s.table.val.length) (hb : s.blocks.val.length < 2 ^ 56)
    (hl : l.length + a.count.val < 2 ^ 56) : sums.Sum.push I s a ⦃ r => IsSum C r ⟨l ++ blockTerms C (s.table.val.map C.el) a ++ c, x⟩ ∧
      r.table = s.table ∧ r.carried = s.carried ∧ r.blocks.val.length = s.blocks.val.length + 1 ⦄ := by
  have um := umax W
  have len := h.length
  simp only [List.length_append] at len
  obtain ⟨e1, e2⟩ := List.append_inj' h.2.2.2.2 (by simpa using hc)
  unfold sums.Sum.push
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind h.total fun i ei => spec_bind (add_ok W _ _ (by omega)) fun j ej => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [h.starts]; omega)) fun st es => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun bl eb => (spec_ok _).2 ⟨⟨?_, ?_, ?_, h.2.2.2.1, ?_⟩, rfl, rfl, by simp [eb]⟩
  · intro x hx
    simp only [eb, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx
    rcases hx with (hx | hx | rfl) | hx
    exacts [h.1 x (by simp only [List.mem_append]; tauto), h.1 x (by simp only [List.mem_append]; tauto), g,
      h.1 x (by simp only [List.mem_append]; tauto)]
  · dsimp only
    rw [es, nats_append, h.2.1, eb, List.length_append, List.length_singleton, List.range_succ (n := _ + 1), List.map_append]
    congr 1
    · exact List.map_congr_left fun k hk => by rw [List.take_append_of_le_length (by have := List.mem_range.1 hk; omega)]
    · simp [nats, ej, ei, List.take_of_length_le]
  · intro x hx
    rcases List.mem_append.1 (eb ▸ hx) with hx | hx
    exacts [h.2.2.1 x hx, List.mem_singleton.1 hx ▸ ha]
  · simp only [eb, List.flatMap_append, List.flatMap_singleton, ← e1, ← e2]
theorem sum_push {s y f} (h : Growing C s y f) (a : sums.Block T) (g : C.good a.scale) (h0 : 0 < a.count.val)
    (ha : ∀ k ∈ a.one.toList ++ a.two.toList, k.val + a.count.val ≤ f.length) (hl : y.terms.length + a.count.val < 2 ^ 56) :
    sums.Sum.push I s a ⦃ r => Growing C r ⟨y.terms ++ blockTerms C f a, y.constant⟩ f ∧ r.table = s.table ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := h3.length_le
  refine spec_mono (push_any W (l := y.terms) (c := []) (by simpa using h1) (by simp [h2]) a g
    (fun k hk => (ha k hk).trans (by simpa using this)) (by omega) hl) ?_
  rintro r ⟨r1, r2, r3, r4⟩
  rw [List.append_nil, blockTerms_prefix h3 a ha] at r1
  exact ⟨⟨r1, r3 ▸ h2, r2 ▸ h3, by simp [r4, blockTerms_length]; omega, r2 ▸ h5⟩, r2⟩
theorem sum_lane {s y f} (h : Growing C s y f) (w : Wire) (i : Usize) {a x} (ha : C.Is a x) (hl : y.terms.length + 1 < 2 ^ 56) :
    sums.Sum.lane I s w i a ⦃ r => Growing C r ⟨y.terms ++ [(.lane w.val i.val, x)], y.constant⟩ f ∧ r.table = s.table ⦄ := by
  unfold sums.Sum.lane
  refine spec_mono (sum_push W L h _ ha.1 (by simp) (by simp) (by simpa using hl)) fun r hr => ?_
  simpa [blockTerms, ha.2] using hr
theorem sum_wire {s y f} (h : Growing C s y f) (w : Wire) {a : Slice T} {x} (ha : C.Are a.val x) (h0 : x ≠ [])
    (hl : y.terms.length + x.length < 2 ^ 56) (ht : s.table.val.length + x.length < 2 ^ 58) : sums.Sum.wire I s w a ⦃ r =>
      Growing C r ⟨y.terms ++ x.mapIdx fun i c => (.lane w.val i, c), y.constant⟩ f ∧ r.table.val.length = s.table.val.length + x.length ⦄ := by
  have um := umax W
  have la : a.val.length = x.length := Are.length ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold sums.Sum.wire
  refine spec_bind (extend_spec' _ L.whole.clone _ _ (by omega)) fun t et => spec_bind L.one fun o ho => ?_
  have pre : s.table.val.map C.el <+: t.val.map C.el := by rw [et, List.map_append]; exact List.prefix_append ..
  have g : Growing C { s with table := t } y (t.val.map C.el) := by
    refine ⟨⟨fun c hc => ?_, h1.2.1, fun c hc k hk => (h1.2.2.1 c hc k hk).trans (by simp [et]), h1.2.2.2.1, ?_⟩, h2, List.prefix_refl _, h4,
      by simp [et]; omega⟩
    · simp only [et, List.mem_append] at hc
      rcases hc with ((hc | hc) | hc) | hc
      exacts [h1.1 c (by simp only [List.mem_append]; tauto), ha.1 c hc, h1.1 c (by simp only [List.mem_append]; tauto),
        h1.1 c (by simp only [List.mem_append]; tauto)]
    · rw [h1.2.2.2.2]
      congr 1
      exact List.flatMap_congr fun c hc => (blockTerms_prefix pre c (by simpa using h1.2.2.1 c hc)).symm
  refine spec_mono (sum_push W L g _ ho.1 (by simpa [la] using List.length_pos_iff.2 h0) (by simp [et]) (by simpa [la] using hl)) ?_
  rintro r ⟨r1, r2⟩
  have e : blockTerms C (t.val.map C.el) ⟨w, 0#usize, a.len, o, some s.table.len, none⟩ = x.mapIdx fun i c => (.lane w.val i, c) := by
    refine List.ext_getElem (by simp [blockTerms, la]) fun i h1 h2 => ?_
    have hi : i < x.length := by simpa using h2
    simp [blockTerms, ho.2, et, ha.2, List.getD_eq_getElem?_getD, List.getElem?_append_right, hi]
  rw [e] at r1
  exact ⟨⟨r1.1, r1.2.1, (h3.trans pre).trans r1.2.2.1, r1.2.2.2⟩, by simp [r2, et, la]⟩
theorem sum_len {s y} (h : IsSum C s y) (hl : y.terms.length < 2 ^ 56) : sums.Sum.len I s ⦃ r => r.val = y.terms.length ⦄ := by
  have len := h.length
  unfold sums.Sum.len
  simp only [alloc.vec.Vec.index_slice_index]
  exact spec_bind h.total fun i ei => spec_mono (add_ok W _ _ (by simp; omega)) fun r e => by simp [e, ei, len]
omit W in
theorem factor_at (ht : ∀ a ∈ s.table.val, C.good a) (k : sums.Block T) (hk : ∀ i ∈ k.one.toList ++ k.two.toList, i.val + k.count.val ≤ s.table.val.length)
    {a x} (ha : C.Is a x) (i : Usize) (hi : i.val < k.count.val) :
    sums.Sum.factor I s k a i ⦃ r => C.Is r (x * inTable (s.table.val.map C.el) k i.val) ⦄ := by
  have := s.table.property
  have one : ∀ {β} (j : Usize) {c z} {f : T → Result β} {post}, j ∈ k.one.toList ++ k.two.toList → C.Is c z →
      (∀ r, C.Is r (z * (s.table.val.map C.el).getD (j.val + i.val) 0) → f r ⦃ post ⦄) → (do
      let n ← j + i
      let t ← s.table.index_usize n
      let r ← I.checkBigInst.WholeInst.times c t
      f r) ⦃ post ⦄ := fun j c z f post hj hc hf => by
    have := hk j hj
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun n en => spec_bind (vec_is (el := C.el) (are_self ht) n (by omega)) fun t h => ?_
    exact spec_bind (L.whole.times' hc h) fun r hr => hf r (en ▸ hr)
  unfold sums.Sum.factor inTable
  simp only [alloc.vec.Vec.index_slice_index]
  cases e1 : k.one <;> cases e2 : k.two <;> simp only [bind_tc_ok, Option.elim, mul_one, one_mul, bind_assoc]
  · exact (spec_ok _).2 ha
  · have := one (f := ok) _ (List.mem_append_right _ (Option.mem_toList.2 e2)) ha fun r hr => (spec_ok _).2 hr
    simp only [bind_ok_self] at this; exact this
  · exact one _ (by simp [e1]) ha fun r hr => (spec_ok _).2 hr
  · refine one _ (by simp [e1]) ha fun r hr => ?_
    have := one (f := ok) _ (List.mem_append_right _ (Option.mem_toList.2 e2)) hr fun r hr => (spec_ok _).2 hr
    simp only [bind_ok_self, mul_assoc] at this; exact this
theorem sum_term {s y} (h : IsSum C s y) (ok : y.Ok C b) (i : Usize) (hi : i.val < y.terms.length) :
    sums.Sum.term I s i ⦃ a c => atOf a = y.terms[i.val].1 ∧ C.Is c y.terms[i.val].2 ⦄ := by
  have len := h.length
  have one : range' y.terms i.val (i.val + 1) = [y.terms[i.val]] := by rw [range'_succ _ le_rfl hi, range'_nil _ le_rfl, List.nil_append]
  have fl := flat_len s.blocks.val _ (blockTerms_length (C := C) (s.table.val.map C.el))
  unfold sums.Sum.term
  simp only [alloc.vec.Vec.index_slice_index]
  refine spec_bind (h.find i) fun k hk => spec_bind h.total fun n en => ?_
  split
  · next c =>
    have c : n.val ≤ i.val := c
    refine spec_bind (Usize.sub_spec c) fun j ⟨ej, _⟩ => spec_bind (vec_get _ j (by omega)) ?_
    rintro ⟨m, t⟩ e
    refine spec_bind (Usize.sub_spec c) fun j' ⟨ej', _⟩ => spec_bind (vec_get _ j' (by omega)) ?_
    rintro ⟨m', t'⟩ e'
    have : y.terms[i.val] = (.carried m.val, C.el t') := by
      simp only [h.2.2.2.2]
      rw [List.getElem_append_right (by omega), List.getElem_map]
      simp only [fl, ← en, ← ej, ← e]
      simp only [ej, ← ej', ← e'] at e
      rw [← (Prod.mk.inj e).2]
    refine (spec_ok _).2 ?_
    rw [this]
    exact ⟨rfl, h.1 _ (List.mem_append_right _ (List.mem_map.2 ⟨_, List.getElem_mem _, by rw [← e']⟩)), rfl⟩
  · next c =>
    have c : i.val < n.val := not_le.1 c
    obtain ⟨k1, k2, k3⟩ := hk (en ▸ c)
    refine spec_bind (vec_get _ k k1) fun a ea => spec_bind (h.start_at k k1.le) fun st es => ?_
    refine spec_bind (Usize.sub_spec (by omega)) fun j ⟨ej, _⟩ => ?_
    have hj : j.val < a.count.val := by rw [ea]; omega
    have : y.terms[i.val] = (.lane a.wire.val (a.first.val + j.val), C.el a.scale * inTable (s.table.val.map C.el) a j.val) := by
      generalize y.terms[i.val] = e at one ⊢
      rw [h.2.2.2.2, range'_left _ _ (by omega), range'_flat _ _ (blockTerms_length _) k1 k2 (by omega), ← ea, blockTerms_eq,
        range'_range _ _ (by omega), ← es, ← ej, show i.val + 1 - st.val - j.val = 1 by omega] at one
      exact (List.singleton_inj.1 one).symm
    have named := ok.2 _ (List.getElem_mem hi)
    rw [this] at named ⊢
    obtain ⟨g1, g2⟩ := h.block (ea ▸ List.getElem_mem k1)
    refine spec_bind (Usize.add_spec (by have := named.2.1; scalar_tac)) fun l el => ?_
    exact spec_bind (factor_at L h.table.1 a g2 ⟨g1, rfl⟩ j hj) fun t ht => (spec_ok _).2 ⟨by simp [atOf, el], ht⟩

end Refine.SeedEngineFirm.Dispute
