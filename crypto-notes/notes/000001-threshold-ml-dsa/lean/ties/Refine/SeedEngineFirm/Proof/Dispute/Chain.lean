import Refine.SeedEngineFirm.Proof.Dispute.Moves
import Refine.SeedEngineFirm.Proof.Slots.Steps
/-! # The identities of the levels on the claims of one party -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O}

/-- A loop that ends at the first item with p. -/
theorem seek {α β : Type} (L : List α) (p : α → Bool) (body : Span → Result (ControlFlow Span β)) (Q : α → β → Prop) (N : β → Prop) (n : Usize)
    (hn : n.val = L.length) (hs : ∀ (i : Usize) it it' (hi : i.val < L.length), nextOf it = ok (some i, it') →
      body it ⦃ r => (p L[i.val] = true ∧ ∃ y, r = done y ∧ Q L[i.val] y) ∨ (¬ p L[i.val] = true ∧ r = cont it') ⦄)
    (hd : ∀ it it', nextOf it = ok (none, it') → body it ⦃ r => ∃ y, r = done y ∧ N y ⦄) :
    loop body ⟨0#usize, n⟩ ⦃ r => (L.find? p).elim (N r) (Q · r) ⦄ := by
  refine span_scan stepsSize body (fun k => ∀ j (h : j < L.length), j < k → ¬ p L[j] = true) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e h
    refine spec_mono (hs i it it' (hn ▸ hi) e) ?_
    rintro r (⟨k, y, rfl, q⟩ | ⟨k, rfl⟩)
    · refine .inr ⟨y, rfl, ?_⟩
      rwa [List.find?_eq_some_iff_getElem.2 ⟨k, i.val, hn ▸ hi, rfl, fun j hj => by simpa using h j _ hj⟩]
    · exact .inl ⟨rfl, fun j hj l => if c : j = i.val then c ▸ k else h j hj (by omega)⟩
  · intro it it' e h
    refine spec_mono (hd it it' e) fun r ⟨y, e, g⟩ => ⟨y, e, ?_⟩
    rwa [List.find?_eq_none.2 fun x m => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
      exact h j hj (by simp; omega)]

/-- n whole claims of one party. -/
def WholeRow (C : Dead R T) (s : List (sums.Value T)) (y : ℕ → R) (n : ℕ) : Prop := n ≤ s.length ∧ ∀ k (h : k < s.length), k < n → C.Is s[k].whole (y k)
theorem WholeRow.read {s : Slice (sums.Value T)} {y n} (h : WholeRow C s.val y n) (k : Usize) (hk : k.val < n) :
    Slice.index_usize s k ⦃ z => C.Is z.whole (y k.val) ⦄ :=
  spec_mono (Slice.index_usize_spec s k (hk.trans_le h.1)) fun _ e => e ▸ h.2 _ _ hk
theorem WholeRow.drop {s : List (sums.Value T)} {y n} (h : WholeRow C s y n) (i : ℕ) : WholeRow C (s.drop i) (fun k => y (i + k)) (n - i) :=
  ⟨by have := h.1; simp; omega, fun k _ hk => by rw [List.getElem_drop]; exact h.2 _ _ (by omega)⟩
theorem AreClaims.wholeRow {n u y} (h : AreClaims C (.replicate n True) u y) {j : ℕ} (hj : j < u.length) : WholeRow C u[j].val (cell y j) n := by
  obtain ⟨l, -, k⟩ := h.at hj
  exact ⟨by simp [l], fun i hi _ => (k i hi).1⟩
theorem AllAre.at {l : alloc.vec.Vec (alloc.vec.Vec T)} {y} (h : AllAre C l y) {j : ℕ} (hj : j < l.val.length) : C.Are l.val[j].val (y.getD j []) := by
  have e := List.Forall₂.length_eq h
  rw [List.getD_eq_getElem y _ (e ▸ hj)]
  exact (List.forall₂_iff_get.1 h).2 j hj (e ▸ hj)
theorem set_spec {z : Slice T} {n g} (h : Tally C.good C.el z.val n g) (i : Usize) (hi : i.val < n) {t y} (ht : C.Is t y) :
    Slice.update z i t ⦃ r => Tally C.good C.el r.val n fun j => if i.val = j then y else g j ⦄ :=
  spec_mono (h.write i hi (z := y - g i.val) ⟨ht.1, by rw [ht.2]; ring⟩) fun _ e => e.congr fun j _ => by
    split
    · next c => rw [c]; ring
    · exact add_zero _

variable {P : Plan}
theorem less_if_spec (L : Laws C P I) {x y p q} (hx : C.Is x p) (hy : C.Is y q) (w : Prop) [Decidable w] :
    walk.levels.less_if I x y (decide w) ⦃ r => C.Is r (p - if w then q else 0) ⦄ := by
  unfold walk.levels.less_if
  by_cases c : w
  · simp only [c, decide_true, if_true]; exact L.whole.minus' hx hy
  · simpa [c] using hx
theorem fold_level_spec (W64 : Words64) (L : Laws C P I) {far replies : Slice T} {f y : List R} (hf : C.Are far.val f) (hy : C.Are replies.val y) (b : Usize)
    (h2 : 2 ≤ b.val) (h8 : b.val ≤ 8) (lf : f.length = 2 * b.val - 1) (ly : y.length = 2 * b.val - 2) {s : Slice (sums.Value T)} {g}
    (hs : WholeRow C s.val g (4 * b.val - 4)) {z : Slice T} {n ζ} (hz : Tally C.good C.el z.val n ζ) (h0 : 0 < n) {claim γ} (hc : C.Is claim γ) :
    let next (x : R) (e : ℕ → R) := f.getD 0 0 * (x - ∑ m ∈ range (b.val - 1), e m) + ∑ m ∈ range (2 * b.val - 2), f.getD (m + 1) 0 * e m
    walk.levels.level I far b replies s z claim ⦃ r z' => C.Is r (next γ fun m => g (2 * m + 1)) ∧ Tally C.good C.el z'.val n fun k =>
      if k = 0 then next (ζ 0) fun m => g (2 * m) + y.getD m 0 else f.getD 0 0 * ζ k ⦄ := by
  intro next
  have um := umax W64
  have h := L.whole
  obtain ⟨o, ho, zero⟩ := h.zero
  have lf' : far.val.length = f.length := Are.length hf
  have ly' : replies.val.length = y.length := Are.length hy
  let e1 (m : ℕ) := g (2 * m + 1)
  let e0 (m : ℕ) := g (2 * m) + y.getD m 0
  unfold walk.levels.level walk.levels.level_loop0 walk.levels.level_loop1
  simp only [ho, bind_tc_ok]
  refine spec_bind (mul_ok W64 _ b (by simp; omega)) fun i ei => spec_bind (Usize.sub_spec (by simp at ei ⊢; omega)) fun k ek => ?_
  have ek : k.val = 2 * b.val - 2 := by simp at ei ek; omega
  refine spec_bind (index_loop _ (fun j (r : Slice T × T × T × T) =>
    Tally C.good C.el r.1.val n (fun q => if q = 0 then ζ 0 - ∑ m ∈ range (min j (b.val - 1)), e0 m else ζ q) ∧
    C.Is r.2.1 (γ - ∑ m ∈ range (min j (b.val - 1)), e1 m) ∧ C.Is r.2.2.1 (∑ m ∈ range j, f.getD (m + 1) 0 * e0 m) ∧
    C.Is r.2.2.2 (∑ m ∈ range j, f.getD (m + 1) 0 * e1 m))
    (fun r => Tally C.good C.el r.1.val n (fun q => if q = 0 then ζ 0 - ∑ m ∈ range (b.val - 1), e0 m else ζ q) ∧
    C.Is r.2.1 (γ - ∑ m ∈ range (b.val - 1), e1 m) ∧ C.Is r.2.2.1 (∑ m ∈ range (2 * b.val - 2), f.getD (m + 1) 0 * e0 m) ∧
    C.Is r.2.2.2 (∑ m ∈ range (2 * b.val - 2), f.getD (m + 1) 0 * e1 m)) _ _ _ (by simp)
    ⟨hz.congr fun q _ => by split <;> simp [*], by simpa using hc, zero, zero⟩ ?_ ?_) ?_
  · rintro m it it' ⟨z1, c1, kept, terms⟩ hm e ⟨g1, g2, g3, g4⟩
    rw [ek] at hm
    have step : ∀ (x : R) (u : ℕ → R), x - ∑ q ∈ range (min m.val (b.val - 1)), u q - (if m.val + 1 < b.val then u m.val else 0) =
        x - ∑ q ∈ range (min (m.val + 1) (b.val - 1)), u q := fun x u => by
      split
      · rw [min_eq_left (by omega), min_eq_left (by omega), sum_range_succ, sub_sub]
      · rw [min_eq_right (by omega), min_eq_right (by omega), sub_zero]
    obtain ⟨i1, q1, e1'⟩ := spec_imp_exists (mul_ok W64 2#usize m (by simp; omega))
    have e1' : i1.val = 2 * m.val := by simpa using e1'
    obtain ⟨i3, q3, e3⟩ := spec_imp_exists (Usize.add_spec (x := m) (y := 1#usize) (by simp; omega))
    have e3 : i3.val = m.val + 1 := by simpa using e3
    simp only [walk.levels.level_loop0.body, e, bind_tc_ok, uncurry_apply_pair, q1, q3]
    refine spec_bind (hs.read i1 (by omega)) fun v0 h0' => spec_bind (slice_is hy m (by omega)) fun t ht => spec_bind (h.plus' h0' ht) fun w hw => ?_
    refine spec_bind (Usize.add_spec (by simp; omega)) fun i2 e2 => ?_
    have e2 : i2.val = 2 * m.val + 1 := by simpa [e1'] using e2
    refine spec_bind (hs.read i2 (by omega)) fun v1 h1 => spec_bind (g1.read 0#usize h0) fun t1 ht1 => ?_
    have lt : (i3 < b) = (m.val + 1 < b.val) := propext (by rw [← e3]; exact UScalar.lt_equiv ..)
    rw [e1'] at hw
    rw [e2] at h1
    simp only [lt]
    refine spec_bind (less_if_spec L ht1 hw _) fun t2 ht2 => spec_bind (set_spec g1 0#usize h0 ht2) fun z2 hz2 => ?_
    refine spec_bind (less_if_spec L g2 h1 _) fun c2 hc2 => spec_bind (slice_is hf i3 (by omega)) fun t3 ht3 => ?_
    refine spec_bind (h.times' ht3 hw) fun t4 ht4 => spec_bind (h.plus' g3 ht4) fun k1 hk1 => spec_bind (slice_is hf i3 (by omega)) fun t5 ht5 => ?_
    refine spec_bind (h.times' ht5 h1) fun t6 ht6 => spec_bind (h.plus' g4 ht6) fun k2 hk2 => (spec_ok _).2 ⟨_, rfl, hz2.congr fun q _ => ?_, step γ e1 ▸ hc2, ?_, ?_⟩
    · by_cases c : q = 0
      · subst c; exact step (ζ 0) e0
      · simp [c, Ne.symm c]
    · rw [sum_range_succ, ← e3]; exact hk1
    · rw [sum_range_succ, ← e3]; exact hk2
  · rintro it it' ⟨z1, c1, kept, terms⟩ e g
    simp only [walk.levels.level_loop0.body, e, bind_tc_ok]
    rw [ek, min_eq_right (by omega)] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro ⟨z1, c1, kept, terms⟩ ⟨g1, g2, g3, g4⟩
  generalize eζ : (fun q => if q = 0 then ζ 0 - ∑ m ∈ range (b.val - 1), e0 m else ζ q) = ζ1 at g1
  refine spec_bind (index_loop _ (fun j (r : Slice T) => Tally C.good C.el r.val n fun q => if q < j then f.getD 0 0 * ζ1 q else ζ1 q)
    (fun r => Tally C.good C.el r.val n fun q => f.getD 0 0 * ζ1 q) _ _ _ (by simp) (by simpa using g1) ?_ ?_) fun z2 hz2 => ?_
  · intro j it it' r hj e hr
    have hj : j.val < n := by simpa [g1.1] using hj
    simp only [walk.levels.level_loop1.body, e, bind_tc_ok]
    refine spec_bind (hr.read j hj) fun t ht => spec_bind (slice_is hf 0#usize (by simp; omega)) fun t1 ht1 => spec_bind (h.times' ht ht1) fun t2 ht2 => ?_
    refine spec_bind (set_spec hr j hj ht2) fun r' hr' => (spec_ok _).2 ⟨_, rfl, hr'.congr fun q _ => ?_⟩
    by_cases c : j.val = q
    · subst c; simp [mul_comm]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · intro it it' r e hr
    simp only [walk.levels.level_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr.congr fun q hq => if_pos (by simpa [g1.1] using hq)⟩
  refine spec_bind (hz2.read 0#usize h0) fun t ht => spec_bind (h.plus' ht g3) fun t1 ht1 => spec_bind (set_spec hz2 0#usize h0 ht1) fun z3 hz3 => ?_
  refine spec_bind (slice_is hf 0#usize (by simp; omega)) fun t2 ht2 => spec_bind (h.times' g2 ht2) fun t3 ht3 => spec_bind (h.plus' ht3 g4) fun t4 ht4 => ?_
  refine (spec_ok _).2 ⟨⟨ht4.1, ht4.2.trans (by rw [mul_comm]; rfl)⟩, hz3.congr fun q _ => ?_⟩
  subst eζ
  by_cases c : q = 0
  · subst c; rfl
  · simp [c, Ne.symm c]

theorem nodeAt_add (l m : ℕ) : nodeAt v l 0 + 2 * m = nodeAt v l m := by simp only [nodeAt, mul_zero, add_zero]
theorem nodeAt_succ {l : ℕ} (hl : l < v.t.blocks.val.length) : nodeAt v (l + 1) 0 = nodeAt v l 0 + (4 * Slots.blocks v.t l - 4) := by
  have hl' : l < (nats v.t.blocks.val).length := by simpa using hl
  simp only [nodeAt, List.take_succ_eq_append_getElem hl', List.map_append, List.sum_append, Slots.blocks, getElem!_pos (nats v.t.blocks.val) l hl']
  simp; omega
theorem nodeAt_le {l k : ℕ} (h : l ≤ k) (hk : k ≤ v.t.blocks.val.length) : nodeAt v l 0 ≤ nodeAt v k 0 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [nodeAt_succ hk]; exact (ih (by omega)).trans (Nat.le_add_right ..)
theorem nodeAt_lt (h : OnTest C I u v) : ∀ l ≤ v.t.blocks.val.length, nodeAt v l 0 ≤ 64 + 28 * l
  | 0, _ => by
    have := h.test.test.2.1.lasts_le
    obtain ⟨_, _, _, _, _, _, _⟩ := h.valid
    simp [nodeAt]; omega
  | l + 1, hl => by
    have := nodeAt_lt h l (by omega)
    have := (h.test.test.2.1.at hl).2
    rw [nodeAt_succ hl]; omega
/-- What holds of level l. -/
theorem level_facts (h : OnTest C I u v) (l : Usize) (hl : l.val < v.t.levels.val.length) : let p := v.t.levels.val[l.val]; let n := 2 * Slots.blocks v.t l.val - 2
    ((nats v.t.levels.val)[l.val]!) = p.val ∧ l.val < v.t.blocks.val.length ∧ IsPlace v.P p.val .Kept C.whole n ∧
    (∃ a ∈ (step v.P p.val).mask, IsWire v.P a.val C.whole n) ∧ ∃ a ∈ (step v.P p.val).public, IsShown v.P a.val C.whole n := by
  have e : (nats v.t.levels.val)[l.val]! = (v.t.levels.val[l.val]).val := by rw [getElem!_pos _ _ (by simpa using hl)]; simp [nats]
  obtain ⟨k1, -, -, k2, k3⟩ := h.test.places.1 _ hl
  exact ⟨e, h.test.test.2.1.levels.1 ▸ hl, e ▸ k1, e ▸ k2, e ▸ k3⟩
theorem nodes_spec (h : OnTest C I u v) : walk.levels.nodes v.P v.t ⦃ r => nodeAt v 0 0 + r.val = nodeAt v v.t.levels.val.length 0 ⦄ := by
  have um := umax h.words
  have lb := h.test.test.2.1.counts.1
  unfold walk.levels.nodes walk.levels.nodes_loop
  refine index_loop _ (fun l (r : Usize) => nodeAt v 0 0 + r.val = nodeAt v l 0) _ _ _ _ (by simp) rfl ?_ ?_
  · intro l it it' r hl e hr
    have hl : l.val < v.t.levels.val.length := by simpa using hl
    obtain ⟨-, k0, k1, -⟩ := level_facts h l hl
    have := nodeAt_lt h _ k0.le
    obtain ⟨b2, b8⟩ := h.test.test.2.1.at k0
    have c := k1.2.2.2
    simp only [walk.levels.nodes_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    subst ep
    refine spec_bind (step_at _ k1.1) ?_
    rintro _ rfl
    refine spec_bind (mul_ok h.words _ _ (by simp; omega)) fun i ei => spec_bind (Usize.add_spec (by simp at ei; omega)) fun j ej => ?_
    exact (spec_ok _).2 ⟨_, rfl, by rw [nodeAt_succ k0]; simp at ei; omega⟩
  · intro it it' r e hr
    simp only [walk.levels.nodes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
theorem fold_spec (h : OnTest C I u v) (ha : IsPublic C a.public v) {s : Slice (sums.Value T)} {f y : List R}
    (hs : WholeRow C s.val (fun k => y.getD (nodeAt v 0 0 + k) 0) (nodeAt v v.t.levels.val.length 0 - nodeAt v 0 0)) {z : Slice T}
    (hz : Tally C.good C.el z.val v.P.terms.slots.val (chain C v f y 0).2) {claim} (hc : C.Is claim (chain C v f y 0).1) :
    walk.levels.Walk.fold I a u v.t s z claim ⦃ r z' => C.Is r (chain C v f y v.t.levels.val.length).1 ∧
      Tally C.good C.el z'.val v.P.terms.slots.val (chain C v f y v.t.levels.val.length).2 ⦄ := by
  have um := umax h.words
  have ht := h.test.test.2.1
  have lb := ht.counts.1
  have far := ha.2.2.2.2.2.2.1
  have lf : a.public.far.val.length = v.t.levels.val.length := by simpa using List.Forall₂.length_eq far
  unfold walk.levels.Walk.fold walk.levels.Walk.fold_loop
  rw [h.plan]
  refine index_loop _ (fun l (r : Slice T × T × Usize) => Tally C.good C.el r.1.val v.P.terms.slots.val (chain C v f y l).2 ∧
    C.Is r.2.1 (chain C v f y l).1 ∧ nodeAt v 0 0 + r.2.2.val = nodeAt v l 0) _ _ _ _ (by simp) ⟨hz, hc, rfl⟩ ?_ ?_
  · rintro l it it' ⟨z1, c1, i⟩ hl e ⟨g1, g2, g3⟩
    have hl : l.val < v.t.levels.val.length := by simpa using hl
    obtain ⟨ep, k0, k1, -, k3⟩ := level_facts h l hl
    obtain ⟨b2, b8⟩ := ht.at k0
    have n1 := nodeAt_succ (v := v) k0
    have n2 := nodeAt_le (v := v) (show l.val + 1 ≤ _ from hl) ht.levels.1.le
    have n3 := nodeAt_lt h _ k0.le
    have ls := hs.1
    dsimp only at g1 g2 g3
    simp only [walk.levels.Walk.fold_loop.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    have eb : b.val = Slots.blocks v.t l.val := by rw [eb, Slots.blocks, getElem!_pos _ _ (by simpa using k0)]; simp [nats]
    step as ⟨p, e1⟩
    subst e1
    refine spec_bind (reply_spec h.toOn _ k1.1 k3) fun rep hr => ?_
    step as ⟨q, eq⟩
    have hq := far.at (j := l.val) (by omega)
    rw [← eq, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range] at hq
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ s (by simp; omega)) fun s2 ⟨es, _⟩ => ?_
    have h2 : WholeRow C s2.val (fun k => y.getD (nodeAt v l.val 0 + k) 0) (4 * b.val - 4) := by
      have := hs.drop i.val
      rw [← es] at this
      exact ⟨le_trans (by omega) this.1, fun k hk lt => by have := this.2 k hk (by omega); simp only [← add_assoc, g3] at this; exact this⟩
    refine spec_bind (fold_level_spec h.words h.laws (far := q.deref) (by simpa using hq) hr.1 b (by omega) (by omega) (by simp [eb])
      ((Are.length hr.1).symm.trans (by rw [hr.2, eb])) h2 g1 h.valid.2.2.2.2.1 g2) ?_
    rintro ⟨c2, z2⟩ ⟨q1, q2⟩
    have lag0 : ∀ m < 2 * b.val - 1, ((List.range (2 * Slots.blocks v.t l.val - 1)).map fun m => lag C.nodes (2 * Slots.blocks v.t l.val - 1) m (v.z l.val)).getD m 0 =
        lag C.nodes (2 * Slots.blocks v.t l.val - 1) m (v.z l.val) := fun m hm => by rw [getD_range_map, if_pos (eb ▸ hm)]
    have sums : ∀ e : ℕ → R, ∑ m ∈ range (2 * b.val - 2), ((List.range (2 * Slots.blocks v.t l.val - 1)).map fun m =>
        lag C.nodes (2 * Slots.blocks v.t l.val - 1) m (v.z l.val)).getD (m + 1) 0 * e m =
        ∑ m ∈ range (2 * b.val - 2), lag C.nodes (2 * Slots.blocks v.t l.val - 1) (m + 1) (v.z l.val) * e m :=
      fun e => sum_congr rfl fun m hm => by rw [lag0 _ (by have := mem_range.1 hm; omega)]
    simp only [sums, lag0 0 (by omega), ← add_assoc (nodeAt v l.val 0), nodeAt_add] at q1 q2
    rw [eb] at q1 q2
    refine spec_bind (mul_ok h.words _ b (by simp; omega)) fun i1 e1 => spec_bind (Usize.sub_spec (by simp at e1 ⊢; omega)) fun i2 e2 => ?_
    refine spec_bind (Usize.add_spec (by simp at e1 e2; omega)) fun i3 e3 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, by simp at e1 e2 e3 ⊢; omega⟩
    · rw [chain, ep]; exact q2
    · rw [chain]; exact q1
  · rintro it it' ⟨z1, c1, i⟩ e ⟨g1, g2, -⟩
    simp only [walk.levels.Walk.fold_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g2, by simpa using g1⟩

end Refine.SeedEngineFirm.Dispute
