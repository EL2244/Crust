import Refine.SeedEngineFirm.Proof.Dispute.Carrier
import Refine.SeedEngineFirm.Proof.Dispute.Folds
import Refine.SeedEngine.Proof.Draw.Order
/-! # The parts of the gap -/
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

theorem or_pow (U j k : ℕ) : (U ||| 2 ^ j).testBit k ↔ U.testBit k ∨ j = k := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
theorem tie_facts {len} (h : Facts b len) {i} (hi : i < b.P.ties.val.length) : LinkOk b.P := by
  have := h.link
  split at this
  · simp [this.2.1] at hi
  · exact this.1.link.2.1
theorem slots_of_spec {len} (h : Facts b len) (i : Usize) (hi : i.val < b.P.ties.val.length) :
    asks.slots_of b.P i ⦃ r => ∀ s, r.val.testBit s ↔ ∃ w ∈ sides b.P i.val, (node b.P w).slot.val = s ⦄ := by
  have ok := ((tie_facts h hi).ties _ hi).2
  have sl := h.plan.1.toFramed.slots_bounds
  unfold asks.slots_of asks.slots_of_loop
  refine spec_bind (sides_at _ _ hi) fun l el => ?_
  refine Batch.Proof.list_loop (sides b.P i.val) _ (fun p (r : U32) => ∀ s, r.val.testBit s ↔ ∃ w ∈ p, (node b.P w).slot.val = s) _ _ _
    (len_nats el) (by simp) ?_ ?_
  · intro k it it' r hk e g _
    simp only [asks.slots_of_loop.body, e, bind_tc_ok]
    refine spec_bind (sides_at _ _ hi) fun l el => spec_bind (nats_at el k hk) fun w ew => ?_
    have hw := (ok _ (ew ▸ List.getElem_mem hk)).1
    refine spec_bind (node_at _ hw) fun n en => ?_
    have : n.slot.val < 16 := by have := (h.plan.1.nodes _ hw).2.2.2.1; rw [en]; omega
    step as ⟨x, ex⟩
    have ex : x.val = 2 ^ n.slot.val := by
      rw [ex, Nat.one_shiftLeft, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by simp; omega))
    simp only [lift, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun s => ?_⟩
    rw [UScalar.val_or, ex, or_pow, g, en, ew]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · intro it it' r e g
    simp only [asks.slots_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
/-- One word for each holder, whose bits tell the slots. -/
def Marks (n : ℕ) (l : List U32) (p : ℕ → ℕ → Prop) : Prop := l.length = n ∧ ∀ a < n, ∀ s, ((nats l)[a]!).testBit s ↔ p a s
theorem Marks.set {n l p} (h : Marks n l p) {a : ℕ} {x y : U32} {g : ℕ → Prop} (hx : x.val = (nats l)[a]!)
    (hy : ∀ s, y.val.testBit s ↔ g s) : Marks n (l.set a (x ||| y)) fun c s => p c s ∨ c = a ∧ g s := by
  refine ⟨by simp [h.1], fun c hc s => ?_⟩
  rw [nats_get (by simpa [h.1] using hc), List.getElem_set]
  split
  · next e => subst e; rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hx, h.2 _ hc, hy]; simp
  · next e => rw [← nats_get, h.2 _ hc]; simp [Ne.symm e]
theorem mark_ties_spec (W : Words64) {len} (h : Facts b len) (ring : Ring) (l : Slice U32) {p} (hl : Marks b.P.terms.n.val l.val p) :
    asks.mark_ties b.P ring l ⦃ r => Marks b.P.terms.n.val r.val fun a s => p a s ∨
      ∃ i < b.P.ties.val.length, Direct b.P i ring ∧ owners b.P i = 2 ^ a ∧ ∃ w ∈ sides b.P i, (node b.P w).slot.val = s ⦄ := by
  have nle := h.plan.1.toFramed.n_le
  unfold asks.mark_ties asks.mark_ties_loop folds.ties
  simp only [bind_tc_ok]
  refine index_loop _ (fun k (r : Slice U32) => Marks b.P.terms.n.val r.val fun a s => p a s ∨
    ∃ i < k, Direct b.P i ring ∧ owners b.P i = 2 ^ a ∧ ∃ w ∈ sides b.P i, (node b.P w).slot.val = s) _ _ _ _ (by simp) (by simpa using hl) ?_ ?_
  · intro i it it' r hi e g
    have hi : i.val < b.P.ties.val.length := by simpa using hi
    simp only [asks.mark_ties_loop.body, e, bind_tc_ok]
    refine spec_bind (direct_spec W h i ring hi) fun d ed => ?_
    split
    · next c =>
      have c := ed.1 c
      obtain ⟨a, ha, ea⟩ := (h.ties _ hi).2 _ c
      refine spec_bind (owners_spec h i) fun o eo => spec_bind (Draw.low32_spec o (by rw [eo, ea]; positivity)) fun t ⟨_, t1, _⟩ => ?_
      have t1 : t.val = a := by rw [eo, ea, Nat.testBit_two_pow] at t1; exact (of_decide_eq_true t1).symm
      simp only [lift, bind_tc_ok]
      refine spec_bind (slots_of_spec h i hi) fun m em => ?_
      have := g.1
      step as ⟨j, ej⟩
      have ej : j.val = a := by
        rw [ej, U32.cast_Usize_val_eq, t1]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨x, ex⟩
      step as ⟨r', er⟩
      refine ⟨_, rfl, ?_⟩
      have k := g.set (a := j.val) (x := x) (by rw [ex, nats_get]) em
      rw [er, Slice.set_val_eq]
      refine ⟨k.1, fun a' ha' s => (k.2 a' ha' s).trans ?_⟩
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, or_assoc, c, ea, true_and, ej]
      rw [Nat.pow_right_inj (by omega), eq_comm]
    · next c =>
      refine (spec_ok _).2 ⟨_, rfl, g.1, fun a' ha' s => (g.2 a' ha' s).trans ?_⟩
      simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, mt ed.2 c, false_and, or_false]
  · intro it it' r e g
    simp only [asks.mark_ties_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
theorem check_at (i : Usize) (h : i.val ≤ 1) : Array.index_usize program.MODULI i ⦃ m => m.check = gapRing i.val ⦄ := by
  step as ⟨m, hm⟩
  obtain c | c : i.val = 0 ∨ i.val = 1 := by omega
  all_goals simp [hm, c, program.MODULI, gapRing]
theorem gaps_spec (h : On C I u b) : asks.gaps I b.P ⦃ r => r.val.map (fun a => (a.1.val, a.2.val)) = gaps b.P C.whole ⦄ := by
  have W := h.words
  have M := umax W
  have nle := h.framed.n_le
  have sl := h.framed.slots_bounds
  have md : ∀ x ∈ b.P.numbers.val, x.modulus.val ≤ 1 := fun x m => by
    have := h.facts.link
    split at this
    · simp [this.2.2.1] at m
    · exact (this.1.link.2.1.numbers x m).1
  unfold asks.gaps asks.gaps_loop0 asks.gaps_loop1
  refine spec_bind (fromElem_spec _ _ rfl _) fun z ez => ?_
  refine spec_bind (Batch.Proof.list_loop b.P.numbers.val _ (fun p (r : alloc.vec.Vec U32) => Marks b.P.terms.n.val r.val fun a s =>
    s = 0 ∧ ∃ n ∈ p, n.owner.val = a ∧ gapRing n.modulus.val = C.whole) (fun r => Marks b.P.terms.n.val r.val fun a s =>
    s = 0 ∧ ∃ n ∈ b.P.numbers.val, n.owner.val = a ∧ gapRing n.modulus.val = C.whole) _ _ (by simp)
    ⟨by simp [ez], fun a ha s => by rw [nats_get (by simpa [ez] using ha)]; simp [ez]⟩ ?_ ?_) fun y hy => ?_
  · intro k it it' r hk e g _
    have m := List.getElem_mem hk
    have := g.1
    have ow := h.facts.numbers _ m
    simp only [asks.gaps_loop0.body, e, bind_tc_ok, h.laws.rings.1, ringEq_eq, lift]
    step as ⟨n, en⟩
    refine spec_bind (check_at _ (en ▸ md _ m)) fun o eo => ?_
    step as ⟨n', en'⟩
    subst en en'
    step as ⟨x, back, ex, eb⟩
    refine ⟨_, rfl, ?_⟩
    have k := g.set (a := (b.P.numbers.val[k.val]).owner.val) (x := x) (y := UScalar.cast_fromBool .U32 (decide (o.check = C.whole))) (g := fun s => s = 0 ∧ o.check = C.whole)
      (by rw [ex, nats_get]) fun s => by
        rw [UScalar.cast_fromBool_val_eq]
        by_cases c : o.check = C.whole <;> simp [c, Nat.testBit_one_eq_true_iff_self_eq_zero]
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine ⟨k.1, fun a ha s => (k.2 a ha s).trans ?_⟩
    simp only [eo, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, and_or_left]
    rw [eq_comm (a := a), and_left_comm]
  · intro it it' r e g
    simp only [asks.gaps_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, h.laws.rings.1]
  refine spec_bind (mark_ties_spec W h.facts C.whole _ hy) fun s hs => ?_
  have : b.P.terms.n.val * b.P.terms.slots.val ≤ 31 * 16 := Nat.mul_le_mul nle sl.2
  step as ⟨top, et⟩
  let f (k : ℕ) := (k / b.P.terms.slots.val, k % b.P.terms.slots.val)
  let g (a : ℕ × ℕ) : Bool := ((nats s.val)[a.1]!).testBit a.2
  refine index_loop _ (fun k (o : alloc.vec.Vec (Usize × Usize)) => o.val.length ≤ k ∧
    o.val.map (fun a => (a.1.val, a.2.val)) = ((List.range k).map f).filter g) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' o hk e ⟨g1, g2⟩
    simp only [asks.gaps_loop1.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    have : i.val < s.val.length := by rw [hs.1, ei]; exact (Nat.div_lt_iff_lt_mul sl.1).2 (et ▸ hk)
    refine spec_bind (vec_get ⟨s⟩ i this) fun x ex => ?_
    step as ⟨j, ej⟩
    have : j.val < 16 := by have := Nat.mod_lt k.val sl.1; omega
    step as ⟨y, ey⟩
    simp only [lift, bind_tc_ok]
    have bit := bit_one (b := y &&& 1#u32) ey rfl
    have eg : g (f k.val) = x.val.testBit j.val := by
      simp only [g, f, ← ei, ← ej, ex]; rw [nats_get ‹_›]; rfl
    rw [List.range_succ, List.map_append, List.filter_append, ← g2, List.map_singleton, List.filter_cons, eg]
    split
    · next c =>
      have c : x.val.testBit j.val = true := by
        rw [c] at bit; cases e : x.val.testBit j.val <;> simp [e] at bit ⊢
      step as ⟨i', ei'⟩
      step as ⟨j', ej'⟩
      step as ⟨o', eo⟩
      exact ⟨_, rfl, by rw [eo]; simpa using g1, by simp [eo, c, f, ei', ej']⟩
    · next c =>
      have c : x.val.testBit j.val = false := by
        cases e : x.val.testBit j.val
        exacts [rfl, (c (UScalar.eq_of_val_eq (by rw [bit, e]; rfl))).elim]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [c]⟩
  · rintro it it' o e ⟨-, g2⟩
    simp only [asks.gaps_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [g2, et, grid _ sl.1, gaps]
    refine List.filter_congr fun a ha => ?_
    have := hs.2 a.1 (List.mem_range.1 (List.mem_product.1 ha).1) a.2
    simp only [g]
    rw [Bool.eq_iff_iff, this, decide_eq_true_eq]
/-- The side of a sum place lies modulo q and has the lanes of the place. -/
theorem sum_tie {len} (h : Facts b len) {a} (ha : a ∈ summed b.P) : gapRing (modOf b.P a.tie.val) = .F ∧
    tied b.P a.tie.val = (step b.P a.place.val).count.val ∧ (node b.P a.mu.val).count.val = (step b.P a.place.val).count.val := by
  obtain ⟨-, -, -, -, mu, w, e, hw⟩ := h.sums.2 a ha
  exact ⟨by simp [modOf, e, hw.2.1, gapRing], by simp [tied, e, hw.2.2], mu.2.2⟩

end Refine.SeedEngineFirm.Dispute
