import Refine.SeedEngine.Proof.Primes.Base
/-! # The weighted rows of a line modulo P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

section
variable {s : store.Store} {c : ℕ}
theorem lanes_of_spec (w : Option Wire) (g : Usize) (h : ∀ a ∈ w, HasP s.points.val a.val c) (hg : 6 * g.val ≤ c) :
    check.primes.lanes_of s w g ⦃ r => IsSix r (along6 (fun i => w.elim 0 fun a => wordAt Six s.points.val a.val i) g.val) ⦄ := by
  cases w with
  | none => exact spec_mono defaultSix_spec fun r hr => by simpa [along6_zero] using hr
  | some a => exact spec_mono (lanes_spec a g (h a rfl) hg) fun r hr => hr.isSix
theorem shown_spec (w : Option Public) (g : Usize) (h : ∀ a ∈ w, HasP s.publics.val a.val c) (hg : 6 * g.val ≤ c) :
    check.primes.shown s w g ⦃ r => IsSix r (along6 (fun i => w.elim 0 fun a => wordAt Six s.publics.val a.val i) g.val) ⦄ := by
  cases w with
  | none => exact spec_mono defaultSix_spec fun r hr => by simpa [along6_zero] using hr
  | some a =>
    have h := h a rfl
    refine public_words s a h.1.1 fun v e => spec_mono (group_spec v g (e ▸ h.2) (by rw [e, h.1.2]; exact hg)) fun r hr => ?_
    rw [e] at hr
    exact hr.isSix
end

section
variable {s : store.Store} {L : Line} (hf : ∀ a ∈ formWires L.form, HasP s.points.val a L.count.val)
  (hw : ∀ a ∈ L.wire, HasP s.points.val a.val L.count.val) (hu : ∀ u ∈ L.public, HasP s.publics.val u.val L.count.val)
include hf
theorem linear_has : ∀ a ∈ L.form.linear, HasP s.points.val a.val L.count.val := fun a ha =>
  hf _ (List.mem_append_right _ (List.mem_map.2 ⟨a, Option.mem_toList.2 ha, rfl⟩))
theorem pair_has {p : Wire × Wire} (hp : p ∈ L.form.products.val) :
    HasP s.points.val p.1.val L.count.val ∧ HasP s.points.val p.2.val L.count.val :=
  ⟨hf _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)), hf _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩
theorem row_loop_spec (g n : Usize) (hg : 6 * g.val ≤ L.count.val) (hn : n.val ≤ L.form.products.val.length) (row : prime.Six) {y}
    (hr : IsSix row y) : check.primes.row_loop ⟨0#usize, n⟩ s L.form.products g row ⦃ r => IsSix r (y + along6 (fun i =>
      ((L.form.products.val.take n.val).map fun p => wordAt Six s.points.val p.1.val i * wordAt Six s.points.val p.2.val i).sum) g.val) ⦄ := by
  unfold check.primes.row_loop
  refine index_loop _ (fun k r => IsSix r (y + along6 (fun i => ((L.form.products.val.take k).map fun p =>
    wordAt Six s.points.val p.1.val i * wordAt Six s.points.val p.2.val i).sum) g.val)) _ _ _ _ (by simp)
    (by simpa [along6_zero] using hr) ?_ ?_
  · intro t it it' r ht e hr
    have ht : t.val < L.form.products.val.length := by omega
    simp only [check.primes.row_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec _ t ht) ?_
    rintro ⟨a, b⟩ ea
    obtain ⟨m1, m2⟩ := pair_has hf (p := (a, b)) (ea ▸ List.getElem_mem ht)
    refine spec_bind (lanes_spec a g m1 hg) fun u h1 => spec_bind (lanes_spec b g m2 hg) fun v h2 => ?_
    refine spec_bind (h1.products h2) fun p hp => spec_bind (plusSix r p hr hp) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, along6_add, ← add_assoc, ← ea]
    exact hz
  · intro it it' r e hr
    simp only [check.primes.row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
include hw hu
theorem row_spec (products : Bool) (g n : Usize) (hg : 6 * g.val ≤ L.count.val)
    (hn : n.val = if products then L.form.products.val.length else 0) :
    check.primes.row s L g n ⦃ r => IsSix r (along6 (rowP s L products) g.val) ⦄ := by
  unfold check.primes.row
  refine spec_bind (lanes_of_spec _ g (linear_has hf) hg) fun a ha => spec_bind (lanes_of_spec _ g hw hg) fun b hb => ?_
  refine spec_bind (minusSix a b ha hb) fun o ho => spec_bind (shown_spec _ g hu hg) fun u hu => spec_bind (minusSix o u ho hu) fun o' ho' => ?_
  refine spec_mono (row_loop_spec hf g n hg (by rw [hn]; split <;> omega) o' ho') fun r hr => ?_
  rw [← along6_sub, ← along6_sub, ← along6_add, hn] at hr
  unfold rowP
  cases products <;> simpa using hr
theorem rowP_past (products : Bool) {i : ℕ} (hi : L.count.val ≤ i) : rowP s L products i = 0 := by
  have pt : ∀ l w, HasP l w L.count.val → wordAt Six l w i = 0 := fun l w h => word_past (h.1.2 ▸ hi)
  have e1 : ∀ (l : List store.Data) (o : Option Usize), (∀ a ∈ o, HasP l a.val L.count.val) →
      (o.elim 0 fun a => wordAt Six l a.val i) = 0 := fun l o h => by
    cases o with
    | none => rfl
    | some a => exact pt _ _ (h a rfl)
  have e4 : (L.form.products.val.map fun p => wordAt Six s.points.val p.1.val i * wordAt Six s.points.val p.2.val i).sum = 0 :=
    List.sum_eq_zero fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      rw [pt _ _ (pair_has hf hp).1, zero_mul]
  simp only [rowP]
  rw [e1 _ _ (linear_has hf), e1 _ _ hw, e1 _ _ hu, e4]
  simp
theorem rows_spec (P : Plan) (w : Slice prime.Six) (products : Bool) (hr : RedSix w.val) (hl : upto L.count.val 6 ≤ w.val.length) :
    prime.Six.Insts.Seed_engineCheckBig.rows P s L w products ⦃ r =>
      IsSix r (∑ i ∈ range L.count.val, weightP (elsSix w.val) i * rowP s L products i) ⦄ := by
  have big : L.form.products.val.length ≤ Usize.max := L.form.products.property
  unfold prime.Six.Insts.Seed_engineCheckBig.rows
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun n en => ?_
  have en : n.val = upto L.count.val 6 := en
  simp only [lift, bind_tc_ok]
  have flag : (UScalar.cast_fromBool .Usize products).val = if products then 1 else 0 := by
    rw [UScalar.cast_fromBool_val_eq]; cases products <;> rfl
  refine spec_bind (Usize.mul_spec (x := UScalar.cast_fromBool .Usize products) (y := L.form.products.len)
    (by rw [flag, vec_len_val]; split <;> omega)) fun k ek => ?_
  have ek : k.val = if products then L.form.products.val.length else 0 := by rw [ek, flag, vec_len_val]; split <;> omega
  have m2 := mul_upto_lt L.count.val (b := 6) (by omega)
  unfold check.primes.weighed check.primes.weighed_loop
  refine spec_bind defaultSix_spec fun z hz => ?_
  refine index_loop _ (fun j r => IsSix r (∑ g ∈ range j, along6 (rowP s L products) g * (elsSix w.val).getD g 0)) _ _ _ _ (by simp)
    (by simpa using hz) ?_ ?_
  · intro g it it' r hg e h
    simp only [check.primes.weighed_loop.body, e, bind_tc_ok, sum_range_succ]
    refine spec_bind (row_spec hf hw hu products g k (by omega) ek) fun a ha => spec_bind (slice_is (sixes_self hr) g (by omega)) fun b hb => ?_
    exact spec_bind (timesSix a b ha hb) fun p hp => spec_bind (plusSix r p h hp) fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
  · intro it it' r e h
    simp only [check.primes.weighed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have hc := le_mul_upto L.count.val (b := 6) (by omega)
    rw [sum_subset (range_subset_range.2 hc) (f := fun i => weightP (elsSix w.val) i * rowP s L products i)
      fun i _ hi => by rw [rowP_past hf hw hu products (by simpa using hi), mul_zero], Nat.mul_comm, SeedEngine.Proof.Check.sum_blocks, ← en]
    convert h using 2 with g _
    rw [along6, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.1 ha
    rw [weightP, show (g * 6 + a) / 6 = g by omega, show (g * 6 + a) % 6 = a by omega, Nat.mul_comm g]
    ring
end

end Refine.SeedEngine.Batch.Words.Primes
