import Refine.RimeEarned.Proof.FixedSet.Check.Energy
import Refine.RimeEarned.Proof.Samples
/-! # The hits of a part of the sample, and line 7 -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {s : check.Sampled} {ρ : Row} {X : ℕ → ℤ}
theorem rows_levels : ∀ ρ ∈ rows, ρ.lv + ρ.counts.length * ρ.dl < 2 ^ 62 ∧ ∀ c ∈ ρ.counts, c < 2 ^ 62 := by decide +kernel
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem top_bit (x y : U64) (hx : x.val < 2 ^ 63) (hy : y.val < 2 ^ 63) :
    (core.num.U64.wrapping_sub x y).val >>> 63 = if x.val < y.val then 1 else 0 := Scalar.top_of_sub (k := 63) rfl hx hy
theorem raise_spec (h : IsRow s.row ρ) (x : U64) (hx : x.val ≤ 2 ^ 62) (v : Slice U64) {f : ℕ → ℕ} (hv : NatsAre ρ.counts.length v.val f)
    (hf : ∀ z, f z < 2 ^ 63) : check.Sampled.raise s x v
    ⦃ r => NatsAre ρ.counts.length r.val fun z => f z + if ρ.lv + z * ρ.dl < x.val then 1 else 0 ⦄ := by
  obtain ⟨hl, hv⟩ := nats_get.1 hv
  have b := (rows_levels ρ h.1).1
  have ln : (Slice.len v).val = ρ.counts.length := by rw [← hl]; simp
  unfold check.Sampled.raise check.Sampled.raise_loop
  refine index_loop _ (fun k (y : Slice U64 × U64) => y.1.val.length = ρ.counts.length ∧ y.2.val = ρ.lv + k * ρ.dl ∧
    ∀ z < ρ.counts.length, (y.1.val[z]!).val = f z + if z < k ∧ ρ.lv + z * ρ.dl < x.val then 1 else 0) _ _ _ _ (by simp)
    ⟨hl, by simp [h.lv], fun z hz => by dsimp only; rw [hv z hz, if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro i it it' ⟨y, lv⟩ hi e ⟨h1, h2, h3⟩
    rw [ln] at hi
    dsimp only at h1 h2 h3
    have m : (i.val + 1) * ρ.dl ≤ ρ.counts.length * ρ.dl := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at m
    unfold check.Sampled.raise_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget y i (by omega)) fun u hu => ?_
    step as ⟨w, hw⟩
    rw [top_bit _ _ (by omega) (by omega), h2] at hw
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hy', h1], ?_, fun z hz => ?_⟩
    · dsimp only; rw [core.num.U64.wrapping_add_val_eq, size64, h2, h.dl, Nat.succ_mul]; omega
    · dsimp only
      rw [hy', Slice.set_val_eq, lset _ _ _ _ (by omega)]
      by_cases q : z = i.val
      · have := hf z
        rw [if_pos q, core.num.U64.wrapping_add_val_eq, size64, hu, h3 _ hi, hw, ← q, if_neg (by omega)]
        simp only [Nat.lt_succ_self, q, true_and] at this ⊢
        split_ifs <;> omega
      · rw [if_neg q, h3 z hz]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨y, lv⟩ e ⟨h1, -, h3⟩
    unfold check.Sampled.raise_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, nats_get.2 ⟨h1, fun z hz => ?_⟩⟩
    rw [h3 z hz, ln]; simp only [hz, true_and]
theorem lift_spec (short : U64) (v : Slice U64) {n : ℕ} {f : ℕ → ℕ} (hv : NatsAre n v.val f) (hf : ∀ z, f z + short.val < 2 ^ 63) :
    check.Sampled.take_loop0 ⟨0#usize, Slice.len v⟩ short v ⦃ r => NatsAre n r.val fun z => f z + short.val ⦄ := by
  obtain ⟨hl, hv⟩ := nats_get.1 hv
  have ln : (Slice.len v).val = n := by rw [← hl]; simp
  unfold check.Sampled.take_loop0
  refine index_loop _ (fun k (y : Slice U64) => y.val.length = n ∧ ∀ z < n, (y.val[z]!).val = f z + if z < k then short.val else 0) _ _ _ _
    (by simp) ⟨hl, fun z hz => by rw [hv z hz, if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro i it it' y hi e ⟨h1, h3⟩
    rw [ln] at hi
    unfold check.Sampled.take_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (sget y i (by omega)) fun u hu => ?_
    step as ⟨y', hy'⟩
    refine ⟨_, rfl, by simp [hy', h1], fun z hz => ?_⟩
    rw [hy', Slice.set_val_eq, lset _ _ _ _ (by omega)]
    by_cases q : z = i.val
    · have := hf z
      rw [if_pos q, core.num.U64.wrapping_add_val_eq, size64, hu, h3 _ hi, ← q, if_neg (by omega), if_pos (by omega)]
      omega
    · rw [if_neg q, h3 z hz]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' y e ⟨h1, h3⟩
    unfold check.Sampled.take_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, nats_get.2 ⟨h1, fun z hz => ?_⟩⟩
    rw [h3 z hz, ln, if_pos hz]
/-- The pair y hits level z. -/
def Over (ρ : Row) (X : ℕ → ℤ) (z : ℕ) (y : R × List ℕ) : Prop := 2 ^ 36 * (ρ.lv + z * ρ.dl : ℤ) < ρ.energy (times y.1 X) y.2
theorem take_spec (h : Kept s ρ X) (found : Slice samples.Sample) {ys} (hy : List.Forall₂ (IsSample ρ) found.val ys) (short : U64)
    (v : Slice U64) {f : ℕ → ℕ} (hv : NatsAre ρ.counts.length v.val f) (hf : ∀ z, f z + short.val + ys.length < 2 ^ 63) :
    check.Sampled.take s found short v ⦃ r => NatsAre ρ.counts.length r.val fun z => f z + (short.val + ys.countP (Over ρ X z ·)) ⦄ := by
  have ll := hy.length_eq
  unfold check.Sampled.take check.Sampled.take_loop1
  refine spec_bind (lift_spec short v hv fun z => by have := hf z; omega) fun w hw => ?_
  refine index_loop _ (fun k (y : Slice U64) => NatsAre ρ.counts.length y.val fun z => f z + (short.val + (ys.take k).countP (Over ρ X z ·)))
    _ _ _ _ (by simp) (by simpa using hw) ?_ ?_
  · intro i it it' y hi e h1
    have hi : i.val < found.val.length := by simpa using hi
    unfold check.Sampled.take_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    have hs : IsSample ρ u ys[i.val] := hu ▸ hy.get hi (ll ▸ hi)
    refine spec_bind (level_spec h hs) fun lv ⟨l1, l2⟩ => spec_bind (raise_spec h.row lv l1 y h1 fun z => ?_) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, nats_get.2 ⟨(nats_get.1 hr).1, fun z hz => ?_⟩⟩
    · have := hf z
      have := (List.countP_le_length (p := (Over ρ X z ·)) (l := ys.take i.val)).trans (List.length_take_le' _ _)
      omega
    · rw [(nats_get.1 hr).2 z hz, List.take_add_one, List.getElem?_eq_getElem (ll ▸ hi), List.countP_append, Option.toList_some,
        List.countP_singleton, add_assoc, add_assoc]
      congr 3
      refine if_congr ?_ rfl rfl
      rw [l2, decide_eq_true_iff, Over]; push_cast; rfl
  · intro it it' y e h1
    unfold check.Sampled.take_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h1⟩
theorem batch_spec (C : Computes φ) (h : Kept s ρ X) {t} (ht : spectrum.Tables.new = ok t) (first : U64) (count : Usize) {a : ℕ}
    (ha : a ≤ first.val) (hc : count.val ≤ 64 - first.val % 64 ∧ first.val + count.val ≤ ρ.nc) (v : Slice U64)
    (hv : NatsAre ρ.counts.length v.val (hits φ ρ X (bytes s.key.val) (bytes s.label.val) a first.val)) :
    check.Sampled.batch s t first count v ⦃ r => NatsAre ρ.counts.length r.val
      (hits φ ρ X (bytes s.key.val) (bytes s.label.val) a (first.val + count.val)) ⦄ := by
  have nc := h.row.sizes.nc
  unfold check.Sampled.batch
  refine spec_bind (samples_spec C h.row ht s.key s.label first count hc.1) fun ⟨found, short⟩ ⟨ys, y1, y2, y3⟩ => ?_
  refine spec_mono (take_spec h found.deref (by rwa [deref_val]) short v hv fun z => ?_) fun r hr =>
    nats_get.2 ⟨(nats_get.1 hr).1, fun z hz => ?_⟩
  · have := hits_le (φ := φ) (ρ := ρ) (X := X) (key := bytes s.key.val) (label := bytes s.label.val) (a := a) (e := first.val) (z := z)
    omega
  · rw [(nats_get.1 hr).2 z hz, hits_add ha, ← y3]
    exact congrArg _ (congrArg card (filter_congr fun _ _ => Iff.rfl))
theorem part_spec (C : Computes φ) (h : Kept s ρ X) {t} (ht : spectrum.Tables.new = ok t) (a e : U64) (hae : a.val ≤ e.val ∧ e.val ≤ ρ.nc) :
    check.Sampled.part s t a e ⦃ r => r.label = s.label ∧ r.from = a ∧ r.to = e ∧
      NatsAre ρ.counts.length r.hits.val (hits φ ρ X (bytes s.key.val) (bytes s.label.val) a.val e.val) ⦄ := by
  have nc := h.row.sizes.nc
  have := usize_big
  have ln : (alloc.vec.Vec.len s.row.counts).val = ρ.counts.length := by rw [← h.row.counts]; simp
  unfold check.Sampled.part
  step as ⟨v, hv, _⟩
  step as ⟨w, hw⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => NatsAre ρ.counts.length r.val
    (hits φ ρ X (bytes s.key.val) (bytes s.label.val) a.val e.val)) ?_ fun r hr => (spec_ok _).2 ⟨rfl, rfl, rfl, hr⟩
  unfold check.Sampled.part_loop
  refine loop.spec_decr_nat (fun y : alloc.vec.Vec U64 × U64 => e.val - y.2.val) (fun y => a.val ≤ y.2.val ∧ y.2.val ≤ e.val ∧
    NatsAre ρ.counts.length y.1.val (hits φ ρ X (bytes s.key.val) (bytes s.label.val) a.val y.2.val)) _ _ _ ?_ ⟨le_rfl, hae.1, ?_⟩
  · rintro ⟨y, p⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold check.Sampled.part_loop.body
    dsimp only
    split
    · next c =>
      have c : p.val < e.val := c
      refine spec_bind (batch_len_spec p e c.le) fun n hn => ?_
      have hn : 0 < n.val ∧ n.val ≤ 64 - p.val % 64 ∧ p.val + n.val ≤ e.val := by omega
      have c1 : (UScalar.cast .Usize n).val = n.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with q | q <;> simp [q] <;> omega)
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      refine spec_bind (batch_spec (s := s) C h ht p _ h1 (by omega) y.slice h3) fun r hr => ?_
      step as ⟨p', hp'⟩
      exact ⟨by omega, by omega, by rw [hp', ← c1]; exact hr, by omega⟩
    · next c =>
      have c : ¬ p.val < e.val := c
      exact (spec_ok _).2 (by rwa [show e.val = p.val by omega])
  · refine nats_get.2 ⟨by simp [hw, hv, ln], fun z hz => ?_⟩
    dsimp only
    rw [hw, hv, ln, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hz]; rw [hits, Finset.Ico_self, filter_empty]; rfl

theorem passes_spec' {x : params.Row} (h : IsRow x ρ) (v : Slice check.Tally) {l : List Tally}
    (hv : List.Forall₂ (fun u t => NatsAre ρ.counts.length u.hits.val t.hits ∧ ∀ z, t.hits z ≤ t.stop - t.start) v.val l)
    (hs : (l.map fun t => t.stop - t.start).sum ≤ ρ.nc) :
    check.passes x v ⦃ r => (r = true ↔ ∀ z < ρ.counts.length, (l.map (·.hits z)).sum ≤ ρ.counts[z]!) ⦄ := by
  have nc := h.sizes.nc
  have lc : x.counts.val.length = ρ.counts.length := by rw [← h.counts]; simp
  have ln : (alloc.vec.Vec.len x.counts).val = ρ.counts.length := by rw [← lc]; simp
  have ll := hv.length_eq
  have each (i) (hi : i < l.length) := hv.get (ll ▸ hi : i < v.val.length) hi
  have top (z k) : ((l.take k).map (·.hits z)).sum ≤ ρ.nc :=
    ((((List.take_sublist k l).map _).sum_le_sum (by simp)).trans (List.sum_le_sum fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact (each i hi).2 z)).trans hs
  unfold check.passes check.passes_loop0
  refine spec_bind (zero_loop _ (fun z => (l.map (·.hits z)).sum ≤ ρ.counts[z]!) _ _ ?_ ?_) fun o ho => ?_
  · intro z it it' y hz e
    rw [ln] at hz
    unfold check.passes_loop0.body check.passes_loop0_loop0
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (Pₘ := fun r : U64 => r.val = (l.map (·.hits z.val)).sum) ?_ fun sum hsum => ?_
    · refine index_loop _ (fun k (r : U64) => r.val = ((l.take k).map (·.hits z.val)).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' r hi e hr
        have hi : i.val < l.length := by rw [← ll]; simpa using hi
        unfold check.passes_loop0_loop0.body
        simp only [e, bind_tc_ok, lift]
        obtain ⟨p1, p2⟩ := nats_get.1 (each _ hi).1
        step as ⟨u, hu⟩
        refine spec_bind (vget u.hits z (by rw [hu]; exact p1 ▸ hz)) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
        have ew : w.val = l[i.val].hits z.val := by rw [hw, hu]; exact p2 _ hz
        have := top z.val (i.val + 1)
        rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append, List.sum_append] at this ⊢
        simp only [Option.toList_some, List.map_singleton, List.sum_singleton] at this ⊢
        rw [core.num.U64.wrapping_add_val_eq, size64, hr, ew]; omega
      · intro it it' r e hr
        unfold check.passes_loop0_loop0.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at hr⟩
    · refine spec_bind (vget x.counts z (by omega)) fun c hc => ?_
      have ec : c.val = ρ.counts[z.val]! := by
        rw [hc, ← h.counts, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp; omega)]; simp [nats]
      have bc : c.val < 2 ^ 62 := by
        rw [ec, getElem!_pos ρ.counts _ hz]; exact (rows_levels ρ h.1).2 _ (List.getElem_mem _)
      have := top z.val l.length
      rw [List.take_length, ← hsum] at this
      step as ⟨w, hw⟩
      rw [top_bit _ _ (by omega) (by omega)] at hw
      refine ⟨_, rfl, ?_⟩
      rw [or_zero, hw, ← hsum, ← ec]
      exact and_congr_right fun _ => by
        by_cases q : c.val < sum.val
        · rw [if_pos q]; exact iff_of_false one_ne_zero (not_le.2 q)
        · rw [if_neg q]; exact iff_of_true rfl (not_lt.1 q)
  · intro it it' x e; simp [check.passes_loop0.body, e]
  · step as ⟨z, hz⟩
    rw [decide_eq_true_iff, UScalar.eq_equiv, hz, show (0#u64).val = 0 from rfl, ho, ln]; simp
end Refine.RimeEarned.FixedSet.Check
