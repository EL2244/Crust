import Refine.RimeEarned.Proof.Pieces.Check.Count
import Refine.RimeEarned.Proof.Pieces.Check.Gather
import Refine.RimeEarned.Proof.Pieces.Check.Pairs
import Refine.RimeEarned.Proof.Pieces.Check.Verdict
import Refine.RimeEarned.Proof.Samples
/-! # The hits of a part of the sample -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {s : check.Sampled} {ρ : Row} {xs : List (ℕ → ℤ)}
omit [rime_earned.Ext] in
theorem Tallied.congr {v f g} (h : Tallied ρ xs v f) (e : ∀ a < xs.length, ∀ z < ρ.counts.length, f a z = g a z) : Tallied ρ xs v g :=
  ⟨h.1, fun a ha ga z hz => (h.2 a ha ga z hz).trans (e a ha z hz)⟩
theorem block_spec (h : Laid s ρ xs xs.length) (block : Usize) (hb : block.val < (xs.length + 7) / 8) (pairs : Slice check.Pair) {ys}
    (hp : List.Forall₂ (IsDrawn ρ.m) pairs.val ys) (v : Slice U64) {f} (hv : Tallied ρ xs v.val f) (hf : ∀ a z, f a z + ys.length < 2 ^ 63) :
    check.Sampled.block s block pairs v
      ⦃ r => Tallied ρ xs r.val fun a z => f a z + if a / 8 = block.val then ys.countP (Over ρ (ρ.rounded xs[a]!) z) else 0 ⦄ := by
  have := usize_big
  have lx := h.rests.2
  have lt := h.two.1
  have hm := (reads h.row).sm; have em := (reads h.row).m
  have ll := hp.length_eq
  have ln : (Slice.len pairs).val = pairs.val.length := by simp
  unfold check.Sampled.block check.Sampled.block_loop0 check.Sampled.block_loop1
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 8#usize 0#i64) fun _ _ => rfl)
    exact e)) fun z ⟨z1, z2⟩ => ?_
  step as ⟨w, hw⟩
  rw [scored_eq h.row, bind_tc_ok]
  refine spec_bind (Pₘ := fun r : params.Row × alloc.vec.Vec check.Entry × alloc.vec.Vec (Array I64 8#usize) => r.1 = s.row ∧ r.2.1 = s.two ∧
    r.2.2.val.length = pairs.val.length ∧ ∀ a < pairs.val.length, ∀ k < 8, cell r.2.2.val a k ≡ ∑ l ∈ range 5, ∑ n ∈ range ρ.m,
      mixed (tableAt s block.val l) pairs.val[a]! ((pairs.val[a]!).sets.val[ρ.m * l + n]!).val k ^ 2 [ZMOD 2 ^ 64]) ?_ ?_
  · refine index_loop _ (fun j (u : alloc.vec.Vec check.Entry × alloc.vec.Vec (Array I64 8#usize)) => u.1 = s.two ∧
      u.2.val.length = pairs.val.length ∧ ∀ a < pairs.val.length, ∀ k < 8, cell u.2.val a k ≡ ∑ l ∈ range j, ∑ n ∈ range ρ.m,
        mixed (tableAt s block.val l) pairs.val[a]! ((pairs.val[a]!).sets.val[ρ.m * l + n]!).val k ^ 2 [ZMOD 2 ^ 64]) _ _ _ _ (by simp)
      ⟨rfl, by rw [hw, z1]; simp, fun a ha k hk => by
        dsimp only
        rw [hw, cell, z1, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using ha), Option.getD_some,
          lane_zero _ rfl hk]; simp⟩ ?_ ?_
    · rintro l it it' ⟨_, u⟩ hl e ⟨rfl, u1, u2⟩
      dsimp only at u1 u2
      have hl : l.val < 5 := hl
      unfold check.Sampled.block_loop0.body
      simp only [e, bind_tc_ok, scored_eq h.row, lift, alloc.vec.Vec.deref_mut]
      step as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨q, hq⟩
      step as ⟨q', hq'⟩
      step as ⟨t, e1, e2⟩
      have et : t.val = tableAt s block.val l.val := by rw [e1, hq', hq, h1, hi]; rfl
      refine spec_bind (add_row_spec t (e2.trans (by omega)) pairs s.row.m l (by omega) hl u.slice u1) fun o ⟨o1, o2⟩ =>
        (spec_ok _).2 ⟨_, rfl, rfl, o1, fun a ha k hk => ?_⟩
      rw [sum_range_succ, ← et, ← em]
      exact (o2 a ha k hk).trans (.add_right _ (em ▸ u2 a ha k hk))
    · rintro it it' ⟨_, u⟩ e hu
      unfold check.Sampled.block_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hu⟩
  · rintro ⟨_, _, u⟩ ⟨rfl, rfl, u1, u2⟩
    dsimp only at u1 u2
    refine index_loop _ (fun j (y : Slice U64 × alloc.vec.Vec (Array I64 8#usize)) => y.2 = u ∧ Tallied ρ xs y.1.val fun a z => f a z +
      if a / 8 = block.val then (ys.take j).countP (Over ρ (ρ.rounded xs[a]!) z) else 0) _ _ _ _ (by simp) ⟨rfl, by simpa using hv⟩ ?_ ?_
    · rintro j it it' ⟨y, u'⟩ hj e ⟨rfl, hy⟩
      rw [ln] at hj
      unfold check.Sampled.block_loop1.body
      simp only [e, bind_tc_ok]
      refine spec_bind (sget pairs j hj) fun p ep => spec_bind (vget u' j (u1 ▸ hj)) fun t et => ?_
      have d : IsDrawn ρ.m p (ys[j.val]'(ll ▸ hj)) := by rw [ep, getElem!_pos pairs.val j.val hj]; exact hp.get hj (ll ▸ hj)
      refine spec_bind (count_spec h block hb d t (fun k hk => by rw [et, ep]; exact u2 _ hj k hk) y hy fun a z => ?_) fun r hr =>
        (spec_ok _).2 ⟨_, rfl, rfl, hr.congr fun a _ z _ => ?_⟩
      · have := hf a z
        have : (ys.take j.val).countP (Over ρ (ρ.rounded xs[a]!) z) ≤ ys.length := List.countP_le_length.trans (by simp)
        split_ifs <;> omega
      · rw [List.take_add_one, List.getElem?_eq_getElem (ll ▸ hj), List.countP_append, Option.toList_some, List.countP_singleton]
        by_cases c : a / 8 = block.val <;> simp [c, add_assoc]
    · rintro it it' ⟨y, u'⟩ e ⟨-, hy⟩
      unfold check.Sampled.block_loop1.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hy⟩
theorem raise_all_spec (v : Slice U64) (c : U64) : check.raise_all v c ⦃ r => r.val.length = v.val.length ∧
    ∀ p < v.val.length, (v.val[p]!).val + c.val < 2 ^ 64 → (r.val[p]!).val = (v.val[p]!).val + c.val ⦄ := by
  unfold check.raise_all check.raise_all_loop
  refine spec_mono (Basics.fill_list (·.val) _ (fun p (u : U64) => (v.val[p]!).val + c.val < 2 ^ 64 → u.val = (v.val[p]!).val + c.val) _ _ v
    (by simp) (by simp) ?_ ?_) fun r ⟨h1, h2, _⟩ => ⟨h1, fun p hp => h2 p (by simp) (by simpa using hp)⟩
  · intro i it it' y _ hi e ly _ h2
    unfold check.raise_all_loop.body
    simp only [e, bind_tc_ok, lift]
    have hi : i.val < v.val.length := by simpa using hi
    refine spec_bind (sget y i (by omega)) fun u hu => ?_
    step as ⟨y', hy'⟩
    refine ⟨_, core.num.U64.wrapping_add u c, fun k => ?_, by simp [hy'], rfl⟩
    rw [core.num.U64.wrapping_add_val_eq, size64, hu, h2 _ (.inr le_rfl)]; omega
  · intro it it' y e; simp [check.raise_all_loop.body, e]
theorem take_spec (h : Laid s ρ xs xs.length) (found : Slice samples.Sample) {ys} (y0 : List.Forall₂ (IsSample ρ) found.val ys)
    (short : U64) (hn : ys.length + short.val ≤ 64) (v : Slice U64) {f} (hv : Tallied ρ xs v.val f) (hf : ∀ a z, f a z < 2 ^ 62) :
    check.Sampled.take s found short v
      ⦃ r => Tallied ρ xs r.val fun a z => f a z + (short.val + ys.countP (Over ρ (ρ.rounded xs[a]!) z)) ⦄ := by
  unfold check.Sampled.take check.Sampled.take_loop
  refine spec_bind (pairs_of_spec (reads h.row).k (reads h.row).nP found y0) fun pairs y1 => ?_
  refine spec_bind (raise_all_spec v short) fun w ⟨w1, w2⟩ => spec_bind (div_ceil_spec _ _ (by rw [lanes]; simp)) fun G hG => ?_
  have hG : G.val = (xs.length + 7) / 8 := by rw [hG, lanes, h.rests.1]; rfl
  refine index_loop _ (fun j (y : Slice U64) => Tallied ρ xs y.val fun a z => f a z + short.val +
    if a / 8 < j then ys.countP (Over ρ (ρ.rounded xs[a]!) z) else 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨w1.trans hv.1, fun a ha ga z hz => ?_⟩
    have l : ρ.counts.length * a + z < v.val.length := by
      rw [hv.1, Nat.mul_assoc]; exact place_lt hz (by omega)
    have := hf a z
    rw [w2 _ l (by rw [hv.2 a ha ga z hz]; omega), hv.2 a ha ga z hz]; simp
  · intro j it it' y hj e hy
    unfold check.Sampled.take_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (block_spec (s := s) h j (by omega) _ (by rw [deref_val]; exact y1) y hy fun a z => ?_) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, hr.congr fun a _ z _ => ?_⟩
    · have := hf a z
      have : ys.countP (Over ρ (ρ.rounded xs[a]!) z) ≤ ys.length := List.countP_le_length
      split_ifs <;> omega
    · split_ifs <;> omega
  · intro it it' y e hy
    unfold check.Sampled.take_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy.congr fun a ha z _ => ?_⟩
    rw [if_pos (by omega), add_assoc]
/-- The hits of each rest among the samples from a on and below e. -/
abbrev tally (φ : Fns) (s : check.Sampled) (ρ : Row) (xs : List (ℕ → ℤ)) (a e b : ℕ) : ℕ → ℕ :=
  hits φ ρ (ρ.rounded xs[b]!) (bytes s.key.val) (bytes s.label.val) a e
theorem batch_spec (C : Computes φ) (h : Laid s ρ xs xs.length) {t} (ht : spectrum.Tables.new = ok t) (first : U64) (count : Usize) {a : ℕ}
    (ha : a ≤ first.val) (hc : count.val ≤ 64 - first.val % 64 ∧ first.val + count.val ≤ ρ.nc) (v : Slice U64)
    (hv : Tallied ρ xs v.val (tally φ s ρ xs a first.val)) :
    check.Sampled.batch s t first count v ⦃ r => Tallied ρ xs r.val (tally φ s ρ xs a (first.val + count.val)) ⦄ := by
  have nc := (reads h.row).snc
  have em := (reads h.row).m
  have hm := (reads h.row).sm
  unfold check.Sampled.batch
  refine spec_bind (samples_spec C h.row.base.first ht s.key s.label first count hc.1) fun ⟨found, short⟩ ⟨ys, y1, y2, y3⟩ => ?_
  refine spec_mono (take_spec h _ (by rw [deref_val]; exact y1) short (by omega) v hv fun _ _ => hits_le.trans_lt (by omega))
    fun r hr => hr.congr fun b _ z _ => ?_
  rw [tally, tally, hits_add ha, ← y3]
  refine congrArg (HAdd.hAdd _) (congrArg card (Finset.ext fun k => ?_))
  rw [mem_filter, mem_filter]; rfl
theorem part_spec (C : Computes φ) (h : Laid s ρ xs xs.length) {t} (ht : spectrum.Tables.new = ok t) (a e : U64)
    (hae : a.val ≤ e.val ∧ e.val ≤ ρ.nc) : check.Sampled.part s t a e ⦃ r => r.label = s.label ∧ r.from = a ∧ r.to = e ∧
      Tallied ρ xs r.hits.val (tally φ s ρ xs a.val e.val) ⦄ := by
  have nc := (reads h.row).snc
  have := usize_big
  have lx := h.rests.2
  have n24 := (rows_steps ρ h.row.1).2
  have ln : (alloc.vec.Vec.len s.row.counts).val = ρ.counts.length := by rw [← (reads h.row).counts]; simp
  unfold check.Sampled.part
  rw [lanes]
  step as ⟨i1, h1⟩
  refine spec_bind (div_ceil_spec _ _ (by simp)) fun G hG => ?_
  have hG : G.val = (xs.length + 7) / 8 := by rw [hG, h.rests.1]; rfl
  have m : i1.val * G.val ≤ 200 * 16 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨room, hroom⟩
  rw [h1, ln, hG] at hroom
  step as ⟨v, hv, _⟩
  step as ⟨w, hw⟩
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 => Tallied ρ xs r.val (tally φ s ρ xs a.val e.val)) ?_
    fun r hr => (spec_ok _).2 ⟨rfl, rfl, rfl, hr⟩
  unfold check.Sampled.part_loop
  refine loop.spec_decr_nat (fun y : alloc.vec.Vec U64 × U64 => e.val - y.2.val) (fun y => a.val ≤ y.2.val ∧ y.2.val ≤ e.val ∧
    Tallied ρ xs y.1.val (tally φ s ρ xs a.val y.2.val)) _ _ _ ?_ ⟨le_rfl, hae.1, ?_⟩
  · rintro ⟨y, p⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold check.Sampled.part_loop.body
    dsimp only
    split
    · next c =>
      have c : p.val < e.val := c
      refine spec_bind (batch_len_spec p e h2) fun n hn => ?_
      have c1 : (UScalar.cast .Usize n).val = n.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with q | q <;> simp [q] <;> omega)
      simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
      refine spec_bind (batch_spec (s := s) C h ht p _ h1 (by omega) y.slice h3) fun r hr => ?_
      step as ⟨p', hp'⟩
      exact ⟨by omega, by omega, by rw [hp', ← c1]; exact hr, by omega⟩
    · next c =>
      have c : ¬ p.val < e.val := c
      exact (spec_ok _).2 (by rwa [show e.val = p.val by omega])
  · refine ⟨by simp [hw, hv, hroom], fun b hb _ z hz => ?_⟩
    rw [hw, hv, hroom, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by rw [Nat.mul_assoc]; exact place_lt hz (by omega))]
    exact hits_self.symm
end Refine.RimeEarned.Pieces.Check
