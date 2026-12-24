import Refine.SeedEngine.Proof.Bundle.Field
import Refine.SeedEngine.Proof.Pads
/-! # The cover of a bundle of residues -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Finset Residue

theorem crews_lt {k : keys.Keys} (h : Keyed k) : k.crews.val.length ≤ 2 ^ 31 := h.crews
theorem order_spec (W : Words64) (n : Usize) (h : n.val ≤ 2 ^ 31) :
    bundle.cover_residues_loop0 ⟨0#usize, n⟩ (alloc.vec.Vec.new Usize) ⦃ r => nats r.val = List.range n.val ⦄ := by
  have M := Pads.size W
  unfold bundle.cover_residues_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = List.range k) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro i it it' v hi n e
    have l : v.val.length = i.val := by simpa using congrArg List.length e
    simp only [bundle.cover_residues_loop0.body, n, bind_tc_ok]
    step as ⟨v', e'⟩
    exact ⟨_, rfl, by rw [e', List.range_succ, ← e]; simp [nats]⟩
  · intro it it' v n e
    simp only [bundle.cover_residues_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e⟩

/-- The term of the key for covers with number b. -/
def padTerm (k : keys.Keys) (r : ℕ) (g : Common.Bytes) (n i b : ℕ) : Fq :=
  ((((coverDraw k r g n b).elim [] (·.1)).getD i 0 : ℕ) : Fq) *
    coverWord k.terms.n.val k.terms.slots.val pointQ slotQ (nats k.crews.val)[b]! k.me.val
/-- The sum holds the terms of the first c keys, and the pad is cleared. -/
def Summed (k : keys.Keys) (r : ℕ) (g : Common.Bytes) (start : List U32) (c : ℕ) (sum : Slice U32) (part : terms.Part) : Prop :=
  sum.val.length = start.length ∧ Red sum.val ∧ (∀ i < start.length, res sum.val[i]! = res start[i]! + ∑ b ∈ range c, padTerm k r g start.length i b) ∧
    ∃ v, part = .Values v ∧ v.val = List.replicate start.length 0#u32

theorem add_pad_spec {y : Fq} (sum : Slice U32) (v : alloc.vec.Vec U32) (a : U32) (ha : IsQ a y) (hs : Red sum.val) (hv : Red v.val)
    (hl : v.val.length = sum.val.length) :
    bundle.add_pad ⟨false⟩ sum (.Values v) a ⦃ s p => s.val.length = sum.val.length ∧ Red s.val ∧
      (∀ i : ℕ, res s.val[i]! = res sum.val[i]! + y * res v.val[i]!) ∧ ∃ u, p = .Values u ∧ u.val = List.replicate sum.val.length 0#u32 ⦄ := by
  simp only [bundle.add_pad]
  refine spec_bind (field_scaled_spec sum _ a ha hs (by simpa using hv) (by simp [hl])) fun s ⟨h1, h2, h3⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (core.slice.Slice.fill.spec _ _ _ ((spec_ok _).2 rfl)) fun z ⟨_, hz⟩ => ?_
  exact (spec_ok _).2 ⟨h1, h2, by simpa using h3, _, rfl, hl ▸ hz⟩

theorem group_spec (W : Words64) (k : keys.Keys) (r : ℕ) (g : Common.Bytes) {start : List U32} (hk : Keyed k)
    (hd : CoversDraw k r g start.length) (x : U32) (hx : IsQ x (pointQ k.me.val)) (these : Slice Usize) (c : ℕ)
    (ht : ∀ j < these.val.length, (these.val[j]!).val = c + j ∧ c + j < k.crews.val.length) (sum part p)
    (h0 : Summed k r g start c sum part)
    (hp : Holds p these.val.length (fun i => coverTape k (nats these.val)[i]! "seed-engine/cover-residues" r g) fun _ => 0) :
    bundle.cover_residues_loop1_loop0 ⟨0#usize, these.len⟩ k.crews false sum k.terms x part these p ⦃ s t q =>
      t = k.terms ∧ Summed k r g start (c + these.val.length) s q ⦄ := by
  unfold bundle.cover_residues_loop1_loop0
  refine index_loop _ (fun j (s : Slice U32 × terms.Part × pads.Pads) => Summed k r g start (c + j) s.1 s.2.1 ∧ ∃ next,
    (∀ l, j ≤ l → next l = 0) ∧ Holds s.2.2 these.val.length (fun i => coverTape k (nats these.val)[i]! "seed-engine/cover-residues" r g) next)
    _ _ _ _ (by simp) ⟨h0, _, fun _ _ => rfl, hp⟩ ?_ ?_
  · rintro j it it' ⟨s, _, p⟩ hj n ⟨⟨l1, r1, e1, v, rfl, hv⟩, next, hn, hp⟩
    have hj : j.val < these.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := ht _ hj
    obtain ⟨l, e, he, hl⟩ := hd _ t2
    have lv : v.val.length = start.length := by simp [hv]
    obtain ⟨ll, lq, -⟩ := manyBelowQ_facts hl
    simp only [bundle.cover_residues_loop1_loop0.body, n, bind_tc_ok]
    refine spec_bind (add_values_spec W j v true hp hj he (fun z hz => by rw [hv] at hz; rw [List.eq_of_mem_replicate hz]; decide)
      (by rw [hn _ le_rfl, lv, nats_get, t1]; exact hl)) ?_
    rintro ⟨p', _⟩ ⟨y, rfl, ey, hp'⟩
    have ey : nats y.val = l := by
      rw [ey, hv]
      refine List.ext_getElem (by simp [moved, ll]) fun i h1 h2 => ?_
      simp [moved, nats, Nat.mod_eq_of_lt (lq _ (List.getElem_mem h2))]
    have ly : y.val.length = start.length := by rw [← ll, ← ey, nats_length]
    refine spec_bind (slice_at_spec these j hj) ?_
    rintro _ rfl
    step as ⟨crew, hc⟩
    refine spec_bind (zeros_spec k.terms x k.terms.slots crew hk.valid hx) fun a ha => ?_
    refine spec_bind (add_pad_spec s y a ha r1 (fun z hz => lq _ (ey ▸ List.mem_map_of_mem hz)) (ly.trans l1.symm)) ?_
    rintro ⟨s', _⟩ ⟨l2, r2, e2, u, rfl, hu⟩
    refine (spec_ok _).2 ⟨_, rfl, ⟨l2.trans l1, r2, fun i hi => ?_, u, rfl, l1 ▸ hu⟩, _, fun l hl => ?_, hp'⟩
    · rw [e2, e1 i hi, ← add_assoc c, sum_range_succ, ← add_assoc, padTerm, hl, erase_eq_of_notMem (by simp), mul_comm, nats_get, ← t1,
        getElem!_pos k.crews.val _ (by omega), ← hc, show res y.val[i]! = (l[i]! : ℕ) by rw [res, ← nats_get, ey]]
      simp [coverWord, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    · rw [Function.update_of_ne (by omega), hn l (by omega)]
  · rintro it it' ⟨s, q, p⟩ n ⟨h, -⟩
    simp only [bundle.cover_residues_loop1_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h⟩

theorem cover_residues_spec (W : Words64) (k : keys.Keys) (r : Usize) (g : Array U8 64#usize) (sum : Slice U32) (hk : Keyed k)
    (hs : Red sum.val) (hp : sum.val.length < 2 ^ 40) (hd : CoversDraw k r.val (bytes g.val) sum.val.length) :
    bundle.cover_residues k r g ⟨false⟩ sum ⦃ o => o.val.length = sum.val.length ∧ Red o.val ∧ ∀ i < sum.val.length,
      res o.val[i]! = res sum.val[i]! + coverResidues k r.val (bytes g.val) sum.val.length i ⦄ := by
  have M := Pads.size W
  have L : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have big := crews_lt hk
  have me : k.me.val < 31 := hk.me.trans_le hk.valid.2.2.1
  have hq : 100 < q := by norm_num
  have cm := cast_word (j := k.me) (by omega)
  simp only [bundle.cover_residues, lift, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨x, ex⟩
  have hx : IsQ x (pointQ k.me.val) := isQ_of_val (n := k.me.val + 1) (by omega) (by omega)
  refine spec_bind (alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 sum.len rfl) fun v ⟨hv, _⟩ => ?_
  have hv : v.val = List.replicate sum.val.length 0#u32 := by simpa using hv
  refine spec_bind (order_spec W _ (by simpa using big)) fun order ho => ?_
  have lo : order.val.length = k.crews.val.length := by simpa using congrArg List.length ho
  step as ⟨n, hn⟩
  have hn : n.val = (k.crews.val.length + 3) / 4 := by rw [hn, L]; simp [lo]
  unfold bundle.cover_residues_loop1
  refine index_loop _ (fun j (s : Slice U32 × keys.Terms × terms.Part) => s.2.1 = k.terms ∧
    Summed k r.val (bytes g.val) sum.val (min (4 * j) k.crews.val.length) s.1 s.2.2) _ _ _ _ (by simp) ⟨rfl, rfl, hs, by simp, v, rfl, hv⟩ ?_ ?_
  · rintro j it it' ⟨s, _, part⟩ hj nx ⟨rfl, h⟩
    simp only [bundle.cover_residues_loop1.body, nx, bind_tc_ok, Bool.false_eq_true, if_false]
    step as ⟨a, ha⟩
    step as ⟨rest, e1, e2⟩
    refine spec_bind (Pₘ := fun t : Slice Usize => t.val = rest.val.take 4) ?_ fun these ht => ?_
    · split
      · exact (spec_ok _).2 (List.take_of_length_le (by scalar_tac)).symm
      · step as ⟨t, e3, e4⟩
        rw [e3, L]; simp [List.slice]
    have lt : these.val.length = min 4 (k.crews.val.length - 4 * j.val) := by rw [ht, e1]; simp [lo, ha, L]
    have at' : ∀ i < these.val.length, (these.val[i]!).val = 4 * j.val + i ∧ 4 * j.val + i < k.crews.val.length := fun i hi => by
      refine ⟨?_, by omega⟩
      have : these.val[i]! = order.val[4 * j.val + i]! := by rw [ht, e1, ha, L]; simp_lists
      rw [this, ← nats_get, ho]; simp_lists
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine spec_bind (pads_covers_spec W k _ these r c g (by omega) (by scalar_tac) (by decide +kernel) fun b hb => ?_) fun p hp => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      have := at' i hi
      rw [getElem!_pos these.val i hi] at this
      rw [hk.covers]; omega
    rw [show min (4 * j.val) k.crews.val.length = 4 * j.val by omega] at h
    refine spec_bind (group_spec W k _ _ hk hd x hx these _ at' s part p h hp) ?_
    rintro ⟨s', _, part'⟩ ⟨rfl, h'⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rwa [show min (4 * (j.val + 1)) k.crews.val.length = 4 * j.val + these.val.length by omega]
  · rintro it it' ⟨s, _, part⟩ nx ⟨-, h1, h2, h3, -⟩
    simp only [bundle.cover_residues_loop1.body, nx, bind_tc_ok]
    rw [show min (4 * n.val) k.crews.val.length = k.crews.val.length by omega] at h3
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3⟩

end Refine.SeedEngine.Batch.Proof
