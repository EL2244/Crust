import Refine.SeedEngine.Proof.Relay.Parts
import Refine.SeedEngine.Proof.Relay.Place
/-! # The coordinator: the loops after the places -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}
variable (W : Words64)
include W

/-- The bytes after the places, and all ranks. -/
theorem tails_spec (m : Messages) (x : relay.Round) (t : Usize) {A : ℕ → ℕ} (ht : t.val ≤ 32) (hm : m.val.length = t.val)
    (la : x.at.val.length = t.val) (ha : ∀ j < t.val, (x.at.val[j]!).val = A j ∧ A j ≤ (owned m.val)[j]!.length) :
    relay.Relay.places_loop2 ⟨0#usize, t⟩ m x.at (alloc.vec.Vec.with_capacity _ t) (alloc.vec.Vec.with_capacity _ t) ⦃ u v =>
      owned u.val = (List.range t.val).map (fun j => (owned m.val)[j]!.drop (A j)) ∧ nats v.val = List.range t.val ⦄ := by
  have M := umax W
  unfold relay.Relay.places_loop2
  refine index_loop _ (fun k (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec Usize) =>
    owned s.1.val = (List.range k).map (fun j => (owned m.val)[j]!.drop (A j)) ∧ nats s.2.val = List.range k) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨u, v⟩ hj e ⟨g1, g2⟩
    dsimp only at g1 g2
    obtain ⟨a1, a2⟩ := ha _ hj
    have lu : u.val.length = j.val := by simpa using congrArg List.length g1
    have lv : v.val.length = j.val := by simpa using congrArg List.length g2
    rw [owned_at (hm ▸ hj), bytes_length] at a2
    simp only [relay.Relay.places_loop2.body, e, bind_tc_ok]
    step as ⟨b, hb⟩
    step with cell_spec x.at j (by omega) as ⟨i, hi⟩
    have ei : i.val = A j.val := by rw [hi, a1]
    subst hb
    step as ⟨s, s1, s2⟩
    step as ⟨c, hc⟩
    step as ⟨u', hu'⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [hu', owned, List.map_append, List.range_succ, List.map_singleton] at g1 ⊢
      rw [g1, ← owned, owned_at (hm ▸ hj), ← ei, ← bytes_drop, ← s1, hc]
    · rw [hv', List.range_succ, ← g2]; simp [nats]
  · rintro it it' ⟨u, v⟩ e g
    simp only [relay.Relay.places_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The sponges of the parts. -/
theorem sponges_spec (n r : Usize) (g : Array U8 64#usize) (hn : n.val ≤ 32) :
    relay.Relay.places_loop0 ⟨0#usize, n⟩ g r (alloc.vec.Vec.new _) ⦃ v => v.val.length = n.val ∧
      ∀ k (hk : k < v.val.length), InPart v.val[k] r.val (bytes g.val) k [] ⦄ := by
  have M := umax W
  unfold relay.Relay.places_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec mldsa.keccak.Xof) => v.val.length = k ∧
    ∀ j (hj : j < v.val.length), InPart v.val[j] r.val (bytes g.val) j []) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨g1, g2⟩
    have hi : i.val < n.val := by simpa using hi
    simp only [relay.Relay.places_loop0.body, e, bind_tc_ok]
    step with partStarts_spec r g i as ⟨x, hx⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hu, g1], fun j hj => ?_⟩
    by_cases c : j < v.val.length
    · simpa [hu, List.getElem_append_left c] using g2 j c
    · obtain rfl : j = v.val.length := by simp [hu] at hj; omega
      simpa [hu, g1] using hx
  · rintro it it' v e g
    simp only [relay.Relay.places_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
/-- A hash goes to the targets that do not see the part. -/
theorem hash_out_spec (c : relay.Relay) (u : alloc.vec.Vec U32) (v : alloc.vec.Vec (alloc.vec.Vec U8)) (i t : Usize) (d : Array U8 64#usize)
    {R : ℕ → Bytes} (ht : nats c.targets.val = allTargets P) (lt : t.val = (allTargets P).length) (hi : i.val < u.val.length)
    (hR : owned v.val = (ranks P).map R) (hb : ∀ w ∈ ranks P, (R w).length < 2 ^ 62) :
    relay.Relay.places_loop1_loop0 ⟨0#usize, t⟩ c u v i d ⦃ c' v' => c' = c ∧ owned v'.val = (ranks P).map fun w =>
      R w ++ if (nats u.val)[i.val]!.testBit (holder P w) then bytes d.val else [] ⦄ := by
  unfold relay.Relay.places_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8)) => owned x.val = (ranks P).map fun w => R w ++
    if w < k ∧ (nats u.val)[i.val]!.testBit (holder P w) then bytes d.val else []) _ _ _ _ (by simp) (by simpa using hR) ?_ ?_
  · rintro w it it' x hw e I
    have hw : w.val < c.targets.val.length := by rw [← nats_length, ht, ← lt]; simpa using hw
    have hw' : w.val < (allTargets P).length := by rwa [← ht, nats_length]
    obtain ⟨t1, t2⟩ := target_at ht hw
    simp only [relay.Relay.places_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    have j32 : j.val < 32 := hj ▸ t2
    step as ⟨b, hb'⟩
    step as ⟨o, ho⟩
    have bit := bit_one hb' (by rw [ho])
    have ea : (nats u.val)[i.val]! = a.val := by rw [getElem!_pos _ _ (by simpa using hi)]; simp [nats, ha]
    have ej : holder P w.val = j.val := by rw [← t1, hj]
    split
    · rename_i c1
      have c1 : a.val.testBit j.val := by
        have : o.val = 1 := by rw [c1]; rfl
        cases q : a.val.testBit j.val <;> simp_all
      simp only [lift, bind_tc_ok]
      have M := umax W
      have lx : w.val < x.val.length := by
        have := congrArg List.length I
        rw [owned_length, List.length_map, ranks_length] at this; omega
      step as ⟨y, back, y1, y2⟩
      have ey : bytes y.val = R w.val := by
        have := map_at _ I w.val lx
        simpa [y1] using this
      have ly := hb _ (in_ranks.2 hw')
      rw [← ey, bytes_length] at ly
      step with extend_spec y d.to_slice (by simp; omega) as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_⟩
      have : owned (x.val.set w.val y') = (owned x.val).set w.val (bytes y'.val) := by simp [owned, List.map_set]
      simp only [y2, alloc.vec.Vec.set_val_eq]
      rw [this, I, hy', bytes_append, ey]
      refine List.ext_getElem (by simp) fun z z1 z2 => ?_
      simp only [ranks, List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases q : w.val = z
      · subst q; simp [ea, ej, c1]
      · simp only [if_neg q, show z < w.val + 1 ↔ z < w.val by omega]
    · rename_i c1
      have c1 : ¬ a.val.testBit j.val := fun q => c1 (UScalar.eq_of_val_eq (by rw [bit, q]; rfl))
      refine (spec_ok _).2 ⟨_, rfl, I.trans (List.map_congr_left fun z _ => ?_)⟩
      by_cases q : z = w.val
      · subst q; simp [ea, ej, c1]
      · simp only [show z < w.val + 1 ↔ z < w.val by omega]
  · rintro it it' x e I
    simp only [relay.Relay.places_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, I.trans (List.map_congr_left fun z hz => ?_)⟩
    simp [lt, in_ranks.1 hz]
/-- The hashes enter the chain and the replies. -/
theorem hashes_spec (c : relay.Relay) (u : alloc.vec.Vec U32) (t : Usize) (x : mldsa.keccak.Xof) (v : alloc.vec.Vec (alloc.vec.Vec U8))
    (s : alloc.vec.Vec mldsa.keccak.Xof) {L : List mldsa.keccak.Xof} {r : ℕ} {g e : Bytes} {B : ℕ → Bytes} {R : ℕ → Bytes}
    (ht : nats c.targets.val = allTargets P) (lt : t.val = (allTargets P).length) (hu : u.val.length ≤ 32) (hs : s.val = L.reverse)
    (hl : L.length = u.val.length) (hL : ∀ k (hk : k < L.length), InPart L[k] r g k (B k)) (hx : Chains x r g e)
    (hR : owned v.val = (ranks P).map R) (hb : ∀ w ∈ ranks P, (R w).length < 2 ^ 60) :
    relay.Relay.places_loop1 ⟨0#usize, u.len⟩ c t u x v s ⦃ c' x' v' => c' = c ∧
      Chains x' r g (e ++ ((List.range u.val.length).map fun i => partHash r g i (B i)).flatten) ∧
      owned v'.val = (ranks P).map fun w => R w ++
        (List.range u.val.length).flatMap fun i => if (nats u.val)[i]!.testBit (holder P w) then partHash r g i (B i) else [] ⦄ := by
  unfold relay.Relay.places_loop1
  refine index_loop _ (fun k (z : relay.Relay × mldsa.keccak.Xof × alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec mldsa.keccak.Xof) =>
    z.1 = c ∧ Chains z.2.1 r g (e ++ ((List.range k).map fun i => partHash r g i (B i)).flatten) ∧
    owned z.2.2.1.val = ((ranks P).map fun w => R w ++
      (List.range k).flatMap fun i => if (nats u.val)[i]!.testBit (holder P w) then partHash r g i (B i) else []) ∧
    z.2.2.2.val = (L.drop k).reverse) _ _ _ _ (by simp) ⟨rfl, by simpa using hx, by simpa using hR, by simpa using hs⟩ ?_ ?_
  · rintro i it it' ⟨c1, x1, v1, s1⟩ hi e' ⟨g0, g1, g2, g3⟩
    dsimp only at g0 g1 g2 g3
    subst g0
    have hi : i.val < u.val.length := by simpa using hi
    have hi' : i.val < L.length := hl ▸ hi
    rw [List.drop_eq_getElem_cons hi', List.reverse_cons] at g3
    simp only [relay.Relay.places_loop1.body, e', bind_tc_ok]
    step as ⟨o, s2, o1, o2⟩
    rw [g3, List.getLast?_concat] at o1
    rw [g3, List.dropLast_concat] at o2
    subst o1
    step with InPart.digest (hL _ hi') as ⟨d, hd⟩
    simp only [lift, bind_tc_ok]
    step with Chains.absorb g1 d.to_slice as ⟨x2, hx2⟩
    step with hash_out_spec W c1 u v1 i t d ht lt hi g2 (fun w hw => by
      have := hb w hw
      have : ((List.range i.val).flatMap fun k => if (nats u.val)[k]!.testBit (holder P w) then partHash r g k (B k) else []).length ≤ i.val * 64 := by
        generalize i.val = n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
          have : (partHash r g n (B n)).length = 64 := by simp [partHash, digest]
          split
          · omega
          · rw [List.length_nil]; omega
      rw [List.length_append]; omega) as ⟨c2, v2, e1, e2⟩
    refine ⟨_, rfl, e1, by simpa [List.range_succ, hd] using hx2, e2.trans (List.map_congr_left fun w _ => ?_), o2⟩
    simp [List.range_succ, hd]
  · rintro it it' ⟨c1, x1, v1, s1⟩ e' ⟨g0, g1, g2, -⟩
    simp only [relay.Relay.places_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g0, by simpa using g1, by simpa using g2⟩

end Refine.SeedEngine.Batch.Proof.Relay
