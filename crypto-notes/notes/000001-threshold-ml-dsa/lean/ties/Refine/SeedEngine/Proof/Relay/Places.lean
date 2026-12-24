import Refine.SeedEngine.Proof.Relay.Loops
import Refine.SeedEngine.Proof.Relay.Round
/-! # The coordinator: all places of a round, under seals -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)
variable {P : Plan}

/-- What a round gives on the messages m, whose plain forms are u. -/
def Gave (P : Plan) (r : ℕ) (c : relay.Relay) (m u : List Bytes) (y : ℕ → Vec)
    (out : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) Abort) (c' : relay.Relay) : Prop :=
  c'.plan = c.plan ∧ c'.targets = c.targets ∧ c'.next = c.next ∧ c'.bare = c.bare ∧
    Shows P c'.publics.val ((answers P r u).foldl (fun y a => a.keep y) y) ∧
    ((out = .Err .Malformed ∧ ¬ Passes P r u ∧ c'.g = c.g) ∨ ∃ v, out = .Ok v ∧ Passes P r u ∧
      owned v.val = (ranks P).map (fun v => seenTo P (answers P r u) v ++ hashesTo P r (bytes c.g.val) (answers P r u) v ++
        (verdictTo P r u v).getD [] ++ sumTo P r m v) ∧
      bytes c'.g.val = digest "seed-engine/chain" (le 2 r ++ bytes c.g.val ++
        (chainedApart (answers P r u) ++ (partHashes P r (bytes c.g.val) (answers P r u)).flatten)))
variable (W : Words64) (h : Regular P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P)
include W h h1 h2
theorem places_spec (hz : PartsOk P) (c : relay.Relay) (m : Messages) {y : ℕ → Vec} (hm : m.val.length = (allTargets P).length)
    (hp : c.plan = P) (ht : nats c.targets.val = allTargets P) (hn : c.next.val = r) (hy : Shows P c.publics.val y) (hb : c.bare = false) :
    relay.Relay.places c m ⦃ out c' => Gave P r c (owned m.val) (unsealed P r (bytes c.g.val) (owned m.val)) y out c' ⦄ := by
  have lt : c.targets.val.length = (allTargets P).length := by rw [← ht, nats_length]
  have stop {u : List Bytes} (hf : ¬ Fits P r u) : Gave P r c (owned m.val) u y (.Err .Malformed) c :=
    ⟨rfl, rfl, rfl, rfl, by rwa [answers, if_neg hf], .inl ⟨rfl, fun d => hf d.1, rfl⟩⟩
  unfold relay.Relay.places
  dsimp only
  step with room_spec W h h1 h2 hz c m hm hp ht hn as ⟨out, ho⟩
  rcases ho with ⟨rfl, o⟩ | ⟨rep, rfl, o0, o2⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (stop fun d => o fun j hj => (unsealed_length _ _ _ hj).1 (d j hj).1)
  simp only [branch_ok, bind_tc_ok]
  subst hp hn
  step with unseal_spec W h c m h1 h2 ht hm o0 rfl hb as ⟨plain, sums, n1, n2⟩
  refine spec_bind (guards_spec c.plan) fun G hG => ?_
  refine spec_bind (Pₘ := fun m1 : Messages => owned m1.val = unsealed c.plan c.next.val (bytes c.g.val) (owned m.val) ∧
    m1.val.length = (allTargets c.plan).length) (spec_ite (fun d => ?_) fun d => ?_) fun m1 ⟨eu1, hm⟩ => ?_
  · exact (spec_ok _).2 ⟨by rw [unsealed, if_pos (by rw [← hG, d]; rfl)], hm⟩
  · have ng : guards c.plan ≠ 0 := fun z => d (UScalar.eq_of_val_eq (hG.trans z))
    have := congrArg List.length (n1 ng)
    rw [unsealed, if_neg ng, List.length_map, ranks_length, owned_length] at this
    exact (spec_ok plain.slice).2 ⟨n1 ng, this⟩
  have o1 : ∀ j ∈ ranks c.plan, (owned m1.val)[j]!.length = sentIn c.plan c.next.val (holder c.plan j) :=
    fun j hj => eu1 ▸ (unsealed_length _ _ _ hj).2 (o0 j hj)
  rw [← eu1]
  step with bundled_spec W c.plan c.next h h1 h2 as ⟨n, en⟩
  step with ring_bundled_spec c.plan W c.next h h1 h2 as ⟨z, ez⟩
  have eb : bundled c.plan c.next.val = bundledFirst c.plan c.next.val + ringBundled c.plan (ringBundles c.plan c.next.val) := rfl
  step as ⟨first, ef⟩
  step with bundled_spec W c.plan c.next h h1 h2 as ⟨all, ea⟩
  refine spec_bind (Pₘ := fun u => u.val = if 0 < bundled c.plan c.next.val then m1.val.length else 0) ?_ fun u eu => ?_
  · split
    · rename_i d
      have d : 0 < bundled c.plan c.next.val := by simpa [nums, ea] using d
      simp [d, lt, hm]
    · rename_i d
      have d : ¬ 0 < bundled c.plan c.next.val := by simpa [nums, ea] using d
      simp [d]
  have lu : u.val ≤ m1.length := by show _ ≤ m1.val.length; rw [eu]; split <;> omega
  step as ⟨s, es, ls⟩
  have es : s.val = if 0 < bundled c.plan c.next.val then m1.val else [] := by
    rw [es, List.slice, eu]; split <;> simp
  have long (d : 0 < bundled c.plan c.next.val) :
      m1.val.length = c.plan.terms.n.val ∧ ∀ b ∈ m1.val, bundled c.plan c.next.val ≤ b.val.length := by
    obtain ⟨a1, a2⟩ := all_prepare h h1 h2 d
    refine ⟨by rw [hm, a1, List.length_range], fun b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    have hj' : j < c.plan.terms.n.val := by simpa [hm, a1] using hj
    have := o1 j (in_ranks.2 (hm ▸ hj))
    rw [owned_at hj, bytes_length, holder, a1, getElem!_pos _ _ (by simpa using hj'), List.getElem_range, sentIn, sentBy, if_pos (a2 j hj')] at this
    omega
  have := (opens_holds W c.plan h c.next s h1 h2).2 (by
      rw [es]; split
      · exact (long ‹_›).1
      · rfl) (by
      rw [es]; split
      · exact (long ‹_›).2
      · simp)
  step with this as ⟨out, ho⟩
  have at' {j : ℕ} (hj : j ∈ ranks c.plan) : (owned m1.val)[j]! ∈ owned m1.val := by
    have hj : j < (owned m1.val).length := by simpa [hm] using in_ranks.1 hj
    rw [getElem!_pos (owned m1.val) j hj]; exact List.getElem_mem hj
  have fits : Fits c.plan c.next.val (owned m1.val) ↔ (∀ b ∈ owned s.val, (residuePoints c.plan c.next.val b).isSome ∧ (shortPoints c.plan c.next.val b).isSome) ∧
      (ringBundles c.plan c.next.val = [] ∨ ∀ b ∈ owned m1.val, RingsFit c.plan c.next.val b) := by
    rw [es]
    split
    · rename_i p
      obtain ⟨a1, a2⟩ := all_prepare h h1 h2 p
      refine ⟨fun d => ⟨fun b hb => ?_, .inr fun b hb => ?_⟩, fun d j hj => ⟨o1 j hj, (d.1 _ (at' hj)).1, fun _ => ?_, (d.1 _ (at' hj)).2⟩⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have := (d j (in_ranks.2 (by simpa [hm] using hj))).2
        rw [getElem!_pos (owned m1.val) j hj] at this
        exact ⟨this.1, this.2.2⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have hj' : j < c.plan.terms.n.val := by simpa [hm, a1] using hj
        have := (d j (in_ranks.2 (by simpa [hm] using hj))).2.2.1
          (by rw [holder, a1, getElem!_pos _ _ (by simpa using hj'), List.getElem_range]; exact a2 j hj')
        rwa [getElem!_pos (owned m1.val) j hj] at this
      · exact d.2.elim (fun e a ha => by simp [e] at ha) fun d => d _ (at' hj)
    · rename_i d
      have none : ringBundles c.plan c.next.val = [] := by by_contra e; have := ring_pos h h1 h2 e; omega
      have : bundle c.plan c.next.val .Residue = 0 := by simp only [bundled, bundledFirst, ringBytes] at d; omega
      have s0 : bundle c.plan c.next.val .Short = 0 := by simp only [bundled, bundledFirst, ringBytes] at d; omega
      refine ⟨fun _ => ⟨by simp [owned], .inl none⟩, fun _ j hj => ⟨o1 j hj, ?_, fun _ a ha => by simp [none] at ha, ?_⟩⟩
      · simp [residuePoints, this, ringBytes, piece, unpackQ, unpack, number, split]
      · simp [shortPoints, s0, ringBytes, piece, unpackS, unpack, number, split]
  rcases Take.cases ho with ⟨rfl, o⟩ | ⟨op, l, rfl, o3, o4⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (stop fun d => by rw [if_pos (fits.1 d).1] at o; cases o)
  have hq : ∀ b ∈ owned s.val, (residuePoints c.plan c.next.val b).isSome ∧ (shortPoints c.plan c.next.val b).isSome := by by_contra d; rw [if_neg d] at o3; cases o3
  rw [if_pos hq, Option.some.injEq, ← o4] at o3
  simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have lo : op.val.length = (places c.plan c.next.val).length := by simpa using (congrArg List.length o3).symm
  have has {k : ℕ} (hk : k < (places c.plan c.next.val).length) {M} (d : (step c.plan (places c.plan c.next.val)[k]!).packed.isSome) :
      (encode (deg c.plan) (step c.plan (places c.plan c.next.val)[k]!).ring (unpacked c.plan c.next.val M k)).length < 2 ^ 58 := by
    have lt := place_in h h1 h2 hk
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 d
    have hs := h.sized lt
    rw [length_of_decode' hs.ring (decode_unpacked h _ _ _ hs.ring (h.packed lt hu).2.2.2)]
    have := ringBytes_le hs.ring (step c.plan (places c.plan c.next.val)[k]!).count.val
    have := cap_eq ▸ hs.count
    omega
  refine spec_bind (open_rings_spec h W c.next m1 h1 h2 first op.slice (by omega) lo (fun b hb => ?_)
    fun ne => long (by have := ring_pos h h1 h2 ne; omega)) ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have := map_at _ o3.symm k hk
    rw [← bytes_length]
    refine (congrArg List.length this).trans_lt ?_
    split
    · exact has (lo ▸ hk) (And.left ‹_›)
    · simp
  rintro ⟨r2, s2⟩ e2
  simp only [uncurry'_pair] at e2
  rw [uncurry_apply_pair]
  by_cases rf : ringBundles c.plan c.next.val = [] ∨ ∀ b ∈ owned m1.val, RingsFit c.plan c.next.val b
  swap
  · rw [if_neg rf] at e2
    subst e2
    simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (stop fun d => rf (fits.1 d).2)
  have hf : Fits c.plan c.next.val (owned m1.val) := fits.2 ⟨hq, rf⟩
  rw [if_pos rf] at e2
  obtain ⟨rfl, e2⟩ := e2
  simp only [branch_ok, bind_tc_ok]
  step with parts_in_spec W c.plan c.next h (fun p hp d => (hz p hp d).2.2.1) h1 h2 as ⟨un, u1, u2⟩
  have lun : un.val.length = (unseenSets c.plan c.next.val).length := by rw [← u1, nats_length]
  step with sponges_spec W un.len c.next c.g (by simpa using u2) as ⟨sp, s1, s3⟩
  step with fromElem_spec core.clone.CloneUsize all rfl as ⟨at0, e0⟩
  step with chain_spec c.next c.g as ⟨ch, hc⟩
  have l2 : s2.val.length = (places c.plan c.next.val).length := by
    have := congrArg List.length e2
    rw [List.length_mapIdx, owned_length, owned_length] at this
    exact this.trans lo
  have mid : Mid c.plan c.next.val (owned m1.val) (bytes c.g.val) 0 [] ⟨at0, ch, ⟨s2⟩, rep, sp⟩ :=
    ⟨⟨by simp [e0, lt], fun j hj d => by
        have hj : j < c.targets.val.length := by simpa [e0] using hj
        simp [e0, hj, sentBy, d, ea]⟩,
      ⟨l2, fun k hk _ d => by
        have hk' : k < op.val.length := lo ▸ l2 ▸ hk
        have a := map_at _ o3.symm k hk'
        have b := List.getElem_of_eq e2 (i := k) (by simpa using hk)
        simp only [d, true_and, es, if_pos (bundled_pos h h1 h2 (lo ▸ hk') d)] at a
        simp only [owned, List.getElem_map, List.getElem_mapIdx, d, true_and] at b
        refine b.trans ((congrArg (· ++ _) a).trans ?_)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 d
        have r := (h.packed (place_in h h1 h2 (lo ▸ hk')) hu).2.2.2
        unfold owned
        generalize step c.plan (places c.plan c.next.val)[k]! = t at r ⊢
        rcases r with e | e | ⟨n, e⟩ | e <;> simp [e, LaneRing]⟩, hc, o2, fun _ _ => rfl, by simpa [s1] using lun, s3⟩
  step with all_places_spec W h h1 h2 hz c m1 _ hm hf rfl ht rfl hy mid as ⟨out, c1, x1, q1, q2, q3⟩
  have p1 : c1.plan = c.plan := by rw [q1]
  have p2 : c1.targets = c.targets := by rw [q1]
  have p3 : c1.next = c.next := by rw [q1]
  have p4 : c1.g = c.g := by rw [q1]
  have p5 : c1.bare = c.bare := by rw [q1]
  rcases q3 with ⟨rfl, o⟩ | ⟨rfl, o5, o6⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 ⟨p1, p2, p3, p5, q2, .inl ⟨rfl, o, p4⟩⟩
  simp only [branch_ok, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  have small (w : ℕ) (hw : w ∈ ranks c.plan) : (seenTo c.plan (answers c.plan c.next.val (owned m1.val)) w).length < 2 ^ 44 :=
    o6.lengths w hw ▸ seen_lt h h1 h2 _ (List.take_sublist _ _)
  refine spec_bind (hashes_spec W c1 un c.targets.len x1.chain x1.replies _ (L := x1.parts.val) (p2 ▸ ht) (by simpa using lt) u2
    (by simp [core.slice.Slice.reverse]; rfl) (o6.parts.1.trans lun.symm) o6.parts.2 o6.chain o6.replies
    fun w hw => (small w hw).trans (by norm_num)) ?_
  rintro ⟨c2, ch2, rep2⟩ ⟨rfl, hc2, hr2⟩
  rw [u1, lun] at hr2
  rw [lun] at hc2
  simp only [uncurry_apply_pair, p1]
  have mids (w : ℕ) (hw : w < (allTargets c.plan).length) : (seenTo c.plan (answers c.plan c.next.val (owned m1.val)) w ++
      hashesTo c.plan c.next.val (bytes c.g.val) (answers c.plan c.next.val (owned m1.val)) w).length < 2 ^ 45 := by
    have := small w (in_ranks.2 hw)
    have := List.countP_le_length (p := (·.testBit (holder c.plan w))) (l := unseenSets c.plan c.next.val)
    rw [List.length_append, hashesTo_length]; omega
  refine spec_bind (verdict_in_spec c.plan c.next) fun o eo => spec_ite (fun d => ?_) fun d => ?_
  swap
  · have none : ringsIn c.plan c.next.val = [] := by
      rw [ringsIn, ← eo]; cases o
      · rfl
      · simp at d
    have e (v : ℕ) : verdictTo c.plan c.next.val (owned m1.val) v = some [] := by rw [verdictTo, none]; rfl
    refine spec_bind (sums_spec W sums.deref rep2.slice (deref_val sums ▸ n2) hr2 fun w hw => (mids w hw).trans (by norm_num)) fun z hz =>
      spec_bind (close_spec hc2) ?_
    rintro ⟨d, coins⟩ ⟨hd, -⟩
    exact (spec_ok _).2 ⟨rfl, p2, p3, p5, q2, .inr ⟨_, rfl, ⟨hf, o5, fun v _ => by rw [e]; rfl⟩, by simpa [e, hashesTo, ranks] using hz, hd⟩⟩
  have run : c.plan.run = true := by
    by_contra n
    rw [h.verdictIn_batch (by simpa using n)] at eo
    cases o <;> simp at d eo
  have all : allTargets c.plan = listed (preparers c.plan) := by rw [allTargets, (h.in_run run).2.2.1, Nat.or_zero]
  have prep {j : ℕ} (hj : j ∈ ranks c.plan) : (preparers c.plan).testBit (holder c.plan j) := (mem_listed.1 (all ▸ holder_mem hj)).2
  have l32 : (allTargets c.plan).length ≤ 32 := listed_le _
  have lv : c.targets.len.val = (allTargets c.plan).length := by simpa using lt
  refine spec_bind (rings_in_spec c.plan c.next) fun rings er => ?_
  have key := tails_spec W m1 x1 c.targets.len (A := fun j => sentBy c.plan c.next.val (holder c.plan j) (places c.plan c.next.val))
    (by omega) (by omega) (o6.offsets.1.trans lv.symm) fun j hj => by
      have hj' := in_ranks.2 (lv ▸ hj)
      refine ⟨?_, (hf j hj').1 ▸ Nat.le_add_right ..⟩
      rw [o6.offsets.2 j (by rw [o6.offsets.1]; omega) (prep hj'), List.take_length]
  step with key as ⟨u, v, e1, e2⟩
  rw [lv] at e1 e2
  have full : Full u.deref (nats v.deref.val) (eachBytes rings.deref.val) (allTargets c.plan).length := by
    simp only [deref_val, e2, er]
    intro j hj
    have hj' := List.mem_range.1 hj
    have lu : u.val.length = (allTargets c.plan).length := by simpa using congrArg List.length e1
    refine ⟨hj', by rw [deref_val]; omega, ?_⟩
    rw [deref_val, e1, getElem!_pos _ j (by simpa using hj'), List.getElem_map, List.getElem_range, List.length_drop, (hf j hj).1, sentIn,
      if_pos (prep hj), Nat.add_sub_cancel_left, all, listed_length, tailBytes, Nat.mul_comm]
  have all' := toward_all_spec W h.degree u.deref v.deref rings.deref rep2.slice (by rw [deref_val, er]; exact fun _ => h.ringsIn_check)
    (by rw [deref_val, er]; exact (h.ringsIn_le _).trans (by norm_num)) l32 full hr2 fun w hw => (mids w hw).trans (by norm_num)
  step with all' as ⟨r4, s7, k⟩
  simp only [deref_val, e1, e2, er] at k
  rcases k with ⟨rfl, w, hw, d⟩ | ⟨rfl, k1, k2⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    refine (spec_ok _).2 ⟨p1, p2, p3, p5, q2, .inl ⟨rfl, fun z => ?_, p4⟩⟩
    have := z.2.2 w (in_ranks.2 hw)
    rw [show verdictTo c.plan c.next.val (owned m1.val) w = none from d] at this
    cases this
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (sums_spec W sums.deref s7 (deref_val sums ▸ n2) k2 fun w hw => ?_) fun z hz => spec_bind (close_spec hc2) ?_
  · obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 (k1 w hw)
    have := toward_length (fun _ hx => (h.ringsIn_check hx).ok) eb
    have := h.tail_le c.next.val
    have := mids w hw
    rw [hashesTo] at this
    rw [List.length_append, eb, Option.getD_some]
    unfold tailBytes at *; omega
  rintro ⟨d, coins⟩ ⟨hd, -⟩
  exact (spec_ok _).2 ⟨rfl, p2, p3, p5, q2, .inr ⟨_, rfl, ⟨hf, o5, fun w hw => k1 w (in_ranks.1 hw)⟩, hz, hd⟩⟩

end Refine.SeedEngine.Batch.Proof.Relay
