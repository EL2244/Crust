import Refine.NunatakCores.Proof.Batch.Join.Copy
/-! # All carried items -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan} {H : List items.Item}
/-- The item of part j of attempt k, if it comes before part number i. -/
def upTo (p : Profile) (o : items.Order) (H : List items.Item) (i k j : ℕ) : Option items.Item :=
  if k * (1 + p.stages.val) + j < i then served o H k j else none
def ofSide (G : List items.Item) (side : ℕ) : List items.Item := G.filter fun y => min y.part.val 1 = side
/-- What take holds before part number i. -/
structure Took (p : Profile) (o : items.Order) (l : Layout) (H : List items.Item) (i : ℕ) (t : batch.Taken) : Prop where
  lengths : t.nonce.val.val.length = attempts o * 1280 ∧ t.g.val.length = attempts o * 1280 ∧ t.own.val.val.length = attempts o * 1280 ∧
    t.core.val.val.length = attempts o * 1536
  nonce : ∀ j < attempts o * 1280, t.nonce.val.val[j]! = (upTo p o H i (j / 1280) 0).elim 0#u32 (·.points.val[j % 1280]!) ∧
    t.g.val[j]! = (upTo p o H i (j / 1280) 0).elim 0#u8 (·.g.val[j % 1280]!) ∧
    t.own.val.val[j]! = (upTo p o H i (j / 1280) 0).elim 0#u8 (·.own.val[j % 1280]!)
  core : ∀ j < attempts o * 1536,
    t.core.val.val[j]! = (upTo p o H i (j / 1536) (1 + j % 1536 / block p)).elim 0#u32 (·.points.val[j % 1536 % block p]!)
  bits : Stocked p o l (fun _ => ofSide (H.take (seenAll o i))) t.bits.val
  count : ∀ side, (ofSide (H.take (seenAll o i)) side).length = seenOf o side i
  rids : t.rids.val.map (bytes ·.val) = rids o (H.take (seenAll o i))
  listed : t.listed.val = (ofSide (H.take (seenAll o i)) 0).map (·.g)

theorem replicate_bang {α : Type} [Inhabited α] {n j : ℕ} (x : α) (h : j < n) : (List.replicate n x)[j]! = x :=
  bang_of (by simp [h])
theorem taken_spec (W : Words64) (h : Lays p o A l P) (B m : Usize) (hm : m.val = deg p) (hB : B.val = (batchesOf o).length) :
    batch.Taken.new l P B m ⦃ Took p o l H 0 ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have sl := h.slots.1
  obtain ⟨f1, -, f2, -⟩ := h.from_length
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have C : profile.CORE.val = 1536 := by simp [profile.CORE]
  have d := deg_le h.row
  have := h.row.slots_le; have := h.row.f_le
  unfold batch.Taken.new
  dsimp only
  refine spec_bind (Pₘ := fun r => Stocked p o l (fun _ _ => []) r.val) ?_ fun bits hb => ?_
  · unfold batch.Taken.new_loop
    refine index_loop _ (fun i (r : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U64))) 2#usize)) => r.val.length = i ∧
      ∀ s (h : s < r.val.length) side, ∀ z ∈ r.val[s].val[side]?, z.val.val.length = (givenIn (slot l s) side).length ∧
        ∀ v ∈ z.val.val, v.val = List.replicate (m.val * ((tally o side true * placesIn p side s + 63) / 64)) 0#u64) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · rintro s it it' r hs' e ⟨h1, h2⟩
      have hs : s.val < p.slots.val := by rw [← sl]; simpa using hs'
      simp only [batch.Taken.new_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      refine spec_bind (slot_at h s hs) fun L hL => ?_
      subst hL
      have one : ∀ (side : Usize) (v : alloc.vec.Vec Usize), side.val < 2 → nats v.val = givenIn (slot l s.val) side.val →
          batch.room P v.deref m ⦃ z => z.val.val.length = (givenIn (slot l s.val) side.val).length ∧ ∀ v ∈ z.val.val,
            v.val = List.replicate (m.val * ((tally o side.val true * placesIn p side.val s.val + 63) / 64)) 0#u64 ⦄ := by
        intro side v hd hv
        have := lanes_le h side.val s.val
        refine spec_mono (room_spec W P _ m _ (by omega) (by omega) fun w hw => (given_facts h hs hd).2 _ ?_) fun z ⟨a, b⟩ => ⟨?_, b⟩
        · rw [← hv]; exact List.mem_map_of_mem (by simpa using hw)
        · rw [a, ← hv]; simp [nats]
      refine spec_bind (given_at _ 0#usize (by simp)) fun v hv => spec_bind (one _ v (by simp) hv) fun z hz => ?_
      refine spec_bind (given_at _ 1#usize (by simp)) fun v' hv' => spec_bind (one _ v' (by simp) hv') fun z' hz' => ?_
      step as ⟨u, hu⟩
      refine ⟨_, rfl, by simp [hu, h1], fun s' hs' side q hq => ?_⟩
      simp only [hu, List.getElem_append] at hq
      split at hq
      · exact h2 _ _ side q hq
      · obtain rfl : s' = s.val := by simp [hu] at hs'; omega
        match side, hq with
        | 0, hq => obtain rfl : z = q := by simpa using hq
                   exact hz
        | 1, hq => obtain rfl : z' = q := by simpa using hq
                   exact hz'
        | _ + 2, hq => simp at hq
    · rintro it it' r e ⟨h1, h2⟩
      simp only [batch.Taken.new_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, by simpa [sl] using h1, fun s hs side q hq => ⟨(h2 s hs side q hq).1, fun e he => ?_⟩⟩
      rw [(h2 s hs side q hq).2 _ (List.getElem_mem he), hm]
      exact Filled.zero _ _ _ fun _ => rfl
  · have a1 : l.from.len.val * profile.NONCE.val ≤ Usize.max := by rw [vec_len_val, f1, N]; omega
    have a2 : l.from.len.val * profile.CORE.val ≤ Usize.max := by rw [vec_len_val, f1, C]; omega
    step as ⟨i1, e1⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl _) fun v1 g1 => ?_
    step as ⟨z1, k1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl _) fun v2 g2 => ?_
    step as ⟨z2, k2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl _) fun v3 g3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl _) fun v4 g4 => ?_
    step as ⟨z4, k4⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ (array_clone _) _) fun v5 g5 => ?_
    rw [vec_len_val, f1, N] at e1 e3 e4
    rw [vec_len_val, f1, C] at e2
    refine spec_ok _ |>.2 ⟨by simp [k1, k2, k4, g1, g2, g3, g4, e1, e2, e3, e4], fun j hj => ?_, fun j hj => ?_, by simp only [seenAll, List.take_zero, List.countP_nil]; exact hb,
      by simp [seenAll, seenOf, ofSide], ?_, by simp [seenAll, ofSide]⟩
    · simp only [k1, k4, g1, g3, g4, e1, e3, e4, replicate_bang _ hj, upTo, Nat.not_lt_zero, if_false, Option.elim_none, and_self]
    · simp only [k2, g2, e2, replicate_bang _ hj, upTo, Nat.not_lt_zero, if_false, Option.elim_none]
    · simp only [g5, hB, seenAll, List.take_zero, List.countP_nil, Prep.rids, List.zip_nil_right, List.reverse_nil, List.find?_nil,
        Option.elim_none, List.map_const', List.map_replicate]
      congr 1

theorem upTo_succ {i k j : ℕ} (hj : j ≤ p.stages.val) : upTo p o H (i + 1) k j =
    if k = i / (1 + p.stages.val) ∧ j = i % (1 + p.stages.val) then served o H k j else upTo p o H i k j := by
  have dm := Nat.div_add_mod i (1 + p.stages.val)
  have ml := Nat.mod_lt i (show 0 < 1 + p.stages.val by omega)
  unfold upTo
  by_cases c : k * (1 + p.stages.val) + j = i
  · have : k = i / (1 + p.stages.val) := (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)).symm
    rw [if_pos (by omega), if_pos ⟨this, by rw [← this, Nat.mul_comm] at dm; omega⟩]
  · rw [if_neg (c := _ ∧ _) (by rintro ⟨rfl, rfl⟩; rw [Nat.mul_comm] at c; omega)]
    exact if_congr (by omega) rfl rfl
theorem stage_le (hp : Row p) (j : ℕ) : 1 + j % 1536 / block p ≤ p.stages.val := by
  obtain ⟨e, -, b, -⟩ := hp.block_eq
  have : j % 1536 / block p < p.stages.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, e]; omega)
  omega
theorem Took.skip (h : Lays p o A l P) {i : ℕ} {t} (hi : i < attempts o * (1 + p.stages.val)) (n : ¬ (nameAt o (1 + p.stages.val) i).isSome)
    (T : Took p o l H i t) : Took p o l H (i + 1) t := by
  have og := h.even.origin hi
  rw [if_neg n] at og
  obtain ⟨x, og⟩ := og
  have e : ∀ k j, j ≤ p.stages.val → upTo p o H (i + 1) k j = upTo p o H i k j := by
    intro k j hj
    rw [upTo_succ hj]
    split
    · rename_i c
      obtain ⟨rfl, rfl⟩ := c
      rw [served, og, upTo, if_neg (by rw [Nat.mul_comm, Nat.div_add_mod]; omega)]
    · rfl
  have s1 : seenAll o (i + 1) = seenAll o i := by rw [(h.even.succ hi 0).2, if_neg n]; rfl
  have s2 : ∀ d, seenOf o d (i + 1) = seenOf o d i := fun d => by rw [(h.even.succ hi d).1, if_neg fun c => n c.1]; rfl
  exact ⟨T.lengths, fun j hj => by rw [e _ _ (by omega)]; exact T.nonce j hj, fun j hj => by rw [e _ _ (stage_le h.row j)]; exact T.core j hj,
    s1 ▸ T.bits, fun d => by rw [s1, s2]; exact T.count d, s1 ▸ T.rids, s1 ▸ T.listed⟩

theorem take_spec (W : Words64) (h : Lays p o A l P) (held : Slice pool.Held) (places : Slice Usize) (m : Usize) {signs : Bool}
    (hp : ∀ i ∈ places.val, i.val < held.val.length) (hm : m.val = deg p)
    (hf : ∀ i < attempts o * (1 + p.stages.val), Fitting p o l (heldAt held places) signs i) :
    batch.take pool.Held.Insts.Nunatak_coresItemsHolds l P o held places m ⦃ Took p o l (heldAt held places) (attempts o * (1 + p.stages.val)) ⦄ := by
  have E := h.even
  obtain ⟨f1, f0, f2, f3⟩ := h.from_length
  obtain ⟨g1, g2⟩ := heldAt_get hp
  have e7 := E.2.1
  have b : attempts o * (1 + p.stages.val) ≤ 64 * 7 := Nat.mul_le_mul f2 e7
  unfold batch.take
  refine spec_bind (batches_spec W o (by simp only [named, List.length_map]; exact lt_of_le_of_lt f2 (by norm_num)) fun a ha => ?_) fun B hB => ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    rw [List.length_map, E.2.2.2 c hc]; omega
  step as ⟨v, hv⟩
  have lv : v.len.val = 1 + p.stages.val := by rw [vec_len_val, hv]; exact f3 _ (List.getElem_mem _)
  refine spec_bind (taken_spec (H := heldAt held places) W h _ m hm (by rw [← hB]; simp)) fun t ht => ?_
  have : l.from.len.val * v.len.val ≤ Usize.max := by rw [vec_len_val, f1, lv]; scalar_tac
  step as ⟨N, hN⟩
  rw [vec_len_val, f1, lv] at hN
  unfold batch.take_loop
  refine index_loop _ (Took p o l (heldAt held places)) _ _ _ _ (by simp) ht ?_ ?_
  · rintro i it it' t hi e T
    rw [hN] at hi
    obtain ⟨i1, i2⟩ := E.lt hi
    simp only [batch.take_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨part, hpart⟩
    rw [lv] at hk hpart
    refine origin_at h k part hi hk hpart ?_
    step as ⟨a, ha⟩
    have la : part.val < a.val.length := by rw [ha, E.2.2.2 _ (List.getElem_mem _), hpart]; exact i2
    step as ⟨n, hn⟩
    have en : nameAt o (1 + p.stages.val) i.val = n := by rw [nameAt, ← hk, ← hpart, bang o.attempts.val (by omega), ← ha, bang _ la, hn]
    have og := E.origin hi
    rw [← hk, ← hpart, en] at og
    cases n with
    | none =>
      obtain ⟨x, og⟩ := og
      rw [og]
      exact spec_ok _ |>.2 ⟨_, rfl, T.skip h hi (by simp [en])⟩
    | some n =>
      obtain ⟨x, all, og, hx, hall⟩ := og
      obtain ⟨y, hy, s1, s2, s3, s4, s5⟩ := hf _ hi (by simp [en])
      rw [← hpart] at s1 s2 s3 s4 s5
      have c1 : all.val < places.val.length := by rw [← g1, hall]; exact (List.getElem?_eq_some_iff.1 hy).1
      have sa : seenAll o (i.val + 1) = seenAll o i.val + 1 := by rw [(E.succ hi 0).2, en]; rfl
      have so : ∀ d, seenOf o d (i.val + 1) = seenOf o d i.val + if min part.val 1 = d then 1 else 0 := fun d => by
        rw [(E.succ hi d).1, en, ← hpart]; simp
      have os : ∀ d, ofSide ((heldAt held places).take (seenAll o (i.val + 1))) d =
          if d = min part.val 1 then ofSide ((heldAt held places).take (seenAll o i.val)) d ++ [y]
          else ofSide ((heldAt held places).take (seenAll o i.val)) d := fun d => by
        rw [sa, List.take_add_one, hy, ofSide, List.filter_append, Option.toList_some, List.filter_singleton, s1]
        by_cases c : d = min part.val 1
        · simp [c, ofSide]
        · simp [c, Ne.symm c, ofSide]
      have sv : served o (heldAt held places) k.val part.val = some y := by rw [served, og]; dsimp only; rw [hall, hy]
      have up : ∀ a j, j ≤ p.stages.val → upTo p o (heldAt held places) (i.val + 1) a j =
          if a = k.val ∧ j = part.val then some y else upTo p o (heldAt held places) i.val a j := fun a j hj => by
        rw [upTo_succ hj, ← hk, ← hpart]
        exact if_ctx_congr Iff.rfl (fun c => by rw [c.1, c.2, sv]) fun _ => rfl
      have up0 : upTo p o (heldAt held places) i.val k.val part.val = none := by
        rw [upTo, if_neg (by rw [hk, hpart, Nat.mul_comm, Nat.div_add_mod]; omega)]
      rw [og]
      dsimp only
      step as ⟨a', ha'⟩
      have := hp a' (ha' ▸ List.getElem_mem c1)
      step as ⟨u, hu⟩
      obtain rfl : y = u.item := by
        subst ha'
        rw [← hall, g2 _ c1, ← hu] at hy; exact (Option.some.inj hy).symm
      simp only [pool.Held.Insts.Nunatak_coresItemsHolds.item, bind_tc_ok]
      have lr : t.rids.val.length = B.val.length := by
        have := congrArg List.length T.rids
        rw [Prep.rids, ← hB] at this; simpa using this
      refine spec_bind (name_of_spec t _ _ _ (by simpa using lr)) fun t1 ⟨n1, n2, n3⟩ => spec_bind (side_spec part) fun side hside => ?_
      have tl := (seen_mono o (min part.val 1) (show i.val + 1 ≤ _ from hi)).1
      rw [(E.last _).1, so, if_pos rfl] at tl
      refine spec_bind (bits_of_spec W h t1 u.item side x m (ofSide ((heldAt held places).take (seenAll o i.val))) (by omega) hm
        (by rw [T.count, hx, hside]) (by rw [hside]; omega) (by rw [hside, s3]) (by rw [hside]; exact s4) (by rw [n1]; exact T.bits))
        fun t2 ⟨b1, b2⟩ => ?_
      have R : t1.rids.val.map (bytes ·.val) = rids o ((heldAt held places).take (seenAll o (i.val + 1))) := by
        refine List.ext_getElem? fun j => ?_
        by_cases c : j < B.val.length
        · have := n3 j (by simpa using c)
          rw [deref_val, bang _ (show j < t1.rids.val.length by simp at n2; omega), bang B.val c, bang _ (show j < t.rids.val.length by omega)] at this
          rw [sa, rids_succ o _ _ (E.name hi en) hy j (d := bytes B.val[j].val) (by rw [← hB]; simp [c]), ← T.rids, List.getElem?_map,
            List.getElem?_map, List.getElem?_eq_getElem (by simp at n2; omega), List.getElem?_eq_getElem (by omega), this]
          simp only [nameId, bytes_inj, show B.val[j].val = n.batch.val ↔ B.val[j] = n.batch from ⟨Std.Array.ext _ _, fun h => by rw [h]⟩]
          split <;> rfl
        · rw [List.getElem?_eq_none (by simp at n2 ⊢; omega), List.getElem?_eq_none (by rw [Prep.rids, ← hB]; simpa using c)]
      have S : Stocked p o l (fun _ => ofSide ((heldAt held places).take (seenAll o (i.val + 1)))) t2.bits.val := by
        simpa only [funext os, hside] using b2
      have cn : ∀ d, (ofSide ((heldAt held places).take (seenAll o (i.val + 1))) d).length = seenOf o d (i.val + 1) := fun d => by
        rw [os, so, ← T.count]
        by_cases c : d = min part.val 1
        · simp [c]
        · simp [c, Ne.symm c]
      obtain ⟨l1, l2, l3, l4⟩ := T.lengths
      have kk : k.val < attempts o := by rw [hk]; exact i1
      by_cases z : part.val = 0
      · obtain rfl : part = 0#usize := UScalar.eq_of_val_eq z
        obtain ⟨s6, s7⟩ := s5 rfl
        have ll : t.listed.val.length < 2 ^ 16 := by
          have := (seen_le o 0 i.val).1
          rw [T.listed, List.length_map, T.count]; omega
        refine spec_bind (nonce_of_spec t2 u.item k _ f2 kk (by rw [b1, n1]; exact l1) (by rw [b1, n1]; exact l2) (by rw [b1, n1]; exact l3)
          (by rw [b1, n1]; exact ll) (by simpa [size] using s2) s6 (by rw [s7]; split <;> omega)) fun t3 ⟨v1, v2, ⟨v3, v4, v5⟩, v6⟩ => ?_
        refine spec_ok _ |>.2 ⟨_, rfl, ⟨v3, v4, v5, by rw [v1, b1, n1]; exact l4⟩, fun j hj => ?_, fun j hj => ?_, by rw [v1]; exact S, cn,
          by rw [v1, b1]; exact R, ?_⟩
        · obtain ⟨w1, w2, w3⟩ := v6 j hj
          obtain ⟨o1, o2, o3⟩ := T.nonce j hj
          rw [w1, w2, w3, b1, n1, up _ _ (by omega)]
          dsimp only
          rw [o1, o2, o3]
          by_cases c : j / 1280 = k.val
          · rw [c, show upTo p o (heldAt held places) i.val k.val 0 = none from up0]
            simp only [if_true, true_and, z, Option.elim_some, Option.elim_none]
            split
            · rfl
            · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          · simp [c]
        · rw [v1, b1, n1, up _ _ (stage_le h.row j), if_neg (fun c => by simpa using c.2.trans z)]; exact T.core j hj
        · rw [v2, b1, n1, os, if_pos (by simp), List.map_append, ← T.listed]; rfl
      · obtain ⟨e1, -, e2, -⟩ := h.row.block_eq
        refine spec_bind (block_of_spec t2 u.item k part _ (block p) _ f2 kk e1 (by omega) (by rw [b1, n1]; exact l4)
          (by rw [s2, size, if_neg (by omega)])) fun t3 ⟨v1, v2, v3⟩ => ?_
        refine spec_ok _ |>.2 ⟨_, rfl, by rw [v1, b1, n1]; exact ⟨l1, l2, l3, v2⟩, fun j hj => ?_, fun j hj => ?_, by rw [v1]; exact S, cn,
          by rw [v1, b1]; exact R, ?_⟩
        · rw [v1, b1, n1, up _ _ (by omega), if_neg (by omega)]; exact T.nonce j hj
        · rw [v3 j hj, b1, n1, up _ _ (stage_le h.row j)]
          split
          · rfl
          · exact T.core j hj
        · rw [v1, b1, n1, os, if_neg (by omega)]; exact T.listed
  · rintro it it' t e T
    simp only [batch.take_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hN ▸ T⟩

end Refine.NunatakCores.Prep.Join
