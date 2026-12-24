import Refine.LargeEngine.Proof.Groups.Make
/-! # The keys that the third member takes -/
noncomputable section
namespace Refine.LargeEngine.Proof.Threes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Calls Pairs Setup
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [W : Fact Words64]
theorem sizes_spec (n : Usize) {j : ℕ} (src : alloc.vec.Vec (alloc.vec.Vec Usize)) (hj : j < n.val) (hn : n.val ≤ 256)
    (ht : rows src = (List.range n.val).map (carry n.val j false)) : groups.Setup.echo_loop0 ⟨0#usize, n⟩ 0#usize src ⦃ r =>
      r.val = total n.val j fun l => 32 * (carriedBy n.val j l j).length ⦄ := by
  have := umax; have lt := rows_count ht
  unfold groups.Setup.echo_loop0
  refine index_loop _ (fun k (x : Usize) => x.val ≤ 2 ^ 20 * k ∧ x.val = total k j fun l => 32 * (carriedBy n.val j l j).length) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro l it it' x hl e ⟨h1, h2⟩
    simp only [groups.Setup.echo_loop0.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    have ew : nats src.val[l.val].val = carriedBy n.val j l.val j := rows_at ht (by omega)
    have lw : w.val.length = (carriedBy n.val j l.val j).length := by rw [hw, ← ew, nats_length]
    have := carried_small hj hn l.val j
    step as ⟨c, hc⟩
    have hc : c.val = 32 * w.val.length := by simpa using hc
    step as ⟨y, hy⟩
    exact ⟨_, rfl, by omega, by rw [total_step (by rw [carried_self hj]; rfl)]; omega⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [groups.Setup.echo_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem unhide_one (b : Slice U8) (a : Usize) (key : Array U8 32#usize) (h : a.val + 32 ≤ b.val.length) :
    groups.Setup.echo_loop1_loop0_loop0 ⟨0#usize, 32#usize⟩ b a key ⦃ r =>
      bytes r.val = xorBytes (bytes key.val) (((bytes b.val).drop a.val).take 32) ⦄ := by
  have := umax; have := b.property
  rw [← bytes_drop, ← bytes_take]
  unfold groups.Setup.echo_loop1_loop0_loop0
  refine index_loop _ (fun i (x : Array U8 32#usize) => Xored i key.val ((b.val.drop a.val).take 32) x.val) _ _ _ _ (by simp) (Xored.zero _ _) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < 32 := by simpa using hi
    simp only [groups.Setup.echo_loop1_loop0_loop0.body, e, lift, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨g, hg⟩
    step as ⟨z, hz⟩
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, Array.set_val_eq]
    refine hx.step (by simpa using hi) ?_
    rw [getElem!_pos (List.take _ _) i.val (by simp; omega), hz, hg, getElem!_pos x.val i.val (by simpa using hi)]
    simp [hc]
  · intro it it' x e hx
    simp only [groups.Setup.echo_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.done (n := 32) key.property (by rw [List.length_take, List.length_drop]; omega)⟩
theorem unhide_spec (v : alloc.vec.Vec (Array U8 32#usize)) (b : Slice U8) (a : Usize) (src : alloc.vec.Vec (alloc.vec.Vec Usize)) (l e : Usize)
    (st : mldsa.keccak.Stream) {T : Tape} {C : List ℕ} {L : ℕ} {old : ℕ → Bytes} (hl : l.val < src.val.length) (hC : nats src.val[l.val].val = C)
    (nd : C.Nodup) (hv : ∀ c ∈ C, c < L) (he : e.val = C.length) (room : a.val + 32 * C.length ≤ b.val.length)
    (ho : keyList v = (List.range L).map old) (hs : Gives st T 0) : groups.Setup.echo_loop1_loop0 ⟨0#usize, e⟩ v b a src l st ⦃ r a' =>
      a'.val = a.val + 32 * C.length ∧ keyList r = (List.range L).map fun i => if i ∈ C then
        ((padded T (((bytes b.val).drop a.val).take (32 * C.length))).drop (32 * C.idxOf i)).take 32 else old i ⦄ := by
  have := umax; have := b.property
  have lC : src.val[l.val].val.length = C.length := by rw [← hC, nats_length]
  generalize hf : (fun i => ((padded T (((bytes b.val).drop a.val).take (32 * C.length))).drop (32 * C.idxOf i)).take 32) = f
  simp only [congrFun hf]
  unfold groups.Setup.echo_loop1_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 32#usize) × Usize × mldsa.keccak.Stream) => x.2.1.val = a.val + 32 * k ∧
    Gives x.2.2 T (32 * k) ∧ keyList x.1 = (List.range L).map fun i => if i ∈ C.take k then f i else old i) _ _ _ _ (by simp)
    ⟨rfl, hs, by simpa using ho⟩ ?_ ?_
  · rintro i it it' ⟨x, p, s⟩ hi e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have lx := keys_count h3
    have iC : i.val < C.length := by omega
    simp only [groups.Setup.echo_loop1_loop0.body, e', bind_tc_ok, lift, uncurry_apply_pair, Array.to_slice_mut]
    step as ⟨w, hw⟩
    subst hw
    step as ⟨c, hc⟩
    have ec : c.val = C[i.val] := by subst hC; simp [nats, hc]
    have c1 : c.val < x.val.length := by rw [ec, lx]; exact hv _ (List.getElem_mem _)
    step as ⟨k, back, hk, hb⟩
    step with squeeze_array s k h2 as ⟨s', y, y1, y2⟩
    step with unhide_one b p (k.from_slice y) (by omega) as ⟨z, hz⟩
    step as ⟨p', hp'⟩
    refine ⟨_, rfl, by dsimp only; omega, y2, ?_⟩
    dsimp only
    rw [hb, keyList_set h3]
    refine List.map_congr_left fun u _ => ?_
    rw [Function.update_apply, List.take_succ_eq_append_getElem iC, ← ec]
    split <;> rename_i c'
    · rw [if_pos (by simp [c']), ← hf, c', ec, hz, y1, h1]
      dsimp only
      rw [nd.idxOf_getElem, padded_piece _ _ (by simp; omega), List.drop_take, List.take_take, List.drop_drop, min_eq_left (by omega)]
    · exact if_congr (by simp [c']) rfl rfl
  · rintro it it' ⟨x, p, s⟩ e' ⟨h1, -, h3⟩
    simp only [groups.Setup.echo_loop1_loop0.body, e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [he] at h1, by rwa [he, List.take_length] at h3⟩
theorem take_spec (s : groups.Setup) (b : Slice U8) (src : alloc.vec.Vec (alloc.vec.Vec Usize)) {pair : ℕ → Bytes} {n j : ℕ}
    (en : s.keys.terms.n.val = n) (ej : s.keys.me.val = j) (hj : j < n) (hn : n ≤ 256) (hp : keyList s.keys.pairs = (List.range n).map pair)
    (hg : s.keys.groups.val.length = (groupsOf n j).length) (ht : rows src = (List.range n).map (carry n j false))
    (hb : b.val.length = total n j fun l => 32 * (carriedBy n j l j).length) :
    groups.Setup.echo_loop1 ⟨0#usize, s.keys.terms.n⟩ s.keys.terms.n s.keys.terms.f s.keys.terms.slots s.keys.terms.base s.keys.terms.numbers
      s.keys.me s.keys.«name» s.keys.holders s.keys.pairs s.keys.groups s.round s.salt s.held s.without b 0#usize src ⦃ r =>
      keyList r = (groupsOf n j).zipIdx.map fun G => if role G.1 2 = j then
        ((padded (prf (pair (role G.1 0 + j - j)) "large-engine/group-send" (bytes s.keys.«name».val ++ two (role G.1 0) j))
          (part j (fun l => 32 * (carriedBy n j l j).length) (bytes b.val) (role G.1 0))).drop (32 * (carriedBy n j (role G.1 0) j).idxOf G.2)).take 32
        else (keyList s.keys.groups)[G.2]! ⦄ := by
  have := umax; have lt := rows_count ht
  rw [zip_range, List.map_map]
  generalize hf : (fun l i : ℕ => ((padded (prf (pair (l + j - j)) "large-engine/group-send" (bytes s.keys.«name».val ++ two l j))
    (part j (fun l => 32 * (carriedBy n j l j).length) (bytes b.val) l)).drop (32 * (carriedBy n j l j).idxOf i)).take 32) = f
  simp only [Function.comp_def, congrFun (congrFun hf _)]
  have own : (fun l => 32 * (carriedBy n j l j).length) j = 0 := by dsimp only; rw [carried_self hj]; rfl
  unfold groups.Setup.echo_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array U8 32#usize) × Usize) => x.2.val = total k j (fun l => 32 * (carriedBy n j l j).length) ∧
    keyList x.1 = (List.range (groupsOf n j).length).map fun i => if role (groupsOf n j)[i]! 2 = j ∧ role (groupsOf n j)[i]! 0 < k then
      f (role (groupsOf n j)[i]! 0) i else (keyList s.keys.groups)[i]!) _ _ _ _ (by simp) 
    ⟨by simp, by simpa [keyList, hg] using map_range (keyList s.keys.groups) id⟩ ?_ ?_
  · rintro l it it' ⟨x, p⟩ hl e ⟨h1, h2⟩
    dsimp only at h1 h2
    simp only [groups.Setup.echo_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step with pads_spec { s with keys := { s.keys with groups := x } } l s.keys.me hp (by dsimp only; omega) (by dsimp only; omega) (by omega)
      as ⟨st, hs⟩
    step as ⟨w, hw⟩
    have ew : nats src.val[l.val].val = carriedBy n j l.val j := rows_at ht (by omega)
    have room : total l.val j _ + 32 * (carriedBy n j l.val j).length ≤ _ :=
      total_room (j := j) (len := fun l => 32 * (carriedBy n j l j).length) own (show l.val < n by omega)
    step with unhide_spec x b p src l w.len st (by omega) ew (carried_nodup ..) (fun c hc => (mem_carried.1 hc).1)
      (by rw [hw, ← ew]; simp) (by omega) h2 hs as ⟨y, p', y1, y2⟩
    refine ⟨_, rfl, by rw [total_step (j := j) (len := fun l => 32 * (carriedBy n j l j).length) own]; dsimp only; omega, y2.trans (List.map_congr_left fun u hu => ?_)⟩
    have hu : u < (groupsOf n j).length := by simpa using hu
    split <;> rename_i c
    · obtain ⟨-, c0, c2⟩ := mem_carried.1 c
      rw [if_pos ⟨c2, by omega⟩, c0, ← hf, h1, ej]
      rfl
    · rw [mem_carried] at c
      exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨x, p⟩ e ⟨-, h2⟩
    simp only [groups.Setup.echo_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h2.trans (List.map_congr_left fun u hu => ?_)⟩
    have := roles_at (List.mem_range.1 hu) hj
    exact if_congr (by omega) rfl rfl

end Refine.LargeEngine.Proof.Threes
