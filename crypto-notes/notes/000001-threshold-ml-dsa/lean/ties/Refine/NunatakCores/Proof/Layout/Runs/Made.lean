import Refine.NunatakCores.Proof.Layout.Runs.Dealer
/-! # The small parts of fresh -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable {c c' : circuit.Builder}

theorem panel_word (x : U32) {s : Finset ℕ} (h : members x.val = s) : word32 (setOf' s) = x := by
  refine (set_eq ?_).symm
  subst h
  have := Finset.sum_toFinset_bitIndices_two_pow x.val
  rw [setOf', ← this]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [List.mem_toFinset, this, Refine.SeedEngine.Proof.mem_members, Nat.mem_bitIndices]
  exact ⟨fun h => ⟨by_contra fun c => by
    have := Nat.testBit_lt_two_pow (x := x.val) (lt_of_lt_of_le x.hBounds (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
    simp [this] at h, h⟩, And.right⟩
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem summands_runs {p : Profile} {r : Roles} {s : ℕ} {order : Slice Usize} {n lanes : Usize} {one : Bool} {out} (hn : n.val = dealers p)
    (h17 : n.val ≤ 20) (ho : (one = true ↔ lines p = 1)) (hD : (chain p).D = dealers p + if lines p = 1 then 1 else 0)
    (hd : ∀ i < n.val, ∃ h : i < order.val.length, order.val[i].val = dealer p r s i ∧ dealer p r s i < 32)
    (e : (List.range (chain p).D).mapM (fun i => source (family p r s i) .Residue lanes.val) c = ok (out, c')) :
    layout.summands c order n one lanes ⦃ x d => x.1.val = out ∧ x.2 = word32 (within p r s n.val) ∧ d = c' ⦄ := by
  rw [hD, List.range_add, ← hn] at e
  obtain ⟨a, d, b, e1, e2, rfl⟩ := mapM_append_ok e
  have loop : layout.summands_loop ⟨0#usize, n⟩ c order one lanes (alloc.vec.Vec.new Wire) 0#u32 ⦃ x =>
      ∃ v U, x = (d, one, v, U) ∧ v.val = a ∧ U.val = within p r s n.val ⦄ := by
    unfold layout.summands_loop
    refine sim_mapM stepsSize _ _ _ _ _ e1 (fun pre d x => ∃ v U, x = (d, one, v, U) ∧ v.val = pre ∧ U.val = within p r s pre.length)
      (by simp) ⟨_, _, rfl, rfl, by simp [within]⟩ ?_ ?_
    · rintro i it it' _ _ hk c y d hi n ⟨v, U, rfl, rfl, hU⟩ e
      simp only [List.length_range] at hk
      have hi : i.val = v.val.length := by simpa using hi
      obtain ⟨h1, h2, h3⟩ := hd _ hk
      simp only [List.getElem_range, family, ← hn, hk, if_true, source, ← h2, ← hU, word_of_val, set_of_val] at e
      obtain ⟨x, e1, rfl⟩ := call_ok e
      simp only [layout.summands_loop.body, n, bind_tc_ok, unc]
      simp only [bind_tc_ok, unc, slice_index_eq order i hi h1, e1]
      step as ⟨v', hv⟩
      cases one with
      | false =>
        have : lines p ≠ 1 := by simpa using ho
        simp [hv, within, this] at hU ⊢; exact hU
      | true =>
        have : lines p = 1 := by simpa using ho
        simp only [if_true]
        step as ⟨w, hw⟩
        simp only [lift, bind_tc_ok, unc, spec_ok]
        refine ⟨_, rfl, _, _, rfl, hv, ?_⟩
        have : 2 ^ dealer p r s v.val.length < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h3
        simp only [within, ‹lines p = 1›, if_true, List.length_append, List.length_singleton, List.range_succ, List.foldl_append] at hU ⊢
        simp [hU, hw, h2, Nat.shiftLeft_eq, U32.size, U32.numBits, Nat.mod_eq_of_lt (show _ < 4294967296 from this)]
    · rintro it it' _ n ⟨v, U, rfl, rfl, hU⟩
      simp only [layout.summands_loop.body, n, bind_tc_ok, unc, spec_ok]
      exact ⟨_, rfl, _, _, rfl, rfl, by simpa [mapM_length e1] using hU⟩
  unfold layout.summands
  refine spec_bind loop ?_
  rintro _ ⟨v, U, rfl, rfl, hU⟩
  have hl := mapM_length e1
  simp only [unc]
  split
  · have : lines p = 1 := ho.1 ‹_›
    simp only [this, if_true, List.range_one, List.map_cons, List.map_nil, Nat.add_zero] at e2
    obtain ⟨y, _, _, e3, e4, rfl⟩ := mapM_cons_ok e2
    obtain ⟨rfl, rfl⟩ := pure_ok e4
    simp only [family, hn, lt_irrefl, if_false, source, word_of_val] at e3
    rw [← hn, ← hU, set_of_val] at e3
    obtain ⟨x, e5, rfl⟩ := call_ok e3
    simp only [e5, bind_tc_ok, unc]
    simp at hl
    step as ⟨v', hv⟩
    simp [hv, ← hU, set_of_val]
  · have : lines p ≠ 1 := fun h => ‹¬ _› (ho.2 h)
    simp only [this, if_false, List.range_zero, List.map_nil] at e2
    obtain ⟨rfl, rfl⟩ := pure_ok e2
    simp [← hU, set_of_val]

theorem joined_spec (words : alloc.vec.Vec (alloc.vec.Vec Wire)) (set : Slice Wire) (h : words.val.length < 2 ^ 16) :
    layout.joined words set ⦃ v => lists v.val = lists words.val ++ if set.val = [] then [] else [set.val] ⦄ := by
  unfold layout.joined
  step as ⟨b, hb⟩
  split
  · simp_all
  · step with wires_to_vec as ⟨w, hw⟩
    step as ⟨v, hv⟩
    simp_all [lists]

theorem column_spec {sums : Slice (alloc.vec.Vec Wire)} {d : Usize} {out} (h : sums.val.length < 2 ^ 16)
    (e : (lists sums.val).mapM (item · d.val) c = ok (out, c')) :
    layout.placed_loop0_loop0 ⟨0#usize, sums.len⟩ sums d (alloc.vec.Vec.new Wire) ⦃ v => v.val = out ∧ c' = c ⦄ := by
  unfold layout.placed_loop0_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre d v => v.val = pre ∧ d = c) (by simp [lists]) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' v _ hk _ y d hi n ⟨rfl, rfl⟩ e
    have hi : i.val = v.val.length := by simpa using hi
    obtain ⟨h1, h2, h3⟩ := item_get e
    simp only [lists, List.length_map, List.getElem_map] at hk h1 h2
    simp only [layout.placed_loop0_loop0.body, n, bind_tc_ok, unc]
    simp only [bind_tc_ok, unc, slice_index_eq sums i hi hk]
    step as ⟨x, hx⟩
    step as ⟨v', hv⟩
    simp [hv, hx, h2, h3]
  · rintro it it' v n ⟨rfl, rfl⟩
    simp [layout.placed_loop0_loop0.body, n]

variable (W : Words64) {count : Usize} {runs : alloc.vec.Vec (Usize × Usize)} (hc : count.val < 2 ^ 16)
  (h4 : 1 ≤ runs.val.length ∧ runs.val.length ≤ 5) (hg : (pairs runs)[0]!.2 < 2 ^ 16)
include W hc h4 hg
theorem placed_runs {sums : Slice (alloc.vec.Vec Wire)} {a b : Usize} {out} (hs : sums.val.length = runs.val.length) (hb : b.val < 2 ^ 16)
    (e : (List.range' a.val (b.val - a.val)).mapM (m := Build) (fun d => do byPlace count.val (pairs runs) (← (lists sums.val).mapM (item · d))) c =
      ok (out, c')) : layout.placed c sums a b count runs ⦃ v d => v.val = out ∧ d = c' ⦄ := by
  unfold layout.placed layout.placed_loop0
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ e
    simp only [List.getElem_range', Nat.one_mul, ← hi] at e
    simp only [List.length_range'] at hk
    obtain ⟨l, c1, e1, e2⟩ := run_bind_ok e
    have hl := mapM_length e1
    simp only [layout.placed_loop0.body, n, bind_tc_ok, unc]
    step with column_spec (by omega) e1 as ⟨w, hw, hc1⟩
    subst hw hc1
    step with by_place_runs W (l := w.deref) hc (by rw [deref_val]; simpa [lists, hs] using hl) h4 hg (by rw [deref_val]; exact e2) as ⟨x, z, hx, hz⟩
    have : v.val.length < 2 ^ 16 := by omega
    step as ⟨v', hv⟩
    simp [hv, hx, hz]
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.placed_loop0.body, n]
theorem nonce_kept_runs {dithers : Slice (alloc.vec.Vec Wire)} {out} (hs : ∀ x ∈ dithers.val, x.val.length = runs.val.length)
    (hb : dithers.val.length < 2 ^ 16) (e : (lists dithers.val).mapM (byPlace count.val (pairs runs)) c = ok (out, c')) :
    layout.nonce_kept c dithers count runs ⦃ v d => v.val = out ∧ d = c' ⦄ := by
  unfold layout.nonce_kept layout.nonce_kept_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = pre) (by simp [lists]) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ e
    have hi : i.val = v.val.length := by simpa using hi
    simp only [lists, List.length_map, List.getElem_map] at hk e
    simp only [layout.nonce_kept_loop.body, n, bind_tc_ok, unc]
    simp only [bind_tc_ok, unc, slice_index_eq dithers i hi hk]
    step with by_place_runs W (l := dithers.val[v.val.length].deref) hc (by rw [deref_val]; exact hs _ (List.getElem_mem hk)) h4 hg
      (by rw [deref_val]; exact e) as ⟨x, z, hx, hz⟩
    step as ⟨v', hv⟩
    simp [hv, hx, hz]
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.nonce_kept_loop.body, n]
omit W hc h4 hg

theorem block_kept_runs {placed : Slice Wire} {m : Usize} {out} (hm : m.val ≤ placed.val.length) (hp : placed.val.length < 2 ^ 16)
    (e : (List.range (m.val / 2)).mapM (m := Build) (fun i => do Gate.keep gates [(← item placed.val (2 * i), ← item placed.val (2 * i + 1))] none) c =
      ok (out, c')) : layout.block_kept c placed m ⦃ v d => v.val = placed.val.drop m.val ++ placed.val.take m.val ++ out ∧ d = c' ⦄ := by
  unfold layout.block_kept
  step as ⟨s, hs, hs'⟩
  step with wires_to_vec as ⟨w, hw⟩
  step as ⟨s1, hs1, hs1'⟩
  step with wires_extend w s1 (by rw [hw, hs, hs1]; simp; scalar_tac) as ⟨w1, hw1⟩
  step as ⟨k, hk⟩
  have h0 : w1.val = placed.val.drop m.val ++ placed.val.take m.val := by rw [hw1, hw, hs, hs1]; simp
  unfold layout.block_kept_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, v) ∧ v.val = w1.val ++ pre) (by simp [hk]) ⟨_, rfl, by simp⟩ ?_ ?_
  · rintro i it it' _ pre hk c y d hi n ⟨v, rfl, hv⟩ e
    have hi : i.val = pre.length := by simpa using hi
    simp only [List.getElem_range, List.length_range] at e hk
    obtain ⟨h1, e⟩ := item_bind e
    obtain ⟨h2, e⟩ := item_bind e
    have : v.val.length < 2 ^ 20 := by rw [hv, h0]; simp; omega
    simp only [layout.block_kept_loop.body, n, bind_tc_ok, unc]
    step as ⟨a, ha⟩; rw [slice_index_eq placed a (by omega) h1, bind_tc_ok]
    step as ⟨a', ha'⟩
    step as ⟨b, hb⟩; rw [slice_index_eq placed b (by omega) h2, bind_tc_ok]
    rw [Gate.keep, vec_eq' (v := alloc.slice.Slice.into_vec (Array.make 1#usize [(placed.val[2 * pre.length], placed.val[2 * pre.length + 1])]).to_slice)
      (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val])] at e
    dsimp only [gates] at e
    simp only [lift, bind_tc_ok, unc, e]
    step as ⟨v', hv'⟩
    simp [hv', hv]
  · rintro it it' _ n ⟨v, rfl, hv⟩
    simp [layout.block_kept_loop.body, n, hv, h0]

theorem opened_runs {p : Profile} {r : Roles} {placed : Slice Wire} {out} (hp : Row p) (hr : IsRoles p r)
    (e : (List.range 3).mapM (m := Build) (fun e => do «open» ⟨Batch.Build.vec [], some (← item placed.val e), none⟩ (if p.slots.val = 1 then
      setOf' (narrow r.signers.val r.preparers.val e) else r.preparers.val)) c = ok (out, c')) :
    layout.opened c p r placed ⦃ v d => v.val = out ∧ d = c' ⦄ := by
  unfold layout.opened layout.opened_loop
  refine sim_mapM stepsSize _ _ _ _ _ e (fun pre c s => ∃ v, s = (c, r, v) ∧ v.val = pre) (by simp) ⟨_, rfl, rfl⟩ ?_ ?_
  · rintro i it it' _ _ hk c y d hi n ⟨v, rfl, rfl⟩ e
    have hi : i.val = v.val.length := by simpa using hi
    simp only [List.getElem_range, List.length_range] at e hk
    obtain ⟨h1, e⟩ := item_bind e
    obtain ⟨x, e1, rfl⟩ := call_ok e
    simp only [layout.opened_loop.body, n, bind_tc_ok, unc]
    simp only [bind_tc_ok, unc, slice_index_eq placed i hi h1, linear_eq]
    split
    · have : p.slots.val = 1 := by scalar_tac
      step as ⟨U, hU⟩
      rw [if_pos this, panel_word U (hi ▸ hU)] at e1
      simp only [e1, bind_tc_ok, unc]
      step as ⟨v', hv⟩
      simp [hv]
    · have : p.slots.val ≠ 1 := by scalar_tac
      rw [if_neg this, set_of_val] at e1
      simp only [e1, bind_tc_ok, unc]
      step as ⟨v', hv⟩
      simp [hv]
  · rintro it it' _ n ⟨v, rfl, rfl⟩
    simp [layout.opened_loop.body, n]

theorem outputs_runs {kept : alloc.vec.Vec Wire} {u} (e : kept.val.forM (fun w => act (Program.output · w)) c = ok (u, c')) :
    layout.fresh_loop1 ⟨0#usize, kept.len⟩ c kept ⦃ d => d = c' ⦄ := by
  obtain ⟨out, e⟩ := forM_mapM e
  unfold layout.fresh_loop1
  refine sim_mapM stepsSize _ _ _ _ _ e (fun _ c s => s = c) (by simp) rfl ?_ ?_
  · rintro i it it' _ pre hk c y d hi n rfl e
    obtain ⟨x, e1, rfl⟩ := act_ok e
    simp [layout.fresh_loop1.body, n, index_eq kept i (by simpa using hi) hk, e1]
  · rintro it it' _ n rfl
    simp [layout.fresh_loop1.body, n]

end Refine.NunatakCores.Proof.Lay
