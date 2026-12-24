import Refine.Serac.Proof.Coordinator.Sums.Walk
import Refine.NunatakCores.Proof.Coordinator.Sums.Tags
import Refine.SeedEngine.Proof.Prime
/-! # The sum D and the private sums of the tags -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof
open Refine.NunatakCores (block)
open Refine.NunatakCores.Proof.Coord.Sums (map_loop ext_nats nats_get unpackQ_lt get_lt is_ok_spec)
open Refine.NunatakCores (toward)
open Refine.NunatakCores.Proof.Coord.Sums (Pair good termF termK AllRedF el Before Tagging)
variable {p : Profile} {S : ℕ}

theorem stageEnd_spec (W : Words64) (parts : Parts) (j : Usize) (h : Row p) (hp : parts.val.map part = blocks p S) (hj : j.val < 32)
    {β : Type} {k : Usize → Result β} {post : β → Prop} (hk : ∀ m : Usize, m.val = stageEnd p S j.val → m.val ≤ 4416 → k m ⦃ post ⦄) :
    (do let i ← coordinator.opens parts j; let m ← seed_engine.wire.bytes i 23#usize; k m) ⦃ post ⦄ := by
  have := h.cores.block_eq
  have := opened_le (S := S) h j.val
  refine spec_bind (opens_spec parts j h hp hj) fun n hn => spec_bind (bytes_spec W n _ (by omega) (by simp)) fun m hm => ?_
  have hm : m.val = stageEnd p S j.val := by rw [hm, hn]; rfl
  exact hk m hm (by rw [hm, stageEnd]; omega)

theorem add_mask_spec (W : Words64) (d : U64) (parts : Parts) (j : Usize) (a : Slice U8) (h : Row p) (hp : parts.val.map part = blocks p S)
    (hj : j.val < 32) (ha : stageEnd p S j.val + 7 ≤ a.val.length) (hd : d.val < wideP) :
    coordinator.add_mask d parts j a ⦃ r d' => match unpackP 1 (((bytes a.val).drop (stageEnd p S j.val)).take 7) with
      | some l => r = .Ok () ∧ d'.val = (d.val + l[0]!) % wideP
      | none => r = .Err .Malformed ∧ d' = d ⦄ := by
  unfold coordinator.add_mask
  refine stageEnd_spec W parts j h hp hj fun m hm _ => ?_
  have := @usize_big
  step as ⟨i, hi⟩
  step as ⟨b, eb⟩
  step with takeP_spec W b 1#usize (by simp) as ⟨r, hr⟩
  rw [eb, hi, hm, List.slice, bytes_take, bytes_drop, Nat.add_sub_cancel_left] at hr
  rcases Take.cases hr with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on, e]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, e]
  have vl : v.val.length = 1 := by rw [← unpackP_length e, ← hv, nats_length]
  step as ⟨x, hx⟩
  have ex : l[0]! = x.val := by rw [← hv, nats_get, hx, getElem!_pos v.val 0 (by omega)]
  have lx : x.val < wideP := unpackP_lt e _ (hv ▸ List.mem_map.2 ⟨x, hx ▸ List.getElem_mem _, rfl⟩)
  step with addP_spec d x hd lx as ⟨y, hy⟩
  rw [ex, ← Nat.mod_eq_of_lt hy.1]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by push_cast; exact hy.2)

theorem masked_spec (W : Words64) (parts : Parts) (signers : Slice Usize) (answers : Messages) (g : ℕ → ℕ) (h : Row p)
    (hp : parts.val.map part = blocks p S) (ha : Heard S g signers answers) (hg : ∀ j, stageEnd p S j + 7 ≤ g j) :
    coordinator.masked parts signers answers ⦃ r => Matches (fun d b => d.val < wideP ∧ pack 49 [d.val] = b) r
      (orElse .Malformed (maskReply p S (strings answers.val))) ⦄ := by
  unfold coordinator.masked coordinator.masked_loop
  have pos : 0 < wideP := wideP_prime.pos
  let rd (a : ℕ × Bytes) := unpackP 1 ((a.2.drop (stageEnd p S a.1)).take 7)
  let I (k : ℕ) (s : U64 × Bool) : Prop := s.1.val < wideP ∧ match (((listed S).zip (strings answers.val)).take k).mapM rd with
    | some all => s.2 = true ∧ s.1.val = (all.map (·[0]!)).sum % wideP
    | none => s.2 = false
  refine spec_bind (index_loop _ I (I answers.len.val) _ _ _ (by simp) ⟨pos, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, good⟩ hk e ⟨h1, h3⟩
    obtain ⟨k1, k2, k3, k4⟩ := ha.at (k := k.val) (by simpa using hk)
    have hk : k.val < answers.val.length := by simpa using hk
    simp only [coordinator.masked_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨a, ea⟩
    subst hj ea
    refine spec_bind (add_mask_spec W s parts _ _ h hp k2 (by rw [deref_val, k3]; exact hg _) h1) ?_
    rintro ⟨r, s'⟩ hr
    step with is_ok_spec as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    simp only [deref_val] at hr
    simp only [I, k4, List.mapM_append, List.mapM_cons, List.mapM_nil, rd] at h3 ⊢
    split at hr <;> rename_i er <;> obtain ⟨rfl, hr⟩ := hr
    · refine ⟨hr ▸ Nat.mod_lt _ pos, ?_⟩
      rw [er, hc.2 rfl]
      split at h3 <;> rename_i e3 <;> rw [e3]
      · simp [h3.1, hr, h3.2]
      · simp [h3]
    · have : c = false := by cases c <;> simp_all
      subst hr
      refine ⟨h1, ?_⟩
      rw [er, this]
      split at h3 <;> rename_i e3 <;> simp [e3]
  · rintro it it' ⟨s, good⟩ e hI
    simp only [coordinator.masked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨s, good⟩ ⟨h1, h3⟩
    dsimp only at h1 h3 ⊢
    rw [heard_all] at h3
    unfold maskReply
    split at h3 <;> rename_i e3
    · obtain ⟨rfl, h3⟩ := h3
      exact (spec_ok _).2 (Take.accept (congrArg (Option.map _) e3) ⟨h1, by rw [h3]⟩)
    · subst h3
      exact (spec_ok _).2 (Take.refuse (congrArg (Option.map _) e3))

theorem add_tag_eq : coordinator.add_tag = nunatak_cores.coordinator.add_tags := rfl
theorem write_eq : coordinator.tags_loop1 = nunatak_cores.coordinator.tags_loop1 := rfl

theorem add_tags_spec (W : Words64) (t : ℕ) (b : ℕ → ℕ → Bytes) (s : alloc.vec.Vec Pair) (g : Bool) (j : Usize) (terms : Slice U8)
    (hj : j.val < t) (ht : 64 * (t - 1) ≤ terms.val.length)
    (hb : ∀ v, b j.val v = ((bytes terms.val).drop (64 * if v < j.val then v else v - 1)).take 64) (h : Tagging t b j.val 0 (s, g)) :
    coordinator.add_tags s.slice j terms ⦃ c s' => Tagging t b (j.val + 1) 0 (⟨s'⟩, g && c) ⦄ := by
  unfold coordinator.add_tags coordinator.add_tags_loop
  have l0 : s.slice.val.length = t := h.2.1
  step as ⟨n, hn⟩
  have hn : n.val + 1 = t := by scalar_tac
  refine index_loop _ (fun o (x : Slice Pair × Bool) => Tagging t b j.val o (⟨x.1⟩, g && x.2)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · rintro o it it' ⟨x, c⟩ ho e h
    have := terms.property
    have := s.slice.property
    simp only [coordinator.add_tags_loop.body, e, bind_tc_ok]
    have pick : (if o < j then ok o else o + 1#usize : Result Usize) ⦃ v => v.val = if o.val < j.val then o.val else o.val + 1 ⦄ := by
      split
      · simp_all
      · step as ⟨v, hv⟩; rw [if_neg (by scalar_tac), hv]
    step with pick as ⟨v, hv⟩
    step as ⟨y, ey⟩
    step as ⟨u, eu⟩
    have l1 : x.val.length = t := h.2.1
    rw [add_tag_eq]
    step with NunatakCores.Proof.Coord.Sums.add_tags_spec W x v u (by split at hv <;> omega) (by rw [eu]; simp; omega) h.1 as
      ⟨r, s2, r1, r2, r3, r4⟩
    step with is_ok_spec as ⟨d, hd⟩
    have eb : (bytes u.val).take 64 = b j.val v.val := by
      rw [eu, hb, bytes_drop, ey]
      congr 3; split at hv <;> split <;> omega
    rw [eb] at r3 r4
    exact ⟨_, rfl, Bool.and_assoc .. ▸ h.next hj (by omega) hv r1 (r2.trans l1) (hd.trans r3) r4⟩
  · rintro it it' ⟨x, c⟩ e h
    simp only [coordinator.add_tags_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.congr fun j' a v c => ?_⟩
    unfold Before; split <;> split <;> omega

theorem tags_spec (W : Words64) (parts : Parts) (signers : Slice Usize) (answers : Messages) (g : ℕ → ℕ) (h : Row p)
    (hp : parts.val.map part = blocks p S) (ha : Heard S g signers answers) (ht : 0 < answers.val.length)
    (hg : ∀ j, stageEnd p S j + 7 + 64 * (answers.val.length - 1) ≤ g j) :
    coordinator.tags parts signers answers ⦃ r => Matches (fun v l => strings v.val = l) r
      (orElse .Malformed (tagReplies p S (strings answers.val))) ⦄ := by
  unfold coordinator.tags coordinator.tags_loop0
  step with alloc.vec.from_elem_spec (BuiltinClone Pair) (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO) answers.len rfl as ⟨s0, hs0, _⟩
  step with alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU8) (alloc.vec.Vec.new U8) answers.len (vec_clone _) as ⟨o0, ho0, _⟩
  unfold tagReplies
  generalize hD : (((listed S).zip (strings answers.val)).map fun a => a.2.drop (stageEnd p S a.1 + 7)) = D
  have hn : D.length = answers.val.length := by simp [← hD, strings, ha.count.1]
  refine spec_bind (index_loop _ (fun j => Tagging answers.val.length (toward D 0) j 0)
    (Tagging answers.val.length (toward D 0) answers.val.length 0) _ _ _ (by simp) ?_ ?_ ?_) ?_
  · refine ⟨fun x hx => ?_, by simp [hs0], by simp [Before], fun _ v hv => ?_⟩
    · rw [hs0] at hx; rw [List.eq_of_mem_replicate hx]; exact isF_zero.1
    · simp [hs0, Before, hv, el, isF_zero.2]
  · rintro k it it' ⟨s, c⟩ hk e hT
    obtain ⟨k1, k2, k3, k4⟩ := ha.at (k := k.val) (by simpa using hk)
    have hk : k.val < answers.val.length := by simpa using hk
    have := @usize_big
    simp only [coordinator.tags_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    step as ⟨j, hj⟩
    subst hj
    refine stageEnd_spec W parts _ h hp k2 fun m hm _ => ?_
    have := hg signers.val[k.val].val
    step as ⟨i, hi⟩
    step as ⟨a, ea⟩
    subst ea
    step as ⟨u, eu⟩
    have eD : D[k.val]! = bytes u.val := by
      have := congrArg (·[k.val]?) k4
      rw [List.getElem?_take, if_pos (by omega), List.getElem?_append_right (by simp)] at this
      simp only [List.length_take, List.length_zip, strings_length, ← ha.count.1, min_self, Nat.min_eq_left hk.le, Nat.sub_self] at this
      rw [List.getElem!_eq_getElem?_getD, ← hD, List.getElem?_map, this, eu, bytes_drop, hi, hm]; rfl
    step with add_tags_spec W _ _ s c k u hk (by rw [eu]; simp; omega) (fun v => by rw [toward, eD, Nat.zero_add]) hT as ⟨d, s', h'⟩
    exact ⟨_, rfl, h'⟩
  · rintro it it' ⟨s, g⟩ e h
    simp only [coordinator.tags_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨s, g⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    rw [write_eq]
    step with NunatakCores.Proof.Coord.Sums.write_spec W s o0 answers.len (by simpa using h2) h1 ho0 as ⟨o, ho⟩
    have all : ∀ j < answers.val.length, ∀ v, Before answers.val.length 0 j v ↔ v ≠ j := fun j hj v => by simp [Before, hj]
    have iff : g = true ↔ ∀ j < answers.val.length, ∀ v < answers.val.length, v ≠ j → good (toward D 0 j v) :=
      h3.trans (forall₂_congr fun j a => forall₂_congr fun v _ => by rw [all j a])
    unfold tagSums
    simp only [hn]
    split
    · rename_i gt
      refine (spec_ok _).2 (Take.accept (if_pos (iff.1 gt)) ?_)
      rw [strings_eq, ho]
      refine List.ext_getElem? fun v => ?_
      by_cases hv : v < answers.val.length
      · rw [List.getElem?_map, h4 gt v hv, List.getElem?_map, List.getElem?_range hv,
          show (Finset.range answers.val.length).filter (Before answers.val.length 0 · v) = (Finset.range answers.val.length).erase v by
            ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
            exact ⟨fun ⟨a, c⟩ => ⟨((all j a v).1 c).symm, a⟩, fun ⟨c, a⟩ => ⟨a, (all j a v).2 c.symm⟩⟩]
        simp [Prod.fst_sum, Prod.snd_sum, termF, termK]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rename_i gt
      exact (spec_ok _).2 (Take.refuse (if_neg fun c => gt (iff.2 c)))

end Refine.Serac.Proof.Coord
