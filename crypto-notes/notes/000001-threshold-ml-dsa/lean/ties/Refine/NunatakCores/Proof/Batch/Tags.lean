import Refine.NunatakCores.Proof.Batch.Tags.Cells
import Refine.NunatakCores.Proof.Batch.Tags.Factors
import Refine.NunatakCores.Proof.Batch.Tags.Forms
/-! # The tags over K -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open seed_engine (run.Run)
open Refine.SeedEngine.Batch.Proof (cell_spec)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : run.Run} {x x' : Party}
open Refine.SeedEngine.Proof

/-- The lists E k s one after another, up to number i = k S + s. -/
def upTo (S : ℕ) (E : ℕ → ℕ → List K) (i : ℕ) : List K := (List.range i).flatMap fun i => E (i / S) (i % S)
theorem upTo_succ (S : ℕ) (E : ℕ → ℕ → List K) (i : ℕ) : upTo S E (i + 1) = upTo S E i ++ E (i / S) (i % S) := by
  simp [upTo, List.range_succ]
theorem upTo_prefix (S : ℕ) (E : ℕ → ℕ → List K) {i j : ℕ} (h : i ≤ j) : upTo S E i <+: upTo S E j := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact upTo_succ S E _ ▸ ih.trans (List.prefix_append ..)
section
variable {S : ℕ} {E : ℕ → ℕ → List K} {wd : ℕ → ℕ} (h0 : wd 0 = 0) (mono : Monotone wd) (hE : ∀ k s, (E k s).length = wd (s + 1) - wd s)
include h0 mono hE
theorem upTo_length (k s : ℕ) (hs : s ≤ S) : (upTo S E (k * S + s)).length = wd S * k + wd s := by
  have step (k : ℕ) (h : (upTo S E (k * S)).length = wd S * k) (s : ℕ) (hs : s ≤ S) : (upTo S E (k * S + s)).length = wd S * k + wd s := by
    induction s with
    | zero => rw [Nat.add_zero, h, h0, Nat.add_zero]
    | succ s ih =>
      have := mono (Nat.le_succ s)
      rw [← Nat.add_assoc, upTo_succ, List.length_append, ih (by omega), hE, Nat.mul_comm k, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      simp only [Nat.succ_eq_add_one] at this
      omega
  refine step k ?_ s hs
  induction k with
  | zero => simp [upTo]
  | succ k ih => rw [Nat.succ_mul, step k ih S le_rfl, Nat.mul_succ]
theorem upTo_part {n k s : ℕ} (hk : k < n) (hs : s < S) : ((upTo S E (n * S)).drop (wd S * k + wd s)).take (wd (s + 1) - wd s) = E k s := by
  obtain ⟨t, e⟩ := upTo_prefix S E (show k * S + s + 1 ≤ n * S by have := Nat.mul_le_mul_right S hk; rw [Nat.succ_mul] at this; omega)
  rw [← e, upTo_succ, ← upTo_length h0 mono hE k s hs.le, List.append_assoc, List.drop_left, Nat.mul_comm k, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs, Nat.add_zero k, ← hE k s, List.take_left]
end

theorem bit_tags_spec (W : Words64) (hs : FitShare sh) (h : Prepares sh b y) (e : bitTags sh sh.group.profile y = .ok y') :
    batch.Batch.bit_tags b sh ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  have H := h.layout.2
  have hp := H.row
  have h64 := H.accepts.2.1
  have L := h.live W
  have M := Copy.usize_max W
  have hb := hp.block_eq
  have hw := hp.words_le
  have hk := hp.slots_le
  have hf := hp.f_le
  have hn := hp.n_le
  simp only [bitTags, bind_ok, pure_ok] at e
  obtain ⟨Ws, e1, x', e2, rfl⟩ := e
  obtain ⟨-, a2⟩ := mapM_ok e1
  rw [List.length_range] at a2
  generalize hE : (fun k s => bar (List.range (4 * (sh.group.profile.stages.val * placesIn sh.group.profile 1 s)))
    ((Ws[s]!.flatMap fun d => (d.drop (k * (sh.group.profile.stages.val * placesIn sh.group.profile 1 s))).take
      (sh.group.profile.stages.val * placesIn sh.group.profile 1 s))[·]!)) = E
  have step (s : ℕ) : words sh.group.profile (s + 1) - words sh.group.profile s =
      (4 * (sh.group.profile.stages.val * placesIn sh.group.profile 1 s) + 255) / 256 := by
    rw [words_succ, Nat.add_sub_cancel_left]; rfl
  have lE (k s : ℕ) : (E k s).length = words sh.group.profile (s + 1) - words sh.group.profile s := by rw [step, ← hE]; simp [bar]
  have len := upTo_length (S := sh.group.profile.slots.val) (words_zero _) (words_mono _) lE
  unfold batch.Batch.bit_tags
  rw [h.layout.1]
  have ec : y.layout.from.len.val = attempts y.order := by simp [H.from_length.1]
  generalize y.layout.from.len = count at ec
  refine spec_bind (small_spec hp) fun sm hsm => ?_
  refine spec_bind (words_spec W hp) fun wd hwd => ?_
  refine spec_bind (Batch.Proof.members_spec _) fun signers hS => ?_
  refine spec_bind (powers_spec sm hsm) fun z hz => ?_
  have wl : wd.val.length = sh.group.profile.slots.val + 1 := by simpa [nats] using congrArg List.length hwd
  have word (i : Usize) (hi : i.val ≤ sh.group.profile.slots.val) : alloc.vec.Vec.index_usize wd i ⦃ a => a.val = words sh.group.profile i.val ⦄ := by
    refine spec_mono (cell_spec wd i (by omega)) fun a ha => ?_
    rw [ha, ← nats_get, hwd, getElem!_pos _ _ (by simp; omega)]
    simp
  rw [alloc.vec.Vec.index_slice_index]
  refine spec_bind (word _ le_rfl) fun all hall => ?_
  have cap : all.val * count.val ≤ 33 * 64 := Nat.mul_le_mul (by omega) (by omega)
  have cap' : count.val * sh.group.profile.slots.val ≤ 64 * 9 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨c0, _⟩
  step as ⟨packed, hpk⟩
  step as ⟨n, en⟩
  refine spec_bind (Pₘ := fun v : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K) =>
    elsK v.val.val = upTo sh.group.profile.slots.val E n.val) ?_ fun pk epk => ?_
  · unfold batch.Batch.bit_tags_loop0
    refine index_loop _ (fun i v => elsK v.val.val = upTo sh.group.profile.slots.val E i) _ _ _ _ (by simp)
      (by simp [hpk, elsK, upTo, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro i it it' v hi e hv
      simp only [batch.Batch.bit_tags_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step as ⟨k, ek⟩
      step as ⟨s, es⟩
      have sl : s.val < sh.group.profile.slots.val := es ▸ Nat.mod_lt _ (by omega)
      have kl : k.val < attempts y.order := by rw [ek, ← ec]; exact (Nat.div_lt_iff_lt_mul (by omega)).2 (en ▸ hi)
      have m1 := words_mono sh.group.profile (Nat.le_succ s.val)
      have m2 := words_mono sh.group.profile (show s.val + 1 ≤ sh.group.profile.slots.val from sl)
      have st := step s.val
      have pl : placesIn sh.group.profile 1 s.val ≤ block sh.group.profile := inSlot_length ..
      have nl : sh.group.profile.stages.val * placesIn sh.group.profile 1 s.val ≤ 1536 := hb.1 ▸ Nat.mul_le_mul_left _ pl
      simp only [Nat.succ_eq_add_one] at m1
      rw [← alloc.vec.Vec.index_slice_index]
      refine spec_bind (slot_at H s sl) fun l hl => ?_
      subst hl
      step as ⟨s1, e3⟩
      refine spec_bind (word s1 (by omega)) fun a1 e4 => ?_
      refine spec_bind (word s (by omega)) fun a0 e5 => ?_
      rw [e3] at e4
      step as ⟨a3, e6⟩
      step as ⟨ln, e7⟩
      refine spec_bind (count_at H sl) fun c e8 => ?_
      rw [← e8] at nl
      step as ⟨nn, e9⟩
      rw [e8] at e9 nl
      have ew := a2 s.val sl
      rw [getElem!_pos (List.range _) _ (by simpa using sl), List.getElem_range] at ew
      have tot : lanes sh.group.profile y.order 1 s.val = attempts y.order * nn.val := by rw [e9, lanes, if_neg (by decide), Nat.mul_assoc]
      have t2 : attempts y.order * nn.val ≤ 64 * 1536 := Nat.mul_le_mul h64 (by omega)
      refine spec_bind (joined_planes L _ sm.m k nn ln (hsm.2.1.trans H.deg_eq.symm) (by rcases hsm with ⟨c | c | c, d, -⟩ <;> omega)
        (H.upper sl).w.1 ew (tot ▸ Nat.mul_le_mul_right _ kl) (by omega) (by omega) (by omega)) fun u ⟨u1, u2⟩ => ?_
      step as ⟨cn, e10⟩
      have vl : v.val.val.length < 2 ^ 32 := by
        have := (upTo_prefix sh.group.profile.slots.val E (show i.val ≤ count.val * sh.group.profile.slots.val + 0 by omega)).length_le
        rw [← hv, len _ _ (by omega), words_zero, elsK, List.length_map, ← hall] at this
        omega
      refine spec_bind (packs_spec W sm.m ln cn z v u hsm.1 hsm.2.1 hz (n := 4 * nn.val) (by omega) (by omega) (by omega) vl u1 u2) fun v' ev => ?_
      exact (spec_ok _).2 ⟨_, rfl, by rw [ev, hv, upTo_succ, ← ek, ← es, ← hE, e9]⟩
    · intro it it' v e hv
      simp only [batch.Batch.bit_tags_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  have pl : pk.val.val.length = words sh.group.profile sh.group.profile.slots.val * count.val := by
    have := len count.val 0 (by omega)
    rwa [Nat.add_zero, ← en, ← epk, words_zero, Nat.add_zero, elsK, List.length_map] at this
  have hT : signers.val.length = T sh.group.profile := by rw [← nats_length, hS, Proof.listed_length]; exact H.roles.1.1.1
  refine spec_bind (Pₘ := fun r' => Live r' x' ∧ Still y.x x') ?_ fun r' ⟨L', s'⟩ => ?_
  · unfold batch.Batch.bit_tags_loop1
    rw [tagged, ← show signers.len.val = _ from hT] at e2
    refine each_loop _ (fun _ r a => Live r a ∧ Still y.x a) _ _ b.run e2 ⟨L, .refl _⟩ ?_ ?_
    · rintro v it it' r1 a a' hv e ⟨L1, s1⟩ ea
      have hv : v.val < T sh.group.profile := hT ▸ hv
      simp only [batch.Batch.bit_tags_loop1.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      refine spec_bind (tags_of_spec W sh y.layout.roles v hs H.roles.1 (by unfold T at hv; omega)) fun t ht => ?_
      rw [← tagPanel_bit] at ht
      split
      · rename_i c
        rw [if_pos (ht.1 c)] at ea
        refine spec_bind (cell_spec _ v (H.tags.1 ▸ hv)) fun g eg => ?_
        obtain ⟨⟨q1, -, -, -, q5, -⟩, -⟩ := (H.tags.2 v.val (H.tags.1 ▸ hv)).2
        rw [← getElem!_pos y.layout.tags.val v.val, ← eg] at q1 q5
        rw [← eg] at ea
        refine spec_bind (cell_spec signers v (by omega)) fun j ej => ?_
        have ej : j.val = signer y.layout.roles v.val := by rw [ej, ← nats_get, hS, signer]
        have jn : j.val < sh.group.profile.n.val := by
          have m : j.val ∈ listed y.layout.roles.signers.val := by
            rw [ej, signer, getElem!_pos _ _ (by rw [← hS, nats_length]; omega)]; exact List.getElem_mem _
          have m := (mem_members.1 (H.roles.1.1.2.2.1 (Proof.mem_listed.1 m))).2
          exact (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit m).trans_lt H.roles.1.1.2.2.2)
        have kl := hs.bitTags
        have k2 : all.val * j.val + all.val ≤ sh.bit_tags.val.length := by
          rw [kl, allWords, ← hall, ← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ jn
        have k3 : all.val * j.val ≤ 33 * 32 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨o, eo⟩
        step as ⟨key, k4, k5⟩
        refine spec_bind (zeroize.Zeroizing.deref_spec ..) fun pv epv => ?_
        subst epv
        refine spec_bind (bit_forms_spec L1 g.bits.1 key _ _ count (S := sh.group.profile.slots.val) (wd := words sh.group.profile) (E := E)
          (s1.1 ▸ q1) (by rw [s1.1, H.accepts.1.2.1.2.2]) (by omega) (by rwa [deref_val]) (words_mono _)
          (by rw [k4, List.length_drop]; omega) (by omega) (by omega) (by rwa [deref_val]) fun k hk s hs => by
            rw [deref_val, epk, en]; exact upTo_part (words_zero _) (words_mono _) lE hk hs) fun fo efo => ?_
        have ef : fo.val.length = attempts y.order := by simpa [elsK, ec] using congrArg List.length efo
        refine spec_bind (hand_k_spec L1 g.bits.1 fo (x' := a') ?_ ef) fun r2 L2 => (spec_ok _).2 ⟨_, rfl, L2, s1.trans (hand_still ea)⟩
        rw [← ea, efo, s1.1, s1.2.1, q5, k4, eo, hall, ej, ec, ← hE]
        simp only [elsK, List.map_drop, List.drop_drop]
      · rename_i c
        rw [if_neg fun d => c (ht.2 d), pure_ok] at ea
        exact (spec_ok _).2 ⟨_, rfl, ea ▸ L1, ea ▸ s1⟩
    · rintro it it' r1 e ⟨L1, s1⟩
      simp only [batch.Batch.bit_tags_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, L1, s1⟩
  · have k := h.with L' s'
    exact (spec_ok _).2 ⟨⟨k.run, ⟨rfl, k.layout.2⟩, k.rank, k.nonce, k.core, k.carried, k.g, k.own, k.masks, k.joint, k.difference⟩, rfl, rfl, s'⟩

end Refine.NunatakCores.Prep
