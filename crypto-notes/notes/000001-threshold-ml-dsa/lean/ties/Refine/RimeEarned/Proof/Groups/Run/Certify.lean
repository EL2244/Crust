import Refine.RimeEarned.Proof.Groups.Run.State
import Refine.RimeEarned.Proof.Groups.Records
/-! # Round 5 -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
variable {x : groups.run.KeyGen} {u : Run}
theorem pair_keys_call (h : IsDesc x.d u.d) (hi : x.i.val = u.k.i ∧ u.k.i < u.d.ρ.N) (hr : Roots x u) (kid : Array U8 64#usize) :
    groups.run.KeyGen.pair_keys x kid ⦃ r => r.val.length = u.d.ρ.N ∧ ∀ j < u.d.ρ.N, j ≠ u.k.i →
      bytes (r.val[j]!).val = first (Hk "pair" [bytes kid.val, le 8 (2 ^ u.k.i ||| 2 ^ j), u.root j]) 32 ⦄ := by
  unfold groups.run.KeyGen.pair_keys
  refine spec_bind (n_call h) fun n ⟨hn, n1, n2⟩ => spec_bind (Signed.rows_spec _ (fun _ => rfl) _ _) fun v lv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (n_call h) fun n' ⟨hn', _⟩ => ?_
  step as ⟨e, he⟩
  unfold groups.run.KeyGen.pair_keys_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Array U8 32#usize)) => r.val.length = u.d.ρ.N ∧ ∀ a < k, bytes (r.val[other u.k.i a]!).val =
    first (Hk "pair" [bytes kid.val, le 8 (2 ^ u.k.i ||| 2 ^ other u.k.i a), u.root (other u.k.i a)]) 32) _ _ _ _ (by simp)
    ⟨by omega, by simp⟩ ?_ ?_
  · rintro a it it' y ha en ⟨a1, a2⟩
    have ha : a.val < u.d.ρ.N - 1 := by omega
    have lt := other_lt (i := u.k.i) ha
    unfold groups.run.KeyGen.pair_keys_loop.body
    simp only [en, bind_tc_ok, lift, Array.to_slice_mut, whole_index, Std.uncurry_apply_pair]
    refine spec_bind (hk_spec _ "pair" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
      spec_bind (pair_call x (by omega) a (by omega)) fun p hp => spec_bind (named_call p) fun nm hnm => spec_bind (h1.with _) fun x2 h2 =>
      spec_bind (vec_index _ a (by rw [hr.1]; exact ha)) fun rt hrt => spec_bind (h2.with _) fun x3 h3 => spec_bind (secret_call h3 _) fun key hk =>
      spec_bind (other_call x a (by omega)) fun j hj => ?_
    rw [hi.1] at hj hp
    simp only [List.nil_append, List.cons_append, Array.val_to_slice, hnm, hp, hrt, hr.2 _ ha] at hk
    refine spec_bind (Signed.vec_write y j (by omega)) fun ⟨o, back⟩ ⟨_, hback⟩ =>
      spec_bind (copy_into o (arr_bytes hk) (arr_length hk)) fun t ht => (spec_ok _).2 ⟨_, rfl, by simp [hback, a1], fun c hc => ?_⟩
    rw [hback, hj, get_set _ _ _ _ (by omega)]
    split_ifs with z
    · rw [z]; exact ht
    · exact a2 c (lt_of_le_of_ne (by omega) fun q => z (by rw [q]))
  · rintro it it' y en ⟨a1, a2⟩
    unfold groups.run.KeyGen.pair_keys_loop.body
    simp only [en, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun j hj ne => ?_⟩
    have : j ∈ (List.range (u.d.ρ.N - 1)).map (other u.k.i) := by
      rw [← others_eq hi.2, List.nodup_range.mem_erase_iff]; exact ⟨ne, List.mem_range.2 hj⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 this
    exact a2 a (by rw [List.mem_range] at ha; omega)
theorem shows (C : Laws φ) (y : groups.run.Certified) (c : Certified) (hk : bytes y.kid.val = c.kid) (hi : y.i.val = c.i)
    (hs : bytes y.string.val = c.string) (hl : c.string.length ≤ 2 ^ 20) (hm : bytes y.message.val = c.signature) : Shows φ y c := by
  have := usize_big
  have := length_of hs
  refine ⟨(spec_ok _).2 hk, (spec_ok _).2 hi, (spec_ok _).2 hm, fun host => ?_⟩
  unfold groups.run.Certified.impl.string Certified.filed groups.store.SEAL
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_bytes (arr_bytes rfl) (arr_bytes (zeros_bytes _))) fun b hb => gate (by rw [hb]; exact not_not.symm) rfl fun _ => ?_
  step as ⟨n, hn⟩
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (extend_bytes (x := []) rfl (deref_bytes hs) (by simp; omega)) fun v hv =>
    spec_bind (seal_spec C host _ v (by have := length_of hv; simp at this ⊢; omega)) fun w hw => (spec_ok _).2 ((spec_ok _).2 ?_)
  rw [hv, show groups.public.OF_RUN.val = 1 by unfold groups.public.OF_RUN; rfl] at hw
  exact deref_bytes hw
theorem certify_call (C : Laws φ) (h : After4 x u) (b : Slice U8) :
    groups.run.KeyGen.certify x b ⦃ (Gives (Shows φ) · (u.certify φ (bytes b.val))) ⦄ := by
  have h3 := h.desc.cls.three
  have nums := h3.nums
  have np : NeZero prime := ⟨by decide⟩
  have hi := h.party
  unfold groups.run.KeyGen.certify Run.certify
  refine spec_bind (record_call h.desc x.sid x.rho x.salt _ b (by rw [deref_val, length_of h.listed.1, h.listed.2])) fun r hr => ?_
  rw [deref_val, h.sid, h.rho, h.salt, h.listed.1] at hr
  refine try_then hr residual_err fun v record _ ⟨ev, lv⟩ => ?_
  refine spec_bind (kid_call _) fun kid hk => spec_bind (run_inner h.desc _) fun r1 hr1 => ?_
  rw [deref_bytes ev] at hk hr1
  refine try_then hr1 residual_err fun rx y _ ⟨hy, ey⟩ => spec_bind (pair_keys_call h.desc hi h.roots kid) fun ps ⟨p1, p2⟩ => ?_
  have body : HasBody ⟨ps, x.seeds, x.share, x.drawn⟩ u.k
      (fun j => first (Hk "pair" [bytes kid.val, le 8 (2 ^ u.k.i ||| 2 ^ j), u.root j]) 32) fun p => (u.share p).val :=
    ⟨by rw [h.row]; exact ⟨p1, p2⟩, h.own, by rw [h.row]; exact h.shared, h.share, fun p _ => by
      have := ZMod.val_lt (u.share p); have : prime < 2 ^ 20 := by decide
      omega⟩
  refine spec_bind (write_spec hy (by rw [ey, h.row]) x.i (by rw [h.row]; exact hi) body) fun w1 ⟨e1, l1⟩ => ?_
  have l1 : w1.val.length = storeLen u.k.ρ := l1
  have sl : storeLen u.k.ρ ≤ 2 ^ 19 := by rw [h.row, storeLen]; omega
  have lr := length_of ev
  refine spec_bind (string_call kid x.i (by omega) _ _ (by simp only [Slice.length, deref_val]; omega)) fun s hs =>
    spec_bind (certifies_call kid x.i (by omega)) fun m hm =>
    spec_bind (C.sign _ _ _ x.hedge (by rw [Slice.length, length_of context_val]; decide)) fun o ⟨o1, o2⟩ => ?_
  rw [h.identity, context_val, deref_val, hm, h.hedge, hi.1, hk] at o2
  rw [deref_val, deref_val, ev, e1, hi.1, hk, h.drawn] at hs
  rw [← o2]
  rcases o with _ | sig
  · exact (spec_ok _).2 rfl
  · simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 (shows C _ _ hk (by rw [← hi.1]; exact cast16 _ (by omega)) hs ?_ rfl)
    rw [← h.drawn, ← hk, ← e1]
    simp only [List.length_append, le_length, first_length, bytes_length]
    omega
end Rn
end Refine.RimeEarned.Groups
