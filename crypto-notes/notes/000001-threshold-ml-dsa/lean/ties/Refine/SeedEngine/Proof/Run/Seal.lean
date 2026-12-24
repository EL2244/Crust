import Refine.SeedEngine.Proof.Run.Base
/-! # A run: seals and tags -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Proof
variable {r : run.Run} {x : Party}

theorem Seal.ite_spec {β : Type} {c : Prop} {inst : Decidable c} {a b : Result β} {post : β → Prop} (h1 : c → a ⦃ post ⦄)
    (h2 : ¬ c → b ⦃ post ⦄) : @ite _ c inst a b ⦃ post ⦄ := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›
theorem bit_iff {U a b : U32} {j : ℕ} (ha : a.val = U.val >>> j) (hb : b.val = (a &&& 1#u32).val) : b = 1#u32 ↔ U.val.testBit j := by
  rw [UScalar.eq_equiv, bit_one ha hb]
  cases U.val.testBit j <;> simp
theorem sealers_lt {P : Plan} (h : Framed P) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ rounds P) : sealers P n < 2 ^ P.terms.n.val := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => Bool.eq_false_iff.2 fun c => ?_
  obtain ⟨p, hp, s⟩ := (sendersAt_bit P _ i).1 c
  have := h.sender_prepares ((h.mem_places h1 h2).1 (List.mem_filter.1 hp).1).1 s
  rw [Nat.testBit_lt_two_pow (h.preparers_lt.trans_le (Nat.pow_le_pow_right (by norm_num) hi))] at this
  cases this
theorem tagsIn_length (k : keys.Keys) (n : ℕ) (g : Bytes) (U : ℕ) : (tagsIn k n g U).length = 32 * (besides U k.me.val).length := by
  simp [tagsIn, sealTag, List.length_flatMap, Refine.Mldsa.read, mul_comm]
theorem tagsOut_length (k : keys.Keys) (n : ℕ) (g : Bytes) (U : ℕ) : (tagsOut k n g U).length = 32 * (besides U k.me.val).length := by
  simp [tagsOut, sealTag, List.length_flatMap, Refine.Mldsa.read, mul_comm]
/-- The seal changes the sum of tags alone. -/
theorem seal_frame (k : keys.Keys) (b : Bytes) : (x.seal k b).2 = { x with sum := (x.seal k b).2.sum } := by
  simp only [Party.seal]; split <;> rfl
/-- A plan with no guards seals nothing. -/
theorem seal_plain (h : x.plan.seals = none) (k : keys.Keys) (b : Bytes) : x.seal k b = (b, x) := by
  simp [Party.seal, sealers_none h, listers_none h, guards_none h]
theorem sealedRound_plain (h : x.plan.seals = none) (k : keys.Keys) {a : Move Bytes} (e : x.round k = .ok a) (ep : a.2.plan = x.plan) :
    x.sealedRound k = .ok a := by
  obtain ⟨u, z⟩ := a
  rw [Party.sealedRound, e]
  cases u
  · rfl
  · exact congrArg Except.ok (by simp only [seal_plain (x := z) (ep ▸ h)])
theorem untagged_plain (h : x.plan.seals = none) (n : ℕ) (b : Bytes) :
    x.untagged n b = if b.length ≠ n then .error .Malformed else .ok b := by
  simp only [Party.untagged, sumBytes_none h, add_zero]
  split
  · rfl
  · rename_i c; rw [if_neg (by omega), List.take_of_length_le (by omega)]
theorem untagged_length {n : ℕ} {reply b : Bytes} (e : x.untagged n reply = .ok b) : b.length = n := by
  unfold Party.untagged at e
  split_ifs at e with c
  cases e
  rw [List.length_take]; omega

theorem room_spec (W : Words64) (h : Regular x.plan) (C : Core r x) (hd : x.done < rounds x.plan) :
    run.sealed.Run.room_for_lists r ⦃ r' => r' = { r with lists := r'.lists } ∧ r'.lists.val = [] ⦄ := by
  have um := umax W
  have rc := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at rc
  have ed := C.view.2.1
  have me := C.me_lt32 h
  unfold run.sealed.Run.room_for_lists
  rw [C.fixed.1]
  step with wipe_spec as ⟨v, hv⟩
  step as ⟨n, hn⟩
  step with sealers_spec n h.toFramed (by omega) (by omega) as ⟨a, b⟩
  step as ⟨c⟩
  step as ⟨d⟩
  split
  · step as ⟨m, hm⟩
    step with sent_spec W x.plan m r.me h (by omega) (by omega) me as ⟨e⟩
    rfl
  · simp [hv]

theorem seal_spec (W : Words64) (h : Regular x.plan) (C : Core r x) (hs : bytes r.sum.val.val = x.sum) {k : keys.Keys} (F : Paired k)
    (fit : x.On k) (hd : x.done < rounds x.plan) (out : alloc.vec.Vec U8) (lo : out.val.length < 2 ^ 60) :
    run.sealed.Run.seal r k out ⦃ r' o => r' = { r with sum := r'.sum } ∧ bytes o.val = (x.seal k (bytes out.val)).1 ∧
      bytes r'.sum.val.val = (x.seal k (bytes out.val)).2.sum ⦄ := by
  have um := umax W
  have rc := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at rc
  have ed := C.view.2.1
  have eg := C.view.1
  have em := C.fixed.2.1
  have me := C.me_lt32 h
  have pairs : k.pairs.val.length = x.plan.terms.n.val := fit.2.2.1 ▸ F.pairs
  have T := fun n U => (tags_holds W).2.1 k n r.g U (by rw [fit.1]; omega) F.marks
  unfold run.sealed.Run.seal
  rw [C.fixed.1]
  step as ⟨n, hn⟩
  rw [ed] at hn
  step with guards_spec as ⟨G, hG⟩
  step with sealers_spec n h.toFramed (by omega) (by omega) as ⟨A, L, hA, hL⟩
  rw [hn] at hA hL
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have ba := bit_iff ha hb
  rw [em, hA] at ba
  refine spec_bind (Pₘ := fun z => bytes z.1.val.val = (x.seal k (bytes out.val)).2.sum ∧ z.2.val.length = out.val.length ∧ bytes z.2.val =
    if (sealers x.plan (x.done + 1)).testBit x.me then underSeal (guards x.plan) (x.done + 1) x.me x.g
      (tagsIn k (x.done + 1) x.g (guards x.plan)) (bytes out.val) else bytes out.val) ?_ ?_
  · split <;> rename_i c
    · rw [if_pos (ba.1 c)]
      step with (T n G (by rw [pairs, hG, ← h.kind.2]; exact Nat.and_le_right.trans_lt h.preparers_lt)).1 as ⟨t, ht⟩
      rw [hn, eg, hG] at ht
      have lt : t.val.val.length = 32 * (besides (guards x.plan) k.me.val).length := by rw [← bytes_length, ht, tagsIn_length]
      simp only [sealed.rule.TAGS]
      step as ⟨u⟩
      step as ⟨b', hb'⟩
      simp only [hb', if_true, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
      step as ⟨s, es⟩
      obtain ⟨s1, back, e1, e2, e3⟩ := Terms.deref_mut_eq out
      simp only [e1, lift, bind_tc_ok, Std.uncurry_apply_pair]
      step with ((tags_holds W).2.2 s).2 G n r.me r.g s1 (by rw [e2]; omega) as ⟨s2, h2⟩
      step as ⟨c1, hc1⟩
      have bl := bit_iff hc1 rfl
      rw [em, hL] at bl
      have es : s.val = t.val.val := by simp [es, List.slice]
      rw [es, ht, e2, hG, hn, em, eg] at h2
      have l2 : (back s2).val.length = out.val.length := by
        rw [e3, ← bytes_length, h2]; simp [underSeal, xorBytes, Refine.Mldsa.read]
      refine Seal.ite_spec (fun d => ?_) fun d => (spec_ok _).2 ⟨?_, l2, by rw [e3, h2]⟩
      · simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
        step with ((tags_holds W).2.2 t.val.deref).1 (by rw [deref_val, lt]; exact Nat.dvd_mul_right ..) as ⟨a1, h1⟩
        step as ⟨s6, h6⟩
        refine ⟨?_, l2, by rw [e3, h2]⟩
        rw [deref_val, ht] at h1
        simp only [Party.seal, if_pos (bl.1 d), ← h1, h6]
        simp
      · simp only [Party.seal, if_neg (mt bl.2 d), hs]
    · have : ¬ (listers x.plan (x.done + 1)).testBit x.me := fun d => c (ba.2 (by
        rw [listers, Nat.testBit_and, Bool.and_eq_true] at d; exact d.1))
      simp only [spec_ok, Party.seal, if_neg this, if_neg (mt ba.2 c), hs, and_self]
  rintro ⟨z, o⟩ ⟨z1, z2, z3⟩
  dsimp only at z1 z2 z3 ⊢
  step as ⟨c, hc⟩
  step as ⟨d, hd'⟩
  have bg := bit_iff hc hd'
  rw [em, hG] at bg
  split <;> rename_i g
  · step with (T n A (by rw [pairs, hA]; exact sealers_lt h (by omega) hd)).2 o (by omega) as ⟨u, hu⟩
    refine ⟨?_, z1⟩
    rw [hu, z3, hn, eg, hA, Party.seal, if_pos (bg.1 g)]
  · refine (spec_ok _).2 ⟨rfl, ?_, z1⟩
    rw [z3, Party.seal, if_neg (mt bg.2 g), List.append_nil]

theorem unsealed_spec (W : Words64) (h : Framed x.plan) (C : Core r x) (hs : bytes r.sum.val.val = x.sum) (hd : x.done < rounds x.plan)
    (reply : Slice U8) {n : ℕ} (hl : reply.val.length = n + sumBytes x.plan (x.done + 1) x.me) :
    run.sealed.Run.unsealed r reply ⦃ o => Matches (fun a b => bytes a.val = b) o (x.untagged n (bytes reply.val)) ⦄ := by
  have um := umax W
  have rc := h.lengths.2.2.2.2.2.1
  rw [cap_eq] at rc
  have ed := C.view.2.1
  have em := C.fixed.2.1
  unfold run.sealed.Run.unsealed
  rw [C.fixed.1]
  step as ⟨m, hm⟩
  step with sum_replied_spec m r.me h (by omega) (by omega) (C.me_lt32 h) as ⟨s, es⟩
  rw [hm, ed, em] at es
  step as ⟨rest, er⟩
  have er : rest.val = n := by simp only [Slice.len_val, Slice.length] at er; omega
  have key : x.untagged n (bytes reply.val) = if n < reply.val.length ∧ (bytes reply.val).drop n ≠ x.sum then .error .Test
      else .ok ((bytes reply.val).take n) := by rw [Party.untagged, if_neg (by simp [hl]), bytes_length]
  rw [key]
  refine Seal.ite_spec (fun c => ?_) fun c => ?_
  · have c : n < reply.val.length := by scalar_tac
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, sealed.rule.SUM,
      show ∀ a : Std.Array U8 32#usize, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
        ok a.to_slice from fun _ => rfl]
    step as ⟨a, ha⟩
    step as ⟨g, hg⟩
    have hg : g = true ↔ (bytes reply.val).drop n = x.sum := by rw [hg, ← hs, ← bytes_drop, bytes_inj, ha, er]; simp
    refine Seal.ite_spec (fun d => ?_) fun d => ?_
    · step as ⟨b, hb⟩
      rw [if_neg (by simp [hg.1 d])]
      simp [Matches, hb, er, List.slice, bytes_take]
    · step as ⟨u⟩
      step as ⟨b, hb⟩
      rw [if_pos hb, if_pos ⟨c, mt hg.2 d⟩]
      exact (spec_ok _).2 rfl
  · have c : ¬ n < reply.val.length := by scalar_tac
    step as ⟨a, ha⟩
    rw [if_neg (by simp [c])]
    simp [Matches, ha, er, List.slice, bytes_take]

end Refine.SeedEngine.Batch.Proof
