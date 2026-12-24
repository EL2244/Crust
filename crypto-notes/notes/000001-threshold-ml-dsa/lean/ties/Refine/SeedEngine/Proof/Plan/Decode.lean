import Refine.SeedEngine.Proof.Plan.Codes
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Short
/-! # The reader of public vectors -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)

theorem residuesOf_cast (l : List ℕ) : residuesOf l = .q (l.map Nat.cast) := by
  induction l <;> simp_all [residuesOf]
theorem decodeK_loop (W : Words64) (b : Slice U8) (count : Usize) (out : alloc.vec.Vec k.K) (ho : out.val = []) (hc : count.val < 2 ^ 56)
    (hl : b.val.length = 32 * count.val) : store.Data.decode_loop0 ⟨0#usize, count⟩ b out ⦃ r =>
      elsK r.val = (List.range count.val).map fun i => kOf (((bytes b.val).drop (32 * i)).take 32) ⦄ := by
  unfold store.Data.decode_loop0
  have := umax W
  refine index_loop _ (fun i (v : alloc.vec.Vec k.K) => v.val.length = i ∧
    elsK v.val = (List.range i).map fun i => kOf (((bytes b.val).drop (32 * i)).take 32)) _ _ _ _ (by simp) ⟨by simp [ho], by simp [ho, elsK]⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [store.Data.decode_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs, hs'⟩
    have sl : 32 ≤ s.val.length := by rw [hs, List.slice, List.length_take, List.length_drop]; omega
    step as ⟨x, hx⟩
    rw [hs, List.slice, bytes_take, bytes_drop, ha, show z.val - 32 * i.val = 32 by omega, List.take_take, min_self] at hx
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, h1], ?_⟩
    rw [List.range_succ, List.map_append, ← h2, hv1]
    simp [elsK, hx]
  · rintro it it' v e ⟨-, h2⟩
    simp only [store.Data.decode_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
theorem piece_flat (v : List fq.F) (i : ℕ) (h : i < v.length) :
    (((v.map fun a => nats a.val).flatten).drop (11 * i)).take 11 = nats v[i].val := by
  induction v generalizing i with
  | nil => cases h
  | cons a v ih =>
    have la : (nats a.val).length = 11 := (nats_length _).trans a.property
    cases i with
    | zero => simp [List.take_left' la]
    | succ i =>
      rw [List.map_cons, List.flatten_cons, show 11 * (i + 1) = (nats a.val).length + 11 * i by omega, ← List.drop_drop, List.drop_left]
      exact ih i (by simpa using h)
theorem decodeF_loop (W : Words64) (m : ℕ) (b : Slice U8) (count : Usize) (out : alloc.vec.Vec fq.F) (ho : out.val = [])
    (hc : count.val < 2 ^ 56) (hl : b.val.length = 32 * count.val) : store.Data.decode_loop1 ⟨0#usize, count⟩ b out ⦃ r =>
      Matches (IsVec m 1 .F count.val) r (orElse .Malformed (decode .F count.val (bytes b.val))) ⦄ := by
  unfold store.Data.decode_loop1
  have := umax W
  have ed : decode .F count.val (bytes b.val) = (((List.range count.val).mapM fun i =>
      unpackQ 11 (((bytes b.val).drop (32 * i)).take 32)).map List.flatten).map
      fun l => .f ((List.range count.val).map fun i => fOf ((l.drop (11 * i)).take 11)) := by
    simp only [decode, unpackRing, if_true]
    rw [if_pos (by simpa using hl)]
  rw [ed]
  refine span_loop stepsSize _ (fun i (v : alloc.vec.Vec fq.F) => v.val.length = i ∧ RedF v.val ∧
    ((List.range i).mapM fun i => unpackQ 11 (((bytes b.val).drop (32 * i)).take 32)) = some (v.val.map fun a => nats a.val)) _ _ _ _
    ⟨by simp [ho], by simp [ho, RedF], by simp [ho]⟩ ?_ ?_
  · rintro i it it' v - hi e ⟨h1, h3, h2⟩
    simp only [store.Data.decode_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    step as ⟨z, hz⟩
    step as ⟨s, hs⟩
    step as ⟨r, hr⟩
    rw [hs, List.slice, bytes_take, bytes_drop, ha, show z.val - 32 * i.val = 32 by omega] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, l, rfl, e, hw⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, Take.refuse ?_⟩)
      rw [Take.mapM_none _ _ (List.mem_range.2 hi) e]; rfl
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      have hw : nats w.val = l := hw
      step as ⟨v1, hv1⟩
      refine .inl ⟨_, rfl, by simp [hv1, h1], fun y hy => ?_, ?_⟩
      · rw [hv1, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact h3 y hy
        · have := (Option.filter_eq_some_iff.1 e).2
          exact fun x hx => (of_decide_eq_true this) x.val (hw ▸ List.mem_map_of_mem hx)
      · rw [List.range_succ, List.mapM_append, h2, hv1]; simp [e, hw]
  · rintro it it' v e ⟨h1, h3, h2⟩
    simp only [store.Data.decode_loop1.body, e, bind_tc_ok]
    rw [show max (0#usize).val count.val = count.val by simp] at h1 h2
    refine (spec_ok _).2 ⟨_, rfl, Take.accept (b := .f _) (by rw [h2]; rfl) ⟨rfl, h1, h3, ?_⟩⟩
    refine List.ext_getElem (by simp [elsF, h1]) fun i a c => ?_
    simp only [elsF, List.getElem_map, List.getElem_range]
    rw [piece_flat _ _ (by simpa [elsF] using a)]; rfl
theorem decodePlain_spec (W : Words64) (m : ℕ) (ring : Ring) (count : Usize) (b : Slice U8) (h : PlainRing ring) (hc : count.val < 2 ^ 48) :
    store.Data.decode ring count b ⦃ r => Matches (IsVec m 1 ring count.val) r (orElse .Malformed (decode ring count.val (bytes b.val))) ⦄ := by
  unfold store.Data.decode
  step with ringBytes_spec W ring count h hc as ⟨n, hn⟩
  split
  · refine (spec_ok _).2 (Take.refuse ?_)
    have c : ¬ (bytes b.val).length = ringBytes ring count.val := by rw [bytes_length, ← hn]; scalar_tac
    rcases h with rfl | rfl | rfl | rfl <;> simp only [ringBytes] at c
    · simp only [decode, unpackBits]; rw [if_neg fun d => c d.1]; rfl
    · simp only [decode, unpackQ, unpack]; rw [if_neg fun d => c d.1]; rfl
    · simp only [decode]; rw [if_neg c]
    · simp only [decode, unpackRing, if_true]; rw [if_neg c]; rfl
  · have hl : b.val.length = ringBytes ring count.val := by rw [← hn]; scalar_tac
    rcases h with rfl | rfl | rfl | rfl <;> simp only [ringBytes] at hl <;> dsimp only
    · step as ⟨r, hr⟩
      rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw, rfl⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        refine (spec_ok _).2 (Take.accept (b := bitsOf count.val (wide w.val)) (by simp only [decode, e]; rfl)
          ⟨rfl, planes_one.2 ⟨hw, ?_, rfl⟩⟩)
        unfold unpackBits at e
        split at e
        · rename_i c; exact (Option.some.inj e) ▸ c.2
        · cases e
    · step as ⟨r, hr⟩
      rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have hw : nats w.val = x := hw
        refine (spec_ok _).2 (Take.accept (b := .q (x.map Nat.cast)) (by simp only [decode, e, Option.map_some, residuesOf_cast])
          ⟨rfl, by rw [← Take.unpackQ_length e, ← hw, nats_length], ?_, ?_⟩)
        · have := (Option.filter_eq_some_iff.1 e).2
          exact fun y hy => (of_decide_eq_true this) y.val (hw ▸ List.mem_map_of_mem hy)
        · rw [← hw, nats, List.map_map]; rfl
    · step with decodeK_loop W b count (alloc.vec.Vec.with_capacity k.K count) rfl (by omega) hl as ⟨v, hv⟩
      refine Take.accept (b := .k _) (by simp only [decode]; exact if_pos (by simpa using hl)) ⟨rfl, ?_, hv⟩
      simpa [elsK] using congrArg List.length hv
    · exact decodeF_loop W m b count _ rfl (by omega) hl
theorem decodeL_loop (W : Words64) (count : Usize) (all : alloc.vec.Vec U64) (out : alloc.vec.Vec lam.Lam) (hc : count.val < 2 ^ 48)
    (ha : all.val.length = 256 * count.val) (ho : out.val.length = count.val) :
    store.Data.decode_loop2 ⟨0#usize, count⟩ all out ⦃ r => r.val.length = count.val ∧ r.val.flatMap (·.val) = all.val ⦄ := by
  have := umax W
  unfold store.Data.decode_loop2
  refine index_loop _ (fun k (v : alloc.vec.Vec lam.Lam) => v.val.length = count.val ∧ (v.val.take k).flatMap (·.val) = all.val.take (256 * k))
    _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [store.Data.decode_loop2.body, e, bind_tc_ok]
    step as ⟨l, back, el, eb⟩
    step as ⟨s, back', s1, s3⟩
    step as ⟨a, ea⟩
    step as ⟨j, ej⟩
    step as ⟨z, ez⟩
    step as ⟨u, u1, u2⟩
    have lu : u.val.length = 256 := by have : u.val.length = _ := u2; omega
    have ls : s.val.length = 256 := by rw [s1]; exact l.property
    step as ⟨y, ey⟩
    have ev : (back' y).val = u.val := by rw [s3, ey]; simp [Array.from_slice, lu]
    refine ⟨_, rfl, by simp [eb, h1], ?_⟩
    have lt : i.val < v.val.length := by omega
    simp only [eb, alloc.vec.Vec.set_val_eq]
    rw [List.take_succ_eq_append_getElem (by simpa using lt), List.take_set_of_le le_rfl, List.flatMap_append, h2, List.getElem_set_self,
      List.flatMap_singleton, ev, u1, List.slice, ea, ez, ej, show 256 * (i.val + 1) - 256 * i.val = 256 by omega, Nat.mul_succ, List.take_add]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [store.Data.decode_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rwa [List.take_of_length_le h1.le, List.take_of_length_le ha.le] at h2⟩
/-- For any degree m, since public vectors have one plane. -/
theorem decode_spec (W : Words64) (m : ℕ) (ring : Ring) (count : Usize) (b : Slice U8) (h : RingOk ring) (hc : count.val < 2 ^ 48) :
    store.Data.decode ring count b ⦃ r => Matches (IsVec m 1 ring count.val) r (orElse .Malformed (decode ring count.val (bytes b.val))) ⦄ := by
  have M := umax W
  rcases h with h | h
  · exact decodePlain_spec W m ring count b h hc
  unfold store.Data.decode
  step with ringBytes_spec W ring count (.inr h) hc as ⟨n, hn⟩
  split
  · refine (spec_ok _).2 (Take.refuse (Option.eq_none_iff_forall_ne_some.2 fun v e => ?_))
    have := Codes.length_of_decode' (.inr h) e
    rw [bytes_length, ← hn] at this
    scalar_tac
  rcases h with (⟨k, rfl | rfl, h1, h2⟩ | rfl | rfl | rfl | rfl) | rfl | rfl <;> dsimp only
  · refine spec_bind (take_wide_spec W b count k (by omega) (by omega)) fun r hr => ?_
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpack_some e
      rw [nats_length] at a
      refine (spec_ok _).2 (Take.accept (b := .two k.val _) (by simp only [decode, e, Option.map_some, Codes.numbersOf_eq])
        ⟨⟨k, rfl, h1, le_rfl, h2, fun _ => rfl⟩, by omega, fun y hy => c _ (List.mem_map_of_mem hy), a ▸ pointsZ_one ..⟩)
  · step as ⟨c, hc'⟩
    refine spec_bind (take_wide_spec W b c k (by omega) (by omega)) fun r hr => ?_
    rw [hc'] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpack_some e
      rw [nats_length] at a
      refine spec_bind (fromElem_spec _ _ rfl count) fun o ho => spec_bind (decodeL_loop W count w o hc a (by simp [ho])) fun v ⟨v1, v2⟩ => ?_
      refine (spec_ok _).2 (Take.accept (b := .two k.val _) (by simp only [decode, e, Option.map_some]; rfl)
        ⟨⟨k, rfl, rfl, h1, h2⟩, v1, fun y hy z hz => c _ (List.mem_map_of_mem (v2 ▸ List.mem_flatMap.2 ⟨y, hy, hz⟩)), ?_⟩)
      rw [← v2, ← v1, wholeL_nats]
  · refine spec_bind ((bytesP_holds W).2.1 b count false (by omega)).1 fun r hr => ?_
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by rw [Codes.decode_P, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackP_some e
      exact (spec_ok _).2 (Take.accept (b := .big _) (by rw [Codes.decode_P, e]; rfl) ⟨rfl, nats_length _ ▸ a, redP_of_nats c, map_resP _⟩)
  · refine spec_bind ((bytesP_holds W).2.1 b count true (by omega)).2.1 fun r hr => ?_
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackPrimes_some e
      rw [nats_length, if_pos rfl] at a
      refine spec_bind (inSix_holds.2.2.1 w.deref) fun v hv => ?_
      rw [deref_val, a, Nat.mul_div_cancel_left _ (by norm_num)] at hv
      have lv : v.val.length = count.val := by simpa using congrArg List.length hv
      have fl : v.val.flatMap (·.val) = w.val := by rw [List.flatMap_def, hv, ← List.flatMap_def, Codes.chunks 6 _ _ a]
      refine (spec_ok _).2 (Take.accept (b := .six _) (by simp only [decode, e, Option.map_some]; rw [← fl, ← lv, wholeSix_nats])
        ⟨rfl, lv, fun y hy z hz => c _ (List.mem_map_of_mem (fl ▸ List.mem_flatMap.2 ⟨y, hy, hz⟩)), rfl⟩)
  · refine spec_bind (Large.takeP_spec W b count (by omega)) fun r hr => ?_
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by rw [Codes.decode_Large, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackLarge_some e
      exact (spec_ok _).2 (Take.accept (b := .large _) (by rw [Codes.decode_Large, e]; rfl)
        ⟨rfl, nats_length _ ▸ a, Large.redP_of_nats c, map_resLarge _⟩)
  · step as ⟨c, hc'⟩
    refine spec_bind (Large.takeP_spec W b c (by omega)) fun r hr => ?_
    rw [hc'] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackLarge_some e
      rw [nats_length] at a
      refine spec_bind (Large.elementsP_spec w.deref) fun v hv => ?_
      rw [deref_val, a, Nat.mul_div_cancel_left _ (by norm_num)] at hv
      have lv : v.val.length = count.val := by simpa using congrArg List.length hv
      have fl : v.val.flatMap (·.val) = w.val := by rw [List.flatMap_def, hv, ← List.flatMap_def, Codes.chunks 6 _ _ a]
      refine (spec_ok _).2 (Take.accept (b := .large6 _) (by simp only [decode, e, Option.map_some]; rw [← fl, ← lv, wholeLarge_nats])
        ⟨rfl, lv, fun y hy z hz => c _ (List.mem_map_of_mem (fl ▸ List.mem_flatMap.2 ⟨y, hy, hz⟩)), rfl⟩)
  · refine spec_bind (fp.take_spec W b count (by omega)) fun r hr => ?_
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by rw [Codes.decode_Short, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackS_some e
      exact (spec_ok _).2 (Take.accept (b := .ten _) (by rw [Codes.decode_Short, e]; rfl)
        ⟨rfl, nats_length _ ▸ a, fun y hy => c _ (List.mem_map_of_mem hy), map_resS _⟩)
  · have d := degreeP_val
    step as ⟨c, hc'⟩
    rw [d] at hc'
    refine spec_bind (fp.take_spec W b c (by omega)) fun r hr => ?_
    rw [hc'] at hr
    rcases Take.cases hr with ⟨rfl, e⟩ | ⟨w, x, rfl, e, hw⟩ <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    · exact (spec_ok _).2 (Take.refuse (by simp only [decode, e]; rfl))
    · obtain rfl : nats w.val = x := hw
      obtain ⟨-, a, c, -⟩ := Codes.unpackS_some e
      rw [nats_length] at a
      refine spec_bind (fp.elements_spec w.deref fun y hy => c _ (List.mem_map_of_mem (by simpa using hy))) fun v ⟨v1, v2⟩ => ?_
      rw [deref_val, a, Nat.mul_div_cancel_left _ (by norm_num)] at v2
      exact (spec_ok _).2 (Take.accept (b := .p26 (pList count.val (nats w.val))) (by simp only [decode, e, Option.map_some])
        ⟨rfl, by simpa [elsP, pList] using congrArg List.length v2, v1, v2⟩)

end Refine.SeedEngine.Batch.Proof
