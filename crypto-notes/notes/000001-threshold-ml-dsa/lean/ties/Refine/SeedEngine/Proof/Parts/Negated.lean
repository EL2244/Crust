import Refine.SeedEngine.Proof.Parts.Codes
import Refine.SeedEngine.Statement.PartCalls
/-! # Minus the reply to Verdict -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Parts
open Terms

theorem negate_spec (W : Words64) {ring : Ring} (hr : CheckRing ring) (b : Slice U8) (hb : b.val.length = ringBytes ring 1) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 60) : run.negate ring b out ⦃ r o => match minus ring (bytes b.val) with
      | some y => r = .Ok () ∧ bytes o.val = bytes out.val ++ y ∧ y.length = ringBytes ring 1
      | none => r = .Err .Malformed ⦄ := by
  have := umax W
  unfold run.negate
  rcases hr with rfl | rfl | ⟨n, rfl, h1, h2⟩ | rfl | rfl | rfl <;> simp only [ringBytes, Nat.mul_one] at hb ⊢
  · rw [minus_k (by simpa)]
    exact spec_bind (extend_spec out b (by omega)) fun o h => (spec_ok _).2 ⟨rfl, by simp [h], by simpa⟩
  · rw [minus_f (by simpa)]
    refine spec_bind (take_f_spec W b) fun r h => ?_
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨a, l, rfl, e, rfl⟩
    · simp [e, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · have ra : Red a.val := fun x hx => by
        simpa using (Option.filter_eq_some_iff.1 e).2 |> of_decide_eq_true |> fun h => h _ (List.mem_map_of_mem hx)
      simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
      refine spec_bind (minusF_spec _ a isF_zero.1 ra) fun f hf => ?_
      refine spec_bind (put_f_spec W out f ho hf.1) fun o h => (spec_ok _).2 ⟨rfl, ?_, ?_⟩
      · rw [h, hf.2, isF_zero.2, zero_sub, elF]
      · have := hf.2
        rw [isF_zero.2, zero_sub, elF] at this
        rw [show -fOf (nats a.val) = elF f from this.symm, fBytes, fCoeffs_elF f hf.1, pack, le_length, Rings.nats_length_F]
  · rw [(minus_l h1 (by simpa using hb)).resolve_right (by omega)]
    step as ⟨s, back, s1, s2⟩
    have ls : s.val = List.replicate 256 0#u64 := by rw [s1]; exact Array.repeat_val ..
    refine spec_bind ((wides_holds W n (by omega)).2.2 s b false (by rw [hb, ls, List.length_replicate]; omega)) fun y e => ?_
    rw [ls, List.length_replicate, show nats (List.replicate 256 0#u64) = List.replicate 256 0 from List.map_replicate] at e
    have ly : y.val.length = 256 := by rw [← nats_length, e, moved_zeros]
    have ev : (back y).val = y.val := by rw [s2]; simp [Array.from_slice, ly]
    simp only [lift, bind_tc_ok]
    refine spec_bind (put_wide_spec W out _ n ho (by simp) (by omega)) fun o h => (spec_ok _).2 ⟨rfl, ?_, ?_⟩
    · rw [h, ← e, ← ev, Array.val_to_slice]
    · rw [Codes.pack_length, List.length_map, ← e, nats_length, ly]; omega
  · rw [minus_six (by simpa)]
    refine spec_bind defaultSix_spec fun z hz => spec_bind (decodeSix_spec W b) fun r h => ?_
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨a, l, rfl, e, rfl⟩
    · simp [e, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
      refine spec_bind (minusSix z a hz (isSix_of_nats rfl (unpackP_lt e))) fun f hf => ?_
      exact spec_bind (encodeSix_spec W f out ho hf.1) fun o h => (spec_ok _).2 ⟨rfl, by rw [h, hf.2, zero_sub], sixBytes_length _⟩
  · have d := degreeP_val
    rw [minus_p26]
    refine spec_bind (fp.take_spec W b _ (by omega)) fun r h => ?_
    rw [d] at h
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨a, l, rfl, e, rfl⟩
    · simp [e, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · obtain ⟨-, la, c, -⟩ := Codes.unpackS_some e
      simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
      refine spec_bind (fp.elements_spec a.deref fun y hy => c _ (List.mem_map_of_mem (by simpa using hy))) fun v ⟨v1, v2⟩ => ?_
      rw [deref_val, ← nats_length, la] at v2
      have lv : v.val.length = 1 := by simpa [elsP, pList] using congrArg List.length v2
      step as ⟨p, hp⟩
      have ep : elP p = pOf (nats a.val) := by
        have := List.getElem_of_eq v2 (i := 0) (by simp [elsP, lv])
        simpa [elsP, pList, hp, List.take_of_length_le la.le] using this
      refine spec_bind (fp.P.minus_spec _ p isP26_zero.1 (hp ▸ v1 _ (List.getElem_mem _))) fun f hf => ?_
      simp only [lift, bind_tc_ok]
      have ef : pCoeffs (-pOf (nats a.val)) = nats f.val := by
        rw [← ep, ← zero_sub, ← isP26_zero.2, ← hf.2, elP, Rabin.pCoeffs_pOf ((nats_length _).trans f.property) (nats_lt' hf.1)]
      refine spec_bind (put_values_spec W out _ 10#usize ho (by simp) (by simp) fun x hx => (hf.1 x (by simpa using hx)).trans (by simp))
        fun o h => (spec_ok _).2 ⟨rfl, by rw [h, ef]; simp, by rw [Codes.pack_length, (pCoeffs_spec _).1]⟩
  · rw [minus_large6]
    refine spec_bind Large.defaultSix_spec fun z hz => spec_bind (Large.decodeSix_spec W b) fun r h => ?_
    rcases Take.cases h with ⟨rfl, e⟩ | ⟨a, l, rfl, e, rfl⟩
    · simp [e, core.result.Result.Insts.CoreOpsTry.branch, Take.passed_on]
    · simp only [e, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Option.map_some]
      refine spec_bind (Large.minusSix z a hz (Large.isSix_of_nats rfl (Large.unpackP_lt e))) fun f hf => ?_
      exact spec_bind (Large.encodeSix_spec W f out ho hf.1) fun o h => (spec_ok _).2 ⟨rfl, by rw [h, hf.2, zero_sub], Large.sixBytes_length _⟩

theorem negated_spec (W : Words64) (rings : Slice Ring) (reply : Slice U8) (hr : ∀ ring ∈ rings.val, CheckRing ring)
    (hl : rings.val.length < cap) (h : reply.val.length = eachBytes rings.val) :
    run.negated rings reply ⦃ r => Matches (fun v b => bytes v.val = b) r (orElse .Malformed (negated rings.val (bytes reply.val))) ⦄ := by
  have := cap_eq
  have := umax W
  have all := eachBytes_le fun x hx => (hr x hx).ok
  let g (a : Ring × ℕ) := minus a.1 (((bytes reply.val).drop (eachBytes (rings.val.take a.2))).take (ringBytes a.1 1))
  have eg : negated rings.val (bytes reply.val) = (rings.val.zipIdx.mapM g).map List.flatten := rfl
  unfold run.negated run.negated_loop
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec U8) => o.val.length = eachBytes (rings.val.take k) ∧
    ∃ l, (rings.val.zipIdx.take k).mapM g = some l ∧ bytes o.val = l.flatten) _ _ _ _ ⟨rfl, [], rfl, rfl⟩ ?_ ?_
  · rintro i it it' o - hi e ⟨lo, l, el, p⟩
    have hi' : i.val < rings.val.length := by simpa using hi
    have next := eachBytes_take hi'
    have mono := eachBytes_mono rings.val (i.val + 1)
    simp only [run.negated_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec rings i hi') ?_
    rintro _ rfl
    refine spec_bind (Slice.index_usize_spec rings i hi') ?_
    rintro _ rfl
    have hw := hr _ (List.getElem_mem hi')
    refine spec_bind (ringBytes_spec W _ 1#usize hw.ok (by simp)) fun n hn => ?_
    have hn : n.val = ringBytes rings.val[i.val] 1 := hn
    step as ⟨j, hj⟩
    step as ⟨s, g1, g2⟩
    rw [vec_len_val] at g1 g2 hj
    have ls : s.val.length = ringBytes rings.val[i.val] 1 := by have : s.val.length = _ := g2; omega
    have es : bytes s.val = ((bytes reply.val).drop (eachBytes (rings.val.take i.val))).take (ringBytes rings.val[i.val] 1) := by
      rw [g1, List.slice, bytes_take, bytes_drop, hj, Nat.add_sub_cancel_left, lo, hn]
    have gi : g (rings.val.zipIdx[i.val]'(by simpa)) = minus rings.val[i.val] (bytes s.val) := by
      simp only [g, es, List.getElem_zipIdx, Nat.zero_add]
    refine spec_bind (negate_spec W hw s ls o (by omega)) ?_
    rintro ⟨x, o'⟩ hx
    rcases c : minus rings.val[i.val] (bytes s.val) with _ | y <;> simp only [c] at hx
    · obtain rfl : x = .Err .Malformed := hx
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, Take.passed_on, spec_ok]
      exact .inr ⟨_, rfl, Take.refuse (by rw [eg, Take.mapM_none _ _ (List.getElem_mem _) (gi.trans c)]; rfl)⟩
    · obtain ⟨rfl, h1, h2⟩ : x = .Ok () ∧ bytes o'.val = bytes o.val ++ y ∧ y.length = ringBytes rings.val[i.val] 1 := hx
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine .inl ⟨_, rfl, ?_, l ++ [y], ?_, by simp [h1, p]⟩
      · have := congrArg List.length h1
        rw [List.length_append, bytes_length, bytes_length, h2, lo] at this; omega
      · rw [List.take_succ_eq_append_getElem (by simpa), List.mapM_append, el, List.mapM_cons, gi, c]
        rfl
  · rintro it it' o e ⟨-, l, el, p⟩
    simp only [run.negated_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at el
    exact (spec_ok _).2 ⟨_, rfl, Take.accept (by rw [eg, el]; rfl) p⟩

end Parts
end Refine.SeedEngine.Batch.Proof
