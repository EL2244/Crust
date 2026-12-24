import Refine.AllLive.Proof.Coordinator.Ready
import Refine.AllLive.Proof.Party.Mask
import Refine.AllLive.Proof.Combine
/-! # Session::responded: the sums of the responses, and Combine -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open AllLive (Row Record Parcel Share Use Point Signer Committed Session Flagged load commit reveal flag respond
  deal encapsulate H rows)
open Rime (B Key)
open Refine.Mldsa (Poly SignedPoly Red AllUnder AllRed IsMatrix IsPublicOn)
open Refine.Mldsa (rq vq vi centre1)
variable [X : all_live.Ext] {φ : Fns} {O : Oracles}

theorem add_mod_q_spec (x z : Slice Poly) (hx : AllRed x.val 5) (hl : z.val.length = 5) (hz : AllRed z.val 5) :
    coordinator.add_mod_q x z ⦃ y => y.val.length = 5 ∧ AllRed y.val 5 ∧ fqs 5 y.val = fqs 5 z.val + fqs 5 x.val ⦄ := by
  unfold coordinator.add_mod_q coordinator.add_mod_q_loop
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => Red u ∧ rq u = Vector.zipWith (· + ·) (rq z.val[l]!) (rq x.val[l]!))
    _ _ z (by simp) (by simp) ?_ ?_) fun y h => ?_
  · intro i it it' s _ hi e ls _ h2
    have hi' : i.val < 5 := by simpa [hl] using hi
    have := hx.1
    unfold coordinator.add_mod_q_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    rw [← getElem!_pos, h2 _ (.inr le_rfl)] at ha
    refine spec_bind (slice_index x i (by omega)) fun b hb =>
      spec_bind (Refine.Mldsa.add_assign_spec a b (ha ▸ hz.2 _ hi') (hb ▸ hx.2 _ hi')) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
    exact ⟨back u, u, u1, by rw [u2, ha, hb], by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [coordinator.add_mod_q_loop.body, e]
  · have k (l : ℕ) (hl' : l < 5) := h.2.1 l (Nat.zero_le _) (by simpa [hl] using hl')
    refine ⟨h.1.trans hl, ⟨(h.1.trans hl).ge, fun l hl' => (k l hl').1⟩, funext fun i => ?_⟩
    have := i.isLt
    rw [fqs_apply, (k _ (by omega)).2, Vector.getElem_zipWith, ← fqs_apply, ← fqs_apply]; rfl
/-- The sum of the m-th responses in the first n values. -/
def summed (vs : List Bytes) (m n : ℕ) : Vec 5 Fq := ∑ j ∈ Finset.range n, fun i => ((responseOf (vs.getD j []) m i : ℕ) : Fq)
theorem add_responses_spec (vs : Slice (alloc.vec.Vec U8)) (m : Usize) (z : Slice Poly) (h : vs.val.length ≤ 25) (hm : m.val < 2)
    (fit : ∀ j < vs.val.length, 3680 * (m.val + 1) ≤ ((owned vs.val).getD j []).length) (hl : z.val.length = 5) (hz : AllRed z.val 5) :
    coordinator.add_responses vs m z ⦃ first y => first.val = (firstWide (owned vs.val) m.val).elim 0 (· + 1) ∧ y.val.length = 5 ∧
      AllRed y.val 5 ∧ (first.val = 0 → fqs 5 y.val = fqs 5 z.val + summed (owned vs.val) m.val vs.val.length) ⦄ := by
  have big := usize_big
  unfold coordinator.add_responses coordinator.add_responses_loop firstWide
  rw [owned_length]
  refine index_loop _ (fun n (s : Slice Poly × U16) =>
    s.2.val = firstAt (fun j => ∃ i, q ≤ responseOf ((owned vs.val).getD j []) m.val i) n ∧ s.1.val.length = 5 ∧ AllRed s.1.val 5 ∧
    (s.2.val = 0 → fqs 5 s.1.val = fqs 5 z.val + summed (owned vs.val) m.val n)) _ _ _ _ (by simp)
    ⟨rfl, hl, hz, fun _ => (add_zero _).symm⟩ ?_ ?_
  · rintro j it it' ⟨s, first⟩ hj e ⟨f, l, red, val⟩
    have hj : j.val < vs.val.length := by simpa using hj
    have lj := fit _ hj
    dsimp only at f l red val
    unfold coordinator.add_responses_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    step as ⟨v, hv⟩
    have ev : (owned vs.val).getD j.val [] = bytes v.val := by rw [owned_at _ hj, hv]
    rw [ev, bytes_length] at lj
    step as ⟨c, hc⟩
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun a ha => ?_
    step as ⟨m1, hm1⟩
    step as ⟨c', hc'⟩
    refine spec_bind (Usize.mul_spec (by rw [hc']; omega)) fun b hb => ?_
    rw [hc] at ha; rw [hc', hm1] at hb
    refine spec_bind (vec_range v a b (by omega) (by omega)) fun t ht => ?_
    have five : s.len.val = 5 := by simp [l]
    refine spec_bind (take_spec t 23#u32 _ (by decide) (by decide) (by
      rw [ht, List.length_take, List.length_drop, five]; show 32 * 23 * 5 ≤ _; omega)) fun x ⟨x1, _, x3⟩ => ?_
    rw [five] at x1 x3
    have ex (i : Fin (5 * 256)) : word x.val i.val = responseOf (bytes v.val) m.val i := by
      have := i.isLt
      rw [x3 _ i.isLt, ht, bytes_take, bytes_drop, unpackAt_take _ _ _ _ _ (by show _ + 23 * _ ≤ _; omega), unpackAt_drop, ha]; rfl
    refine spec_bind (below_q_spec _) fun ok' hok => ?_
    rw [deref_val, x1] at hok
    have wide : AllRed x.val 5 ↔ ¬ ∃ i, q ≤ responseOf (bytes v.val) m.val i :=
      ⟨fun h ⟨i, hi⟩ => absurd (word_lt h i.isLt) (by rw [ex]; omega), fun h => allRed_of x1.ge fun p hp =>
        (ex ⟨p, by omega⟩).trans_lt (not_le.1 fun k => h ⟨_, k⟩)⟩
    split <;> rename_i c
    · have rx := hok.1 c
      refine spec_bind (add_mod_q_spec _ s (by rw [deref_val]; exact rx) l red) fun y ⟨y1, y2, y3⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, y1, y2, fun z0 => ?_⟩
      · rw [firstAt_succ, ← f, ev, decide_eq_false (wide.1 rx)]
        show first.val = if _ then 0 else _; split <;> omega
      · refine y3.trans ?_
        have ex' : fqs 5 x.val = fun i => ((responseOf (bytes v.val) m.val i : ℕ) : Fq) := funext fun i => congrArg Nat.cast (ex i)
        rw [val z0, deref_val, summed, summed, Finset.sum_range_succ, add_assoc, ev, ex']
    · have bad : ∃ i, q ≤ responseOf (bytes v.val) m.val i := not_not.1 fun k => c (hok.2 (wide.2 k))
      refine note_spec first j (by omega) (fun f => cont (it', s, f)) fun y hy => ⟨_, rfl, ?_, l, red, fun z0 => ?_⟩
      · rw [firstAt_succ, ← f, ev, if_pos (decide_eq_true bad)]; exact hy
      · exact absurd z0 (by show y.val ≠ 0; rw [hy]; split <;> omega)
  · rintro it it' ⟨s, first⟩ e ⟨f, l, red, val⟩
    unfold coordinator.add_responses_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [show vs.len.val = vs.val.length by simp] at f val
    exact ⟨_, rfl, f, l, red, val⟩
omit X in
theorem vq_polys {n : ℕ} (v : List Poly) : vq v n = polys (fqs n v) := by
  rw [← toVec_vq]
  ext l hl i hi
  simp [polys, Fips204.toVec, finProdFinEquiv, Fin.divNat, Fin.modNat, Nat.add_mul_div_left, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
/-- assemble_for under the key of a group, on a pick. -/
theorem assemble_pick {r : Row} {g : group.Group} {rec : Record r} (hg : IsGroup φ O g rec) {x : steer.Pick} {p : Picked}
    (hx : IsPick x p) (z : Slice Poly) (hz : AllRed z.val 5) (sig : Slice U8) (hs : sig.val.length = 3309) :
    mldsa.verify.PublicKey.assemble_for g.key x.c x.hash.to_slice z x.w1.deref sig ⦃ done out =>
      ∀ v, fqs 5 z.val = v + Rime.shiftOf p.C.shift → signatureOf O rec p v = if done then some (bytes out.val) else none ⦄ := by
  obtain ⟨row, gid, pk, ⟨set, a, t1, tr⟩, _, _, _, _⟩ := g
  obtain rfl : set = .MlDsa65 := hg.set
  refine spec_mono (Refine.Mldsa.assemble_for_spec ⟨.MlDsa65, a, t1, tr⟩ (hat (O.mat rec.rho)) x.c _ z _ sig hg.key hx.c.1) ?_
  rintro ⟨done, out⟩ ⟨h1, -, h3⟩ v hv
  have l48 : x.hash.val.length = 48 := by simp [params.HASH]
  have l4 : Fips204.ml65.lambda / 4 = 48 := by decide
  have ls : Fips204.ml65.sigLen = 3309 := rfl
  have ec : centre1 (rq x.c) = Vector.ofFn p.c := by
    rw [← hx.c.2, ← chal_get _ hx.c.1]; exact (Vector.ofFn_getElem ..).symm
  have e : signatureOf O rec p v = Refine.Mldsa.assembleOn Fips204.ml65 (hat (O.mat rec.rho)) (centre1 (rq x.c)) (pkBytes rec)
      ((bytes x.hash.to_slice.val).take (Fips204.ml65.lambda / 4)) (vq z.val 5) (vi x.w1.deref.val 6) := by
    rw [signatureOf, ec, to_slice_val, List.take_of_length_le (by rw [bytes_length]; omega), hx.hash, vq_polys, hv, deref_val, hx.w1.2.2]
  rw [e]
  cases done with
  | true => exact h3 rfl
  | false =>
    refine Option.not_isSome_iff_eq_none.1 fun k => Bool.false_ne_true (h1.2 ⟨?_, hs.trans ls.symm, hz, ?_, k⟩)
    · rw [to_slice_val, l48]; exact l4.le
    · rw [deref_val, hx.w1.1]; exact le_rfl

theorem desk_responded_claim : ∀ r ∈ rows, ∀ s rec d g, IsDesk φ O r s rec d → (links φ O r).group g rec →
    ∀ vs : Slice (alloc.vec.Vec U8), coordinator.Session.responded s g vs ⦃ y =>
    if d.stage ≠ 4 ∨ vs.length ≠ r.N then Refuses y.1 .refused ∧ IsDesk φ O r y.2 rec d else
    match firstOff (owned vs.val) (3680 * d.asked.length) with
    | some j => Refuses y.1 (.party (j + 1)) ∧ IsDesk φ O r y.2 rec d
    | none => match firstWideAll (owned vs.val) d.asked.length with
      | some j => Refuses y.1 (.party (j + 1)) ∧ IsDesk φ O r y.2 rec d
      | none => Gives y.1 (fun out => out.map (fun v => bytes v.val) = firstSignature φ O rec d (owned vs.val)) ∧
          IsDesk φ O r y.2 rec { d with stage := 5 } ⦄ := by
  intro r hr s rec d g hs hg vs
  have hg : IsGroup φ O g rec := hg
  have ⟨_, _, n25⟩ := (tame hr).sizes
  have big := usize_big
  have lp := hs.picks.length_eq
  have few := hs.few
  unfold coordinator.Session.responded coordinator.Session.responded_loop
  refine spec_bind (ready_own hs hg _ _) fun y hy => ?_
  by_cases c : d.stage ≠ 4 ∨ vs.length ≠ r.N
  · rw [if_pos (by simpa using c)] at hy
    simp only [if_pos c, hy, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨⟨_, rfl, rfl⟩, hs⟩
  rw [if_neg (by simpa using c)] at hy
  have lv : vs.val.length = r.N := not_not.1 (not_or.1 c).2
  have st : d.stage = 4 := not_not.1 (not_or.1 c).1
  simp only [if_neg c, hy, try_ok, bind_tc_ok]
  step as ⟨len, hlen⟩
  refine spec_bind (Usize.mul_spec (by rw [hlen, vec_len_val]; omega)) fun n hn => spec_bind (misfit_spec vs _ (by omega)) fun j hj => ?_
  rw [hn, hlen, vec_len_val, lp] at hj
  cases off : firstOff (owned vs.val) (3680 * d.asked.length) with
  | some n =>
    rw [off] at hj
    simp only [require_some hj, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨blames hj, hs⟩
  | none =>
  rw [off] at hj
  simp only [require_zero hj, try_ok, bind_tc_ok]
  let sg (m : ℕ) := (d.asked[m]?).bind fun k => (pickOf φ O rec d k).bind fun p =>
    signatureOf O rec p (∑ j : r.Party, fun i => ((responseOf ((owned vs.val).getD j.val []) m i : ℕ) : Fq))
  let I (n : ℕ) (x : Option (alloc.vec.Vec U8) × U16) := x.2.val = (firstWideAll (owned vs.val) n).elim 0 (· + 1) ∧
    (x.2.val = 0 → x.1.map (fun v => bytes v.val) = (List.range n).findSome? sg)
  refine spec_bind (index_loop _ I (I d.asked.length) _ _ _ (by simp) ⟨rfl, fun _ => rfl⟩ ?_ ?_) ?_
  · rintro m it it' ⟨found, wide⟩ hm e ⟨i1, i2⟩
    have hm : m.val < d.asked.length := by simpa [lp] using hm
    dsimp only at i1 i2
    obtain ⟨p, hp, pick⟩ := (List.forall₂_iff_get.1 hs.picks).2 m.val (by omega) hm
    unfold coordinator.Session.responded_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    step as ⟨x, hx⟩
    replace pick : IsPick x p := hx ▸ pick
    refine spec_bind (steer_offset_spec _ pick.offset) fun z ⟨z1, z2, z3⟩ => ?_
    refine spec_bind (add_responses_spec vs m _ (by omega) (by omega) (fun j hj => by
      rw [fits_of_none off (owned_length _ ▸ hj)]; omega) z1 z2) ?_
    rintro ⟨first, y⟩ ⟨f1, y1, y2, y3⟩
    simp only [uncurry_apply_pair]
    have pass : (if wide = 0#u16 then ok ((⟨y⟩ : alloc.vec.Vec Poly), first) else ok (⟨y⟩, wide) : Result _) ⦃ u w => u = ⟨y⟩ ∧
        w.val = (firstWideAll (owned vs.val) (m.val + 1)).elim 0 (· + 1) ∧ (w.val = 0 → wide.val = 0 ∧ first.val = 0) ⦄ := by
      unfold firstWideAll at i1 ⊢
      rw [List.range_succ, List.findSome?_append]
      generalize List.findSome? _ (List.range m.val) = o at i1
      split <;> rename_i k <;> rw [spec_ok]
      · cases o with
        | none => exact ⟨rfl, by simpa using f1, fun h => ⟨i1, h⟩⟩
        | some _ => rw [k] at i1; cases i1
      · cases o with
        | none => exact absurd (UScalar.eq_of_val_eq i1) k
        | some _ => exact ⟨rfl, i1, fun h => by rw [i1] at h; cases h⟩
    refine spec_bind pass ?_
    rintro ⟨_, w⟩ ⟨rfl, w1, w2⟩
    simp only [uncurry_apply_pair]
    step as ⟨sl, hsl⟩
    step as ⟨sig, hsig⟩
    have here : sg m.val = signatureOf O rec p (summed (owned vs.val) m.val r.N) := by
      have hp : pickOf φ O rec d d.asked[m.val] = some p := hp
      show (d.asked[m.val]?).bind _ = _
      rw [List.getElem?_eq_getElem hm, Option.bind_some, hp, Option.bind_some, summed, Finset.sum_range]
    cases found with
    | some σ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      refine (spec_ok _).2 ⟨_, rfl, w1, fun h => ?_⟩
      rw [List.range_succ, List.findSome?_append, ← i2 (w2 h).1, Option.map_some, Option.some_or]
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      refine spec_bind (assemble_pick hg pick _ (by rw [deref_val]; exact y2) sig.slice (by
        show sig.val.length = _; rw [hsig, List.length_replicate, hsl]; rfl)) ?_
      rintro ⟨done, out⟩ hd
      have fin (h : w.val = 0) : (List.range (m.val + 1)).findSome? sg = if done then some (bytes out.val) else none := by
        rw [List.range_succ, List.findSome?_append, ← i2 (w2 h).1, List.findSome?_singleton, here, Option.map_none, Option.none_or]
        exact hd _ (by rw [deref_val]; exact (y3 (w2 h).2).trans (by rw [lv, add_comm]; exact congrArg _ z3))
      simp only [uncurry_apply_pair]
      split <;> rename_i k <;> rw [spec_ok]
      · exact ⟨_, rfl, w1, fun h => by rw [fin h, if_pos k]; rfl⟩
      · exact ⟨_, rfl, w1, fun h => by rw [fin h, if_neg k]; rfl⟩
  · rintro it it' ⟨found, wide⟩ e h
    unfold coordinator.Session.responded_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [lp] using h⟩
  rintro ⟨found, wide⟩ ⟨i1, i2⟩
  dsimp only at i1 i2
  simp only [uncurry_apply_pair]
  cases bad : firstWideAll (owned vs.val) d.asked.length with
  | some n =>
    rw [bad] at i1
    simp only [require_some i1, try_err, passed_on, bind_tc_ok, spec_ok]; exact ⟨blames i1, hs⟩
  | none =>
  rw [bad] at i1
  simp only [require_zero i1, try_ok, bind_tc_ok, spec_ok]
  exact ⟨⟨_, rfl, i2 i1⟩, hs.gid, rfl, hs.digests, hs.sum, hs.mu, fun _ => hs.seeds (by omega), hs.picks,
    fun h => absurd h (by show ¬ 5 ≤ 3; omega), hs.few, hs.passed⟩
end AllLive.Tie
