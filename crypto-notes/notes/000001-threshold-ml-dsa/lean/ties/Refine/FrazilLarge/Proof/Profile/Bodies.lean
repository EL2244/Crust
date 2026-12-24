import Refine.FrazilLarge.Proof.Profile.Parts
import Refine.FrazilLarge.Proof.Profile.Sets
/-! Orders and the body of a request. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Calls
namespace Proof

theorem test_bind {α : Type} (c : Prop) [Decidable c] (e : Abort) (f : Unit → Except Abort α) :
    test c e >>= f = if c then f () else .error e := by
  unfold test
  by_cases h : c
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl
/-- The order that four bytes name. -/
def named (b : Bytes) : Order := ⟨byteAt b 0 = 1, word (byteAt b 1 + 256 * byteAt b 2), byteAt b 3 = 1⟩
theorem orderOf_eq (b : Bytes) : orderOf b = if b.length = 4 ∧ byteAt b 0 ≤ 1 ∧ byteAt b 3 ≤ 1 then
    if Bounded (named b) then .ok (named b) else .error .Order else .error .Malformed := by
  simp only [orderOf, test_bind]; congr
theorem orderOf_ok {b : Bytes} {o : Order} (h : orderOf b = .ok o) : Bounded o ∧ orderBytes o = b := by
  rw [orderOf_eq] at h
  split_ifs at h with c d
  obtain rfl := Except.ok.inj h
  refine ⟨d, ?_⟩
  match b, c with
  | [x, y, z, w], c =>
    have := y.isLt
    have := z.isLt
    simp only [byteAt, List.getD_cons_zero, List.getD_cons_succ] at c
    simp only [orderBytes, named, byteAt, List.getD_cons_zero, List.getD_cons_succ, word_val (show y.val + 256 * z.val < 2 ^ 32 by omega), le_succ,
      show ∀ k, le 0 k = [] from fun _ => rfl, List.cons_append, List.nil_append, List.cons.injEq, and_true, Fin.ext_iff, Fin.val_ofNat]
    refine ⟨?_, by omega, by omega, ?_⟩
    · obtain e | e : x.val = 0 ∨ x.val = 1 := by omega
      all_goals simp [e]
    · obtain e | e : w.val = 0 ∨ w.val = 1 := by omega
      all_goals simp [e]
theorem byteAt_bytes {l : List U8} {i : ℕ} (h : i < l.length) : byteAt (bytes l) i = l[i].val := bytes_getD h

theorem attempts_spec (o : Order) : Order.attempts o ⦃ r => (r = true ↔ Attempts o) ⦄ := by
  unfold Order.attempts Attempts
  split <;> simp_all
theorem loads_spec (o : Order) : Order.loads o ⦃ r => (r = true ↔ Loads o) ⦄ := by
  unfold Order.loads items.Order.Insts.CoreCmpPartialEqOrder.eq Loads items.LOAD
  split_ifs <;> simp_all [UScalar.eq_equiv]
theorem order_encode_spec (o : Order) : Order.encode o ⦃ r => bytes r.val = orderBytes o ⦄ := by
  have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  unfold Order.encode orderBytes
  step*
  have e : le 2 o.count.val = le 1 o.count.val ++ le 1 i2.val := by
    rw [i2_post, Nat.shiftRight_eq_div_pow]; simp [le, List.range_succ]
  rw [e, ← i_post, ← i4_post, le_one, le_one, ← cast8, ← cast8]
  simp [*, alloc.slice.Slice.into_vec, Array.make]
theorem order_fits_spec (o : Order) : Order.fits o ⦃ r => (r = true ↔ Bounded o) ⦄ := by
  have most : ∀ i : Usize, i.val = o.kits.toNat → Array.index_usize items.MOST i ⦃ r => r.val = if o.kits then 576 else 144 ⦄ := fun i hi => by
    have := o.kits.toNat_le
    step as ⟨r, hr⟩
    cases c : o.kits <;> simp [c] at hi <;> simp [hr, items.MOST, hi]
  have last : (1 ≤ o.count.val ∨ Loads o) → (do
      let i ← lift (UScalar.cast_fromBool .Usize o.kits)
      let i1 ← Array.index_usize items.MOST i
      if o.count ≤ i1 then
        let b ← if o.kits then .ok o.short else .ok false
        .ok (¬ b)
      else .ok false : Result Bool) ⦃ r => (r = true ↔ Bounded o) ⦄ := fun c => by
    step as ⟨i, hi⟩
    step with most as ⟨m, hm⟩
    unfold Bounded
    rw [← hm]
    split
    · have : o.count.val ≤ m.val := by scalar_tac
      clear hm
      split <;> simp [*]
    · have : ¬ o.count.val ≤ m.val := by scalar_tac
      simp [this]
  unfold Order.fits
  split
  · exact last (.inl (by scalar_tac))
  · step with loads_spec as ⟨b, hb⟩
    split
    · exact last (.inr (hb.1 ‹_›))
    · refine (spec_ok _).2 ⟨nofun, fun c => ?_⟩
      rcases c.1 with d | d
      · scalar_tac
      · exact hb.2 d ▸ (‹¬ _› (hb.2 d)).elim
theorem order_decode_spec (b : Slice U8) : Order.decode b ⦃ r => Matches (· = ·) r (orderOf (bytes b.val)) ⦄ := by
  have := usize_big
  rw [orderOf_eq, bytes_length]
  unfold Order.decode
  dsimp only
  split
  · rw [if_neg (by scalar_tac)]; simp [Matches]
  have l : b.val.length = 4 := by scalar_tac
  have e0 := byteAt_bytes (l := b.val) (i := 0) (by omega)
  have e1 := byteAt_bytes (l := b.val) (i := 1) (by omega)
  have e2 := byteAt_bytes (l := b.val) (i := 2) (by omega)
  have e3 := byteAt_bytes (l := b.val) (i := 3) (by omega)
  step as ⟨x0, h0⟩
  split
  · rw [if_neg (by scalar_tac)]; simp [Matches]
  step as ⟨x3, h3⟩
  split
  · rw [if_neg (by scalar_tac)]; simp [Matches]
  rw [if_pos (by scalar_tac)]
  step as ⟨y0, g0⟩
  step as ⟨x1, h1⟩
  step as ⟨y1, g1⟩
  step as ⟨x2, h2⟩
  step as ⟨y2, g2⟩
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  step as ⟨y3, g3⟩
  have e : named (bytes b.val) = ⟨y0 = 1#u8, v, y3 = 1#u8⟩ := by
    rw [named, e0, e1, e2, e3, ← word_self v, g0, g3]
    simp only [UScalar.eq_equiv]
    congr 2
    scalar_tac
  rw [e]
  step with order_fits_spec as ⟨r, hr⟩
  split
  · rw [if_pos (hr.1 ‹_›)]; simp [Matches]
  · rw [if_neg (mt hr.2 ‹_›)]; simp [Matches]
theorem clamp_spec (x : Usize) : core.cmp.impls.OrdUsize.clamp x 1#usize 16#usize ⦃ r => r.val = max 1 (min 16 x.val) ⦄ := by
  unfold core.cmp.impls.OrdUsize.clamp UScalar.clamp
  rw [show massert _ = .ok () from by simp [massert], bind_tc_ok]
  split_ifs <;> simp only [spec_ok] <;> scalar_tac
theorem fold_spec (o : Order) {p : Profile} (h : Seated p) : Order.fold o p ⦃ r => r.val = foldOf p o ⦄ := by
  unfold Order.fold foldOf
  step with attempts_spec as ⟨b, hb⟩
  split
  · have a := hb.1 ‹_›
    have := a.2
    rw [if_pos a]
    step with values_spec h as ⟨v, hv⟩
    step as ⟨i, hi⟩
    step with clamp_spec as ⟨c, hc⟩
    step as ⟨k, hk⟩
    rw [Nat.log2_eq_log_two] at hk
    have l : Nat.log 2 c.val < 5 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    have : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    step as ⟨r, hr⟩
    rw [hr, usize_shl (by omega), hk, hc, hi, hv]
  · rw [if_neg (mt hb.2 ‹_›)]; simp
theorem sets_spec (o : Order) {p : Profile} (h : Seated p) : Order.sets o p ⦃ r => r.val = setsOf p o ⦄ := by
  have := h.values
  unfold Order.sets setsOf upTo
  step with values_spec h as ⟨v, hv⟩
  step as ⟨r, hr⟩
  rw [hr, hv]

theorem arr_nil : arr 64#usize (fix _ []) = Array.repeat 64#usize 0#u8 := by
  refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp [arr, unbytes, fix]; rfl
/-- The bytes before the digest of a load, and that digest. -/
def headOf (k : Profile) : ℕ := if k.absent then 5 + setLength k else 4
def loadOf (k : Profile) (b : Bytes) : Array U8 64#usize := arr 64#usize (fix _ (b.drop (headOf k)))
theorem seatOf_short {k : Profile} {b : Bytes} (h : ¬ headOf k ≤ b.length) : seatOf k b = .error .Malformed := by
  simp only [seatOf, test_bind]; exact if_neg h
theorem seatOf_bad {k : Profile} {b : Bytes} {e} (h : headOf k ≤ b.length) (eo : orderOf (b.take 4) = .error e) : seatOf k b = .error e := by
  simp only [seatOf, test_bind, eo]; exact if_pos h
theorem seatOf_order {k : Profile} {b : Bytes} {o} (h : headOf k ≤ b.length) (eo : orderOf (b.take 4) = .ok o) : seatOf k b =
    if b.length = headOf k + if k.absent ∧ Attempts o then 64 else 0 then
      if k.absent then (among k (setOf ((b.drop 4).take (setLength k))) (byteAt b (headOf k - 1))).elim (.error .Order)
        fun p => .ok (o, ⟨p, loadOf k b⟩)
      else if Loads o then .error .Order else .ok (o, ⟨k, loadOf k b⟩)
    else .error .Malformed := by
  simp only [seatOf, test_bind, eo]
  refine (if_pos h).trans (if_congr Iff.rfl (if_congr Iff.rfl ?_ ?_) rfl)
  · unfold headOf; cases among .. <;> rfl
  · by_cases h : Loads o
    · rw [if_pos h, if_neg (not_not.2 h)]
    · rw [if_neg h, if_pos h]; rfl
theorem seatOf_ok {k : Profile} (h : Listed k) {b : Bytes} {x : Order × Seat} (e : seatOf k b = .ok x) :
    Bounded x.1 ∧ Part k x.2.profile ∧ bodyOf k x.1 x.2 = b := by
  have l : headOf k ≤ b.length := by
    by_contra c
    rw [seatOf_short c] at e; cases e
  cases eo : orderOf (b.take 4) with
  | error _ => rw [seatOf_bad l eo] at e; cases e
  | ok o =>
    obtain ⟨ho, eb⟩ := orderOf_ok eo
    rw [seatOf_order l eo] at e
    have l' : b.length = headOf k + if k.absent ∧ Attempts o then 64 else 0 := by
      by_contra c
      rw [if_neg c] at e; cases e
    rw [if_pos l'] at e
    unfold bodyOf
    unfold loadOf headOf at *
    cases c : k.absent
    · simp only [c, Bool.false_eq_true, if_false, false_and, Nat.add_zero] at e l' ⊢
      split at e
      · cases e
      obtain rfl := Except.ok.inj e
      exact ⟨ho, h.part, by rw [eb, List.append_nil, List.take_of_length_le l'.le]⟩
    · simp only [c, if_true, true_and] at e l l' ⊢
      unfold among at e
      split at e
      swap; · cases e
      rename_i a
      obtain rfl := Except.ok.inj e
      refine ⟨ho, ⟨_, _, if_pos a⟩, ?_⟩
      dsimp only
      have e3 : le 1 (byteAt b (5 + setLength k - 1)) = (b.drop (4 + setLength k)).take 1 := by
        rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem (by omega), byteAt, List.getD_eq_getElem _ _ (by omega)]
        simp [le, show 5 + setLength k - 1 = 4 + setLength k by omega]
      have e4 : (if Attempts o then bytes (arr 64#usize (fix _ (b.drop (5 + setLength k)))).val else []) = b.drop (4 + setLength k + 1) := by
        rw [show 4 + setLength k + 1 = 5 + setLength k by omega]
        split
        · rw [bytes_arr, ofFn_fix _ _ (by simp [*])]
        · rw [List.drop_of_length_le (by simp [*])]
      rw [a.members h, a.slots_eq h, setBytes_setOf (by simp; omega), eb, e3, e4, ← List.append_assoc, ← List.append_assoc, ← List.take_add,
        ← List.take_add, List.take_append_drop]

variable [W : Fact Words64]
theorem body_spec (s : Seat) (k : Profile) (o : Order) (h : Listed k) : Seat.body s k o ⦃ r => bytes r.val = bodyOf k o s ⦄ := by
  have := usize_big
  have := h.seated.setLength_le
  unfold Seat.body bodyOf
  step with order_encode_spec as ⟨v, hv⟩
  have l : v.val.length = 4 := by simpa using congrArg List.length hv
  split
  · step with members_spec as ⟨m, hm⟩
    step with put_set_spec as ⟨u, hu⟩
    have lu : u.val.length = setLength k := by simpa using congrArg List.length hu
    step with extend_spec v u.deref (by simp; omega) as ⟨x1, h1⟩
    step as ⟨i, hi⟩
    have l1 : x1.val.length = 4 + setLength k := by simp [h1, l, lu]
    step as ⟨x2, h2⟩
    have l2 : x2.val.length = 5 + setLength k := by simp [h2, l1]; omega
    step with attempts_spec as ⟨b, hb⟩
    step as ⟨j, hj⟩
    have := b.toNat_le
    step as ⟨n, hn⟩
    step as ⟨t, ht⟩
    step as ⟨r, hr⟩
    rw [hr, h2, h1, ← hv, ← cast8, ← hi, ← hm, ← deref_val m, ← hu, ht]
    cases b
    · simp [mt hb.2, hn, hj]
    · simp [hb.1 rfl, hn, hj]
  · simp [hv]
theorem read_spec (k : Profile) (h : Listed k) (b : Slice U8) : Seat.read k b ⦃ r => Matches (· = ·) r (seatOf k (bytes b.val)) ⦄ := by
  have := usize_big
  have := h.seated.setLength_le
  have := k.absent.toNat_le
  unfold Seat.read
  step with set_bytes_spec as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have : i1.val * i2.val ≤ 14 * 1 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, h3⟩
  step as ⟨head, hh⟩
  have eh : head.val = headOf k := by
    rw [hh, h3, h2, h1, hi, headOf]; cases k.absent <;> simp; omega
  split
  · rw [seatOf_short (by rw [bytes_length]; scalar_tac)]; simp [Matches]
  have l : headOf k ≤ (bytes b.val).length := by rw [bytes_length]; scalar_tac
  have l0 : head.val ≤ b.val.length := by scalar_tac
  step as ⟨s, hs, _⟩
  step with order_decode_spec as ⟨r, hr⟩
  rw [hs, show bytes (b.val.slice 0 4) = (bytes b.val).take 4 by simp [bytes_take]] at hr
  cases eo : orderOf ((bytes b.val).take 4) <;> rw [eo] at hr <;> rcases r with o | e <;> try exact hr.elim
  · rw [seatOf_bad l eo, ← show e = _ from hr]
    simp [core.result.Result.Insts.CoreOpsTry.branch, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain rfl : o = _ := hr
  rw [seatOf_order l eo, bytes_length]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  apply spec_bind (Pₘ := fun x : Bool × Bool => x.1 = k.absent ∧ (x.2 = true ↔ k.absent ∧ Attempts o))
  · split
    · step with attempts_spec as ⟨a, ha⟩
      simp [*]
    · simp [*]
  rintro ⟨_, b2⟩ ⟨rfl, hb⟩
  dsimp only at hb ⊢
  have := b2.toNat_le
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  have e8 : i8.val = headOf k + if k.absent ∧ Attempts o then 64 else 0 := by
    rw [h8, h7, h6, eh]
    cases b2
    · rw [if_neg (mt hb.2 (by simp))]; rfl
    · rw [if_pos (hb.1 rfl)]; rfl
  rw [← e8]
  split
  · rw [if_neg (by scalar_tac)]; simp [Matches]
  have l1 : b.val.length = i8.val := by scalar_tac
  rw [if_pos l1]
  split
  · rename_i c
    step as ⟨i10, h10⟩
    step as ⟨s1, back, g1, g2, g3⟩
    step as ⟨s2, g4, g5⟩
    step as ⟨s3, g6⟩
    step as ⟨i11, h11⟩
    step as ⟨s4, g7, g8⟩
    step with take_set_spec W.out as ⟨v, hv⟩
    step as ⟨i12, h12⟩
    step as ⟨i13, h13⟩
    step as ⟨i14, h14⟩
    rw [show ({ k with absent := true } : Profile) = k by rw [← c]]
    step with among_spec k h as ⟨p, hp⟩
    have e1 : bytes s4.val = ((bytes b.val).drop 4).take (setLength k) := by
      rw [g7, List.slice, bytes_take, bytes_drop, h11, eh, headOf, if_pos c]; congr 1; omega
    have e2 : i14.val = byteAt (bytes b.val) (headOf k - 1) := by
      rw [← eh, ← h12, byteAt_bytes (by omega), ← h13]; scalar_tac
    have e3 : back s3 = loadOf k (bytes b.val) := by
      refine Std.Array.ext _ _ (bytes_injective ?_)
      rw [g3, g6, g4, loadOf, ← eh, ← bytes_drop]
      split at e8
      · have l : (b.val.drop head.val).length = 64 := by simp; omega
        rw [bytes_arr, ofFn_fix _ _ (by simpa using l)]
        simp [List.setSlice!, l]
      · rw [List.drop_of_length_le (by omega), bytes_nil, arr_nil]
        simp [List.setSlice!]
    rw [deref_val, hv, e1, e2] at hp
    rw [← hp, e3]
    cases p <;> simp [Matches]
  · rename_i c
    step with loads_spec as ⟨a, ha⟩
    split
    · rw [if_pos (ha.1 ‹_›)]; simp [Matches]
    · rw [if_neg (mt ha.2 ‹_›), show ({ k with absent := false } : Profile) = k by rw [← Bool.eq_false_iff.2 c], loadOf,
        List.drop_of_length_le (by rw [if_neg fun d => c d.1] at e8; simp; omega), arr_nil]
      simp [Matches]

end Proof
end Refine.FrazilLarge
