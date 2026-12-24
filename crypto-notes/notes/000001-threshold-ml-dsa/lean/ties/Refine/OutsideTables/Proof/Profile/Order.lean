import Refine.OutsideTables.Proof.Profile.Arcs
/-! # The body of a request -/
noncomputable section
namespace Refine.OutsideTables.Proof.Rows
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open Common (Bytes)
variable {p : Profile}

theorem three {T : Type} (a : Array T 3#usize) : ∃ x y z, a.val = [x, y, z] := by
  have := a.property
  match h : a.val, this with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩
theorem inner_run (o : Order) : Order.inner o = ok (inner o) := by
  obtain ⟨x, y, z, e⟩ := three o.counts
  simp [Order.inner, inner, Array.index_usize, e]
theorem inner_val (o : Order) : (inner o).attempts.val = count o 0 ∧ (inner o).kits.val = count o 1 ∧ (inner o).coins.val = count o 2 := by
  obtain ⟨x, y, z, e⟩ := three o.counts
  simp [inner, count, e, nats]
theorem admits_iff (h : Row p) (o : Order) : Frazil.Admits p.inner (inner o) ↔
    count o 0 ≤ 128 ∧ count o 1 ≤ 512 ∧ count o 2 ≤ 128 ∧ 0 < count o 0 + count o 1 := by
  have v := inner_val o
  unfold Frazil.Admits
  rw [v.1, v.2.1, v.2.2, if_pos h.base.2.1, if_neg h.base.1.flat]
  simp [inner]
theorem fits_spec (h : Row p) (o : Order) : Order.fits o p ⦃ r => (r = true ↔ Fits p o) ⦄ := by
  obtain ⟨x, y, z, e⟩ := three o.counts
  have c : count o 1 = y.val := by simp [count, e, nats]
  have m : core.num.Usize.is_multiple_of y p.inner.slots = ok (decide (slots p ∣ count o 1)) := by
    rw [c, ← (slots_eq h).1]
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Nat.dvd_iff_mod_eq_zero]
    congr
  have i : Array.index_usize o.counts 1#usize = ok y := by simp [Array.index_usize, e]
  unfold Order.fits Profile.slots Fits
  simp only [i, m, inner_run, bind_tc_ok]
  refine spec_bind (Frazil.Proof.order_fits_on _ h.base.1.toTabled) fun b hb => ?_
  rw [admits_iff h] at hb
  split_ifs with c1 c2 c3
  · refine spec_mono (admits_spec h _) fun r hr => ?_
    have := hb.1 c1
    rw [hr]; exact ⟨fun a => ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, of_decide_eq_true c2, c3, a⟩, fun a => a.2.2.2.2.2.2⟩
  · exact (spec_ok _).2 ⟨nofun, fun a => (c3 a.2.2.2.2.2.1).elim⟩
  · exact (spec_ok _).2 ⟨nofun, fun a => (c2 (decide_eq_true a.2.2.2.2.1)).elim⟩
  · exact (spec_ok _).2 ⟨nofun, fun a => (c1 (hb.2 ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩)).elim⟩
theorem orderBytes_length (o : Order) : (orderBytes o).length = 16 := by simp [orderBytes]
theorem order_encode_spec (W : Words64) (o : Order) (salts : Slice U8) (hs : salts.val.length < 2 ^ 60) :
    Order.encode o salts ⦃ r => bytes r.val = orderBytes o ++ bytes salts.val ⦄ := by
  have := umax W
  have v := inner_val o
  unfold Order.encode
  rw [inner_run, bind_tc_ok]
  step as ⟨a, ha, la⟩
  step as ⟨x, back, hx, hb⟩
  simp only [lift, bind_tc_ok]
  have e : bytes (back (UScalar.cast .U8 o.turn)).val = le 2 (count o 0) ++ le 2 (count o 1) ++ le 2 (count o 2) ++ le 1 o.short.toNat ++ le 1 o.turn.val := by
    rw [hb, ← Frazil.Proof.cast8]
    simp only [alloc.vec.Vec.set_val_eq, bytes, List.map_set]
    rw [show List.map byte a.val = bytes a.val from rfl, ha, Frazil.orderBytes, v.1, v.2.1, v.2.2,
      List.set_append_right _ _ (by simp)]
    simp [inner, le]
  have l := congrArg List.length e
  simp only [bytes_length, List.length_append, le_length] at l
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  · simp only [hb, List.length_append, l, Array.val_to_slice, Array.length_eq] at *; scalar_tac
  rw [hc, hb, bytes_append, bytes_append, e, Array.val_to_slice, u64_to_le, orderBytes]
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (e : le n a = le n b) : a = b := by
  have := congrArg number e
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem order_ext {o o' : Order} (a : ∀ k < 3, count o k < 65536) (a' : ∀ k < 3, count o' k < 65536) (t : o.turn.val < 256) (t' : o'.turn.val < 256)
    (e : orderBytes o = orderBytes o') : o = o' := by
  unfold orderBytes at e
  obtain ⟨e, e6⟩ := List.append_inj' e (by simp)
  obtain ⟨e, e5⟩ := List.append_inj' e (by simp)
  obtain ⟨e, e4⟩ := List.append_inj' e (by simp)
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp)
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  have c1 := le_inj (a 0 (by omega)) (a' 0 (by omega)) e1
  have c2 := le_inj (a 1 (by omega)) (a' 1 (by omega)) e2
  have c3 := le_inj (a 2 (by omega)) (a' 2 (by omega)) e3
  have c4 : o.short = o'.short := by
    have := le_inj (n := 1) (by cases o.short <;> simp) (by cases o'.short <;> simp) e4
    revert this; cases o.short <;> cases o'.short <;> simp
  have c5 := UScalar.eq_of_val_eq (le_inj (n := 1) t t' e5)
  have c6 := UScalar.eq_of_val_eq (le_inj (n := 8) o.signers.hBounds o'.signers.hBounds e6)
  obtain ⟨x, y, z, u⟩ := three o.counts
  obtain ⟨x', y', z', u'⟩ := three o'.counts
  have c : o.counts = o'.counts := Aeneas.Std.Array.ext _ _ (nats_inj (by simpa [count, u, u', nats] using And.intro c1 (And.intro c2 c3)))
  cases o; cases o'
  simp only [Order.mk.injEq] at *
  exact ⟨c, c4, c5, c6⟩
theorem fits_small (h : Row p) {o : Order} (f : Fits p o) : (∀ k < 3, count o k < 65536) ∧ o.turn.val < 256 := by
  have := sizes h
  obtain ⟨a, b, c, -, -, d, -⟩ := f
  refine ⟨fun k hk => ?_, by omega⟩
  interval_cases k <;> omega
theorem orderBytes_inj (h : Row p) {o o' : Order} (f : Fits p o) (f' : Fits p o') (e : orderBytes o = orderBytes o') : o = o' :=
  order_ext (fits_small h f).1 (fits_small h f').1 (fits_small h f).2 (fits_small h f').2 e

theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := a.isLt
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    exact congrArg (· :: x) (Fin.ext (by simp [Nat.mod_eq_of_lt this]))
theorem number_concat (x : Bytes) (a : Fin 256) : number (x ++ [a]) = number x + a.val * 2 ^ (8 * x.length) := by
  simp [number, Nat.ofDigits_append, pow_mul, Nat.mul_comm]
theorem counts_spec (b : Slice U8) (hb : 16 ≤ b.val.length) (c : Array Usize 3#usize) :
    Order.decode_loop0 ⟨0#usize, 3#usize⟩ b c ⦃ r => ∀ k < 3, (r.val[k]!).val = number (((bytes b.val).drop (2 * k)).take 2) ⦄ := by
  have := usize_big
  unfold Order.decode_loop0
  refine spec_mono (fill_loop _ (fun k (x : Usize) => x.val = number (((bytes b.val).drop (2 * k)).take 2)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (by simp) hk
  · intro i it it' x _ hi e _ _
    have hi : i.val < 3 := hi
    simp only [Order.decode_loop0.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨j', hj'⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    have c : ∀ x : U8, (UScalar.cast .Usize x).val = x.val := fun x => by scalar_tac
    have cu := c u; have cv := c v; have := u.hBounds; have := v.hBounds
    step as ⟨w, hw⟩
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    refine ⟨y, ?_, by rw [ha]⟩
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp [number, bytes, hy, hw, hu, hv, hj, hk, hj', c, Nat.ofDigits_cons]
  · intro it it' x e
    simp only [Order.decode_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem signers_spec (b : Slice U8) (hb : 16 ≤ b.val.length) :
    Order.decode_loop1 ⟨0#usize, 8#usize⟩ b 0#u64 ⦃ r => r.val = number (((bytes b.val).drop 8).take 8) ⦄ := by
  have := usize_big
  unfold Order.decode_loop1
  refine index_loop _ (fun k (x : U64) => x.val = number (((bytes b.val).drop 8).take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < 8 := hi
    simp only [Order.decode_loop1.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy⟩
    have c : (UScalar.cast .U64 u).val = u.val := by scalar_tac
    have ub : u.val < 2 ^ 8 := u.hBounds
    have l : (((bytes b.val).drop 8).take i.val).length = i.val := by simp; omega
    have hy : y.val = u.val * 2 ^ (8 * i.val) := by
      rw [hy, c, hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc u.val * 2 ^ (8 * i.val) < 2 ^ 8 * 2 ^ (8 * i.val) := Nat.mul_lt_mul_of_pos_right ub (Nat.two_pow_pos _)
        _ ≤ 2 ^ 64 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
        _ = U64.size := by simp [U64.size, U64.numBits]
    have lt : x.val < 2 ^ (8 * i.val) := by have := number_lt (((bytes b.val).drop 8).take i.val); rwa [l, ← hx, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
    refine ⟨_, rfl, ?_⟩
    rw [Scalar.or_high lt hy, List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some, number_concat, l, hx]
    simp [bytes, hu, hj]
  · intro it it' x e hx
    simp only [Order.decode_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem order_decode_spec (W : Words64) (h : Row p) (b : Slice U8) : Order.decode p b ⦃ r => Matches (· = ·) r (orderOf p (bytes b.val)) ⦄ := by
  have := umax W; have := sizes h
  unfold Order.decode orderOf
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  split
  · rw [spec_ok, if_pos (.inl (by simp; scalar_tac))]; rfl
  have hl : b.val.length = 16 + 64 * p.t.val := by scalar_tac
  step as ⟨s, hs⟩
  have six : ((bytes b.val).getD 6 0).val = s.val := by rw [bytes_getD (by omega), hs]
  split
  · rw [spec_ok, if_pos (.inr (by scalar_tac))]; rfl
  rw [if_neg (by simp only [bytes_length]; scalar_tac)]
  refine spec_bind (counts_spec b (by omega) _) fun c hc => spec_bind (signers_spec b (by omega)) fun S hS => ?_
  step as ⟨s', hs'⟩
  step as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  generalize ho : (⟨c, decide (s' = 1#u8), UScalar.cast .Usize t, S⟩ : Order) = o
  have cv : ∀ k < 3, count o k = number (((bytes b.val).drop (2 * k)).take 2) := fun k hk => by
    obtain ⟨x, y, z, e⟩ := three c
    rw [← hc k hk, ← ho]
    interval_cases k <;> simp [count, e, nats]
  have part : ∀ a n, a + n ≤ 16 → le n (number (((bytes b.val).drop a).take n)) = ((bytes b.val).drop a).take n := fun a n c => by
    have := le_number (((bytes b.val).drop a).take n)
    rwa [show (((bytes b.val).drop a).take n).length = n by simp; omega] at this
  have one : ∀ a (c : a < b.val.length), ((bytes b.val).drop a).take 1 = le 1 b.val[a].val := fun a c => by
    rw [le_one, List.drop_eq_getElem_cons (by simpa using c)]; simp [bytes]
  have tv : o.turn.val = t.val := by rw [← ho]; scalar_tac
  have eo : orderBytes o = (bytes b.val).take 16 := by
    have sv : o.short.toNat = s.val := by rw [← ho, hs', ← hs]; by_cases e : s = 1#u8 <;> simp [e]; scalar_tac
    unfold orderBytes
    rw [cv 0 (by omega), cv 1 (by omega), cv 2 (by omega), part _ _ (by omega), part _ _ (by omega), part _ _ (by omega), sv, tv, hs, ht,
      ← one 6 (by omega), ← one 7 (by omega), show o.signers = S by rw [← ho], hS, part _ _ (by omega),
      show 16 = 2 + 2 + 2 + 1 + 1 + 8 from rfl, List.take_add, List.take_add, List.take_add, List.take_add, List.take_add]
    rfl
  have small : (∀ k < 3, count o k < 65536) ∧ o.turn.val < 256 := ⟨fun k hk => by
    rw [cv k hk]; exact (number_lt _).trans_le (Nat.pow_le_pow_right (by omega) (List.length_take_le ..)), by rw [tv]; exact t.hBounds⟩
  refine spec_bind (fits_spec h o) fun f hf => ?_
  split
  · have ex : ∃ o, Fits p o ∧ orderBytes o = (bytes b.val).take 16 := ⟨o, hf.1 ‹_›, eo⟩
    rw [spec_ok, dif_pos ex]
    exact orderBytes_inj h (hf.1 ‹_›) ex.choose_spec.1 (eo.trans ex.choose_spec.2.symm)
  · rw [spec_ok, dif_neg]; rfl
    rintro ⟨o', a', e'⟩
    obtain rfl := order_ext small.1 (fits_small h a').1 small.2 (fits_small h a').2 (eo.trans e'.symm)
    exact ‹¬ _› (hf.2 a')
/-- The batch that a body names is admitted and has these bytes. -/
theorem orderOf_ok {b : Bytes} {o : Order} (e : orderOf p b = .ok o) : Fits p o ∧ orderBytes o = b.take 16 ∧ b.length = 16 + 64 * p.t.val := by
  unfold orderOf at e
  split_ifs at e with a c
  cases e
  exact ⟨c.choose_spec.1, c.choose_spec.2, by omega⟩

end Refine.OutsideTables.Proof.Rows
