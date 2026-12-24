import Refine.GraupelKeygen.Proof.LateBase
import Refine.GraupelReshare.Proof.Deal
/-! # src/late.rs: the values that an uploader deals -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Round24
abbrev Words := zeroize.Zeroizing (alloc.vec.Vec U32)
variable {ring : graupel_fhe.opening.Ring}
omit X in theorem int_mod (z : ℤ) {i : ℕ} (hi : i < 6) : (z : ZMod (GraupelFhe.prime i)).val = (z : ZQ).val % GraupelFhe.prime i := by
  have hp := Refine.Graupel.Residues.prime_bound i hi
  haveI : NeZero (GraupelFhe.prime i) := ⟨by omega⟩
  have := congrArg ZMod.val (map_intCast (ZMod.castHom (Refine.Graupel.six_dvd hi) (ZMod (GraupelFhe.prime i))) z)
  rw [← this, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]
omit X in theorem firstDigit_shares (c : ℕ) (hc : c ≤ 60) : firstDigit (188 + c) = 3284 + 18 * c := by
  induction c with
  | zero => exact firstDigit_end.1
  | succ c ih =>
    rw [← add_assoc, firstDigit, Finset.sum_range_succ, ← firstDigit, ih (by omega), (target_fine _ (by omega)).2.2.2 (by omega)]; omega
omit X in theorem own_digit (f : Lines) {c j : ℕ} (hc : c < 60) (hj : j < 18) :
    own f (At.m + (32980 + (18 * c + j))) = digitMask f (188 + c) j := by
  have e := ofDigit_first (c := 188 + c) (j := j) (by omega) (by rw [(target_fine _ (by omega)).2.2.2 (by omega)]; exact hj)
  rw [firstDigit_shares c (by omega)] at e
  simp only [own, At.m, At.bits, At.m2, At.m3, At.n, At.gamma]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 222786 + (32980 + (18 * c + j)) - 252482 = 3284 + 18 * c + j by omega, e]
omit X in theorem slice_upTo {α : Type} (n a b : ℕ) (f : ℕ → α) (h : b ≤ n) (hab : a ≤ b) :
    ((upTo n f).drop a).take (b - a) = upTo (b - a) fun k => f (a + k) :=
  List.ext_getElem (by simp; omega) fun k _ _ => by simp
omit X in theorem ints_slice {ty} {l : List (IScalar ty)} {n f} (h : ints l = upTo n f) (a b : ℕ) (hb : b ≤ n) (hab : a ≤ b) :
    ints (l.slice a b) = upTo (b - a) fun k => f (a + k) := by
  rw [List.slice, ints, List.map_take, List.map_drop, ← ints, h, slice_upTo n a b f hb hab]
omit X in theorem joined_loop (f : Lines) (each : Usize) (he : each.val = 18) (digits : Slice I64)
    (hd : ints digits.val = upTo 1080 fun k => own f (At.m + (32980 + k))) (i n : Usize) (hi : i.val < 6) (hn : n.val = 60) (o : Words)
    (ho : o.val.val.length < 2 ^ 20) : late.Own.dealt_loop0_loop0 ⟨0#usize, n⟩ each digits o i ⦃ o' =>
      nats o'.val.val = nats o.val.val ++ upTo 60 fun c => (dealt f (15360 + c) : ZQ).val % GraupelFhe.prime i.val ⦄ := by
  have := @usize_big
  have ld : digits.val.length = 1080 := by simpa using congrArg List.length hd
  unfold late.Own.dealt_loop0_loop0
  refine index_loop _ (fun k (o' : Words) => nats o'.val.val = nats o.val.val ++
    upTo k fun c => (dealt f (15360 + c) : ZQ).val % GraupelFhe.prime i.val) _ _ _ _ (by simp) (by simp [upTo]) ?_ ?_
  · intro c it it' o' hc en h'
    unfold late.Own.dealt_loop0_loop0.body
    simp only [en, bind_tc_ok, Refine.Graupel.Residues.zz_mut, plumb]
    have lo : o'.val.val.length = o.val.val.length + c.val := by simpa using congrArg List.length h'
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨x, ex, lx⟩
    step as ⟨p, ep⟩
    have hp : p.val = GraupelFhe.prime i.val := by
      rw [← Refine.Graupel.Residues.primes_get _ hi, ep, getElem!_pos]
    have bp := Refine.Graupel.Residues.prime_bound _ hi
    refine spec_bind (joined_spec x p 18 (digitMask f (188 + c.val)) (by
      rw [ex, ints_slice hd _ _ (by rw [e3, e2, he]; omega) (by rw [e1, e3, e2, he]; omega), show i3.val - i1.val = 18 by rw [e1, e3, e2, he]; omega]
      exact upTo_congr fun j hj => by rw [e1, he]; exact own_digit f (by omega) hj)
      (fun j _ => (mask_sizes f j (188 + c.val)).2.2.2.2.2.2.1.trans_lt (by norm_num))
      (by have := (Refine.Graupel.primes_val _ hi).2; omega)) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.push_spec o'.val r (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [upTo_succ, ← List.append_assoc, ← h', hv, nats_append, ← int_mod _ hi, dealt, if_neg (by omega), Nat.add_sub_cancel_left, ← hp, ← hr]; rfl
  · intro it it' o' en h'
    unfold late.Own.dealt_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h'⟩
theorem dealt_spec (hf : Forms U) (hr : IsRing ring) (o : late.Own) (f : Lines) (h : OwnIs o f) :
    late.Own.dealt o ring ⦃ v => Limbs 15420 v.val.val fun k => (dealt f k : ZQ) ⦄ := by
  have := @usize_big
  have l1 : o.secrets.val.val.length = 222784 := by simpa using congrArg List.length h.1
  have l2 : o.bare.val.val.length = 34188 := by simpa [At.long, At.m] using congrArg List.length h.2
  have eO : draws.places.OPENING.val = 15360 := by simp [draws.places.OPENING]
  unfold late.Own.dealt late.Own.dealt_loop0
  simp only [Refine.Graupel.Residues.zz_get, Refine.Graupel.Residues.zz_new, bind_tc_ok, Refine.Graupel.Residues.limbs_val]
  step as ⟨r, r1, r2⟩
  step as ⟨x, ex, lx⟩
  have hx : ints x.val = upTo 15360 fun k => secretMask f (At.ok + k) := by
    rw [ex, ints_slice h.1 _ _ (by rw [r2]; norm_num) (by omega), r1, r2]
    exact upTo_congr fun k hk => by rw [own, if_pos (by simp only [At.bits]; omega)]
  have lx' : x.val.length = 15360 := by simpa using congrArg List.length hx
  have at' (k) (hk : k < 15360) : x.val[k]!.val = secretMask f (At.ok + k) := by
    have := congrArg (·[k]?) hx
    simpa [ints, lx', hk, upTo] using this
  refine spec_bind (Refine.GraupelFhe.Ring.from_integers_spec' hr x (by omega) fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos x.val k hk, at' k (by omega)]
    exact (mask_sizes f (At.ok + k) 0).1.trans (by norm_num)) fun z hz => ?_
  refine spec_bind (Refine.GraupelFhe.Ring.residues_spec hr z.val.deref draws.places.OPENING _ (by omega) (by rw [deref_val]; exact hz))
    fun mask hm' => ?_
  have hm : Limbs 15360 mask.val.val fun k => (secretMask f (At.ok + k) : ZQ) := by
    rw [eO] at hm'
    exact ⟨hm'.1, fun i hi k hk => by
      rw [hm'.2 i hi k hk, Refine.GraupelFhe.coefficient_ofFirst _ _ hk, if_pos (by omega), at' k hk]⟩
  clear hm' hz at' hx
  refine spec_bind (claims_spec hf) fun all ha => ?_
  have la : all.val.length = 248 := by simpa using ha.length_eq
  step as ⟨i1, e1⟩
  step as ⟨c, ec⟩
  have hc : c.digits.val = 18 := by
    have := List.Forall₂.get ha (i := i1.val) (by scalar_tac) (by simp; scalar_tac)
    simp only [List.get_eq_getElem, List.getElem_range, ← ec] at this
    rw [this.2.1]; exact (target_fine _ (by scalar_tac)).2.2.2 (by scalar_tac)
  step as ⟨r1', a1, a2⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨r2', b1, b2⟩
  have e4' : i4.val = 32980 := by rw [e4, a2, e3, e2, hc]
  step as ⟨d, ed, ld⟩
  have hd : ints d.val = upTo 1080 fun k => own f (At.m + (32980 + k)) := by
    rw [ed, ints_slice h.2 _ _ (by simp only [b2]; norm_num) (by simp only [b2, e4']; norm_num)]; simp only [b2, e4']
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  refine spec_mono (index_loop _ (fun k (o' : Words) => nats o'.val.val = (List.range k).flatMap fun i =>
    upTo 15420 fun j => (dealt f j : ZQ).val % GraupelFhe.prime i) (fun o' : Words => nats o'.val.val = (List.range 6).flatMap fun i =>
    upTo 15420 fun j => (dealt f j : ZQ).val % GraupelFhe.prime i) _ _ _ (by simp) (by simp [nats]) ?_ ?_) fun o' h' =>
      Refine.GraupelReshare.Deal.limbs_of_nats (h'.trans
        (Refine.GraupelReshare.Values.flatMap_range 6 15420 fun i j => (dealt f j : ZQ).val % GraupelFhe.prime i))
  · intro i it it' o' hi en h'
    have hi' : i.val < 6 := by scalar_tac
    unfold late.Own.dealt_loop0.body
    simp only [en, bind_tc_ok, Refine.Graupel.Residues.zz_mut, Refine.Graupel.Residues.zz_get, plumb]
    have lo : o'.val.val.length = 15420 * i.val := by
      rw [← nats_length, h', List.length_flatMap]; simp [Nat.mul_comm]
    have lm := hm.1
    step as ⟨j1, f1⟩
    step as ⟨j2, f2⟩
    step as ⟨j3, f3⟩
    step as ⟨y, ey, ly⟩
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o'.val y (by scalar_tac) as ⟨v, ev⟩
    step as ⟨n, hn⟩
    refine spec_bind (joined_loop f c.digits hc d hd i n hi' hn ⟨v⟩ (by simp only [ev, List.length_append]; scalar_tac)) fun o2 h2 =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h2, List.range_succ, List.flatMap_append, ← h', ev, nats_append, List.append_assoc, List.flatMap_singleton,
      show upTo 15420 = upTo (α := ℕ) (15360 + 60) from rfl, upTo_add]
    refine congrArg (_ ++ ·) (congrArg (· ++ _) ?_)
    obtain ⟨p1, p2⟩ := Refine.GraupelReshare.Deal.piece_get hm hi'
    have : y.val = (mask.val.val.drop (15360 * i.val)).take 15360 := by
      rw [ey, List.slice, f1, f3, f2, eO]; congr 1 <;> [omega; (congr 1; omega)]
    rw [this]
    refine List.ext_getElem (by rw [nats_length, p1, upTo_length]) fun k h1 h2 => ?_
    rw [upTo_length] at h2
    have := p2 k h2
    rw [getElem!_pos _ k (by omega)] at this
    rw [upTo_getElem, dealt, if_pos h2, ← this]; simp [nats]
  · intro it it' o' en h'
    unfold late.Own.dealt_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h'⟩
end Round24
end Refine.GraupelKeygen
