import Refine.Stateless.Proof.LinkGot
import Refine.Stateless.Proof.LinkSession
/-! # The decoders of facts, sessions, deliveries, requests and replies -/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (bitsAt)
open nunatak_stateless

theorem three_bits (W s : ℕ) (hs : s < 8) : W / 2 ^ s % 2 ^ 3 = (if 5 < s then
    (W % 256 / 2 ^ s ||| W / 256 % 256 * 2 ^ (8 - s) % 2 ^ 16) else W % 256 / 2 ^ s) % 2 ^ 3 := by
  split_ifs with c
  · rw [Nat.mod_eq_of_lt (a := _ * _) (by interval_cases s <;> omega), Nat.or_comm, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by interval_cases s <;> omega)]
    interval_cases s <;> omega
  · interval_cases s <;> omega
theorem rounding_from_spec (p : Slice U8) (h : p.val.length = 480) :
    link.rounding_from p ⦃ g => Below 8 g.val fun i : Fin (5 * 256) => (bitsAt 3 (bytes p.val) 0 i : ZMod 8) ⦄ := by
  have nl : params.NONCE_LEN.val = 1280 := by simp [global_simps]
  have := usize_big
  unfold link.rounding_from link.rounding_from_loop
  step with Nunatak.zeros core.clone.CloneU8 (fun _ => rfl) 0#u8 params.NONCE_LEN as ⟨z, hz⟩
  have lz : z.val.length = 1280 := by rw [hz, List.length_replicate, nl]
  clear hz
  have dig (k : ℕ) (hk : k < 480) : (p.val[k]!).val = number (bytes p.val) / 2 ^ (8 * k) % 256 := by
    rw [pow_mul, getElem!_pos p.val k (by omega)]
    exact ((Nunatak.number_digit _ k (by rw [bytes_length]; omega)).trans (by simp [bytes])).symm
  refine spec_mono (Nunatak.vec_fill _ id id (fun j v => v.val = bitsAt 3 (bytes p.val) 0 j) 0#usize _ z (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    rw [nl] at hi
    simp only [link.rounding_from_loop.body, e, bind_tc_ok, id, lift, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨bit, hbit⟩
    step as ⟨k, hk⟩
    step with Nunatak.slice_read p k (by omega) as ⟨b, hb⟩
    step as ⟨s, hs⟩
    step as ⟨c, hc⟩
    step as ⟨s', hs'⟩
    set W := number (bytes p.val) / 2 ^ (8 * k.val) with hW
    have hb' : b.val = W % 256 := by rw [hb, dig _ (by omega)]
    have mid : (if s' > 5#usize then (do
        let i6 ← bit / 8#usize
        let i7 ← i6 + 1#usize
        let i8 ← p.index_usize i7
        let i10 ← bit % 8#usize
        let i11 ← 8#usize - i10
        let i12 ← UScalar.cast .U16 i8 <<< i11
        ok (UScalar.cast .U16 c ||| i12)) else ok (UScalar.cast .U16 c) : Result U16) ⦃ v => v.val = if 5 < s.val then
          (W % 256 / 2 ^ s.val ||| W / 256 % 256 * 2 ^ (8 - s.val) % 2 ^ 16) else W % 256 / 2 ^ s.val ⦄ := by
      have hc' : (UScalar.cast .U16 c).val = W % 256 / 2 ^ s.val := by
        rw [← hb', ← Nat.shiftRight_eq_div_pow, ← hc]; simp
      split
      · have h5 : 5 < 3 * i.val % 8 := by scalar_tac
        have hk' : 3 * i.val / 8 + 1 < 480 := by omega
        step as ⟨k1, h1⟩
        step as ⟨k2, h2⟩
        have e2 : k2.val = k.val + 1 := by omega
        step with Nunatak.slice_read p k2 (by omega) as ⟨d, hd⟩
        step as ⟨t, ht⟩
        step as ⟨u, hu⟩
        step as ⟨w, hw⟩
        have hd' : (UScalar.cast .U16 d).val = W / 256 % 256 := by
          rw [hW, Nat.div_div_eq_div_mul, show 2 ^ (8 * k.val) * 256 = 2 ^ (8 * k2.val) by rw [e2]; ring, ← dig _ (by omega), ← hd]
          simp
        rw [if_pos (by rw [hs, hbit]; exact h5), UScalar.val_or, hc', hw, hd', Nat.shiftLeft_eq, show u.val = 8 - s.val by omega]
        simp only [U16.size, U16.numBits, UScalarTy.numBits]
      · rw [spec_ok, if_neg (by scalar_tac), hc']
    step with mid as ⟨v, hv⟩
    step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, hback⟩
    refine ⟨_, _, ?_, hback _, rfl⟩
    rw [UScalar.cast_val_eq, Scalar.and_low (k := 3) (by simp), hv, ← three_bits W s.val (by omega), hW, Nat.div_div_eq_div_mul,
      ← pow_add, show 8 * k.val + s.val = 3 * i.val by omega]
    exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by decide))
  · intro it it' y e
    simp [link.rounding_from_loop.body, e]
  · rintro r ⟨y, er, ly, hy, -⟩
    obtain rfl : y = r := er.symm
    refine Nunatak.below_iff.2 ⟨ly.trans lz, fun i => ?_⟩
    rw [hy i (by simp) (by rw [nl]; exact i.isLt), ZMod.val_natCast]
    exact (Nat.mod_eq_of_lt (Nunatak.bitsAt_lt 3 ..)).symm

variable (x : Slice U8) (a : Usize) (ha : a.val ≤ x.val.length)
include ha
theorem got_fact : link.Fact.decode x a ⦃ r a' => Got x a readTold IsTold r a' ⦄ := by
  unfold link.Fact.decode readTold
  refine got_try (got_byte x a ha) fun k _ a₁ e h₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine got_try (got_word x a₁ h₁) fun ν _ a₂ e h₂ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · step with rounding_bytes as ⟨n, hn⟩
    show _ ⦃ r a' => Got x a₂ (_ <$> take 480) _ r a' ⦄
    rw [map_eq_pure_bind, ← hn]
    refine got_try (got_take x a₂ n h₂) fun s _ a₃ ⟨e, l⟩ h₃ => ?_
    subst e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step with rounding_from_spec s (l.trans hn) as ⟨g, hg⟩
    exact Got.done ⟨rfl, hg⟩ h₃
  · show _ ⦃ r a' => Got x a₂ (_ <$> word) _ r a' ⦄
    rw [map_eq_pure_bind]
    refine got_try (got_word x a₂ h₂) fun b _ a₃ e h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (Got.done ⟨rfl, e⟩ h₃)
  · exact (spec_ok _).2 (Got.done rfl h₂)
  · rename_i h0 h1 h2
    have e0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    have e2 : k.val ≠ 2 := fun e => h2 (UScalar.eq_equiv _ _ |>.2 e)
    split <;> first | contradiction | exact (spec_ok _).2 Got.fail
theorem got_given : link.Given.decode x a ⦃ r a' => Got x a readOffered IsOffered r a' ⦄ := by
  unfold link.Given.decode readOffered
  refine got_try (got_fact x a ha) fun f y a₁ hf h₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine got_try (got_byte x a₁ h₁) fun k _ a₂ e h₂ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · show _ ⦃ r a' => Got x a₂ (_ <$> take 32) _ r a' ⦄
    rw [map_eq_pure_bind]
    refine got_try (got_key x a₂ h₂) fun b _ a₃ e h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (Got.done ⟨hf, e ▸ rfl⟩ h₃)
  · refine got_try (got_key x a₂ h₂) fun b _ a₃ e h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine got_try (got_key x a₃ h₃) fun c _ a₄ e' h₄ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (Got.done ⟨hf, e ▸ e' ▸ rfl⟩ h₄)
  · rename_i h0 h1
    have e0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    split <;> first | contradiction | exact (spec_ok _).2 Got.fail
theorem got_optional (cap : Usize) : link.read_optional x a cap ⦃ r a' => Got x a (option (string cap.val))
    (fun o y => o.map (bytes ·.val) = y ∧ ∀ m ∈ o, m.val.length ≤ cap.val) r a' ⦄ := by
  unfold link.read_optional option
  refine got_try (got_byte x a ha) fun k _ a₁ e h₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · exact (spec_ok _).2 (Got.done ⟨rfl, nofun⟩ h₁)
  · show _ ⦃ r a' => Got x a₁ (_ <$> string _) _ r a' ⦄
    rw [map_eq_pure_bind]
    refine got_try (got_string x a₁ cap h₁) fun s _ a₂ ⟨e, l⟩ h₂ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨v, hv⟩
    exact Got.done ⟨by rw [← e, ← hv]; rfl, fun m hm => by cases hm; rwa [hv]⟩ h₂
  · rename_i h0 h1
    have e0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    split <;> first | contradiction | exact (spec_ok _).2 Got.fail
omit ha in
theorem shifted (k : I32) (n : ℕ) (h : k.val = n) (hn : n < 32) : ∃ c, 1#usize <<< k = ok c ∧ c.val = 2 ^ n := by
  have := System.Platform.numBits_eq
  refine spec_imp_exists (?_ : (1#usize <<< k) ⦃ c => c.val = 2 ^ n ⦄)
  have : k.val < System.Platform.numBits := by omega
  step as ⟨c, hc⟩
  rw [hc, h, Int.toNat_natCast, Nat.shiftLeft_eq, Nat.one_mul]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hn) ?_)
  have := usize_big
  have := Usize.max_def; have := Usize.size_def; scalar_tac
omit ha in
theorem encrypted_cap : ∃ c, link.ENCRYPTED_CAP = ok c ∧ c.val = 2 ^ 19 := by
  unfold link.ENCRYPTED_CAP; exact shifted _ 19 rfl (by norm_num)
omit ha in
theorem session_cap : ∃ c, link.SESSION_CAP = ok c ∧ c.val = 2 ^ 17 := by
  unfold link.SESSION_CAP; exact shifted _ 17 rfl (by norm_num)
theorem got_messages : link.read_messages x a ⦃ r a' => Got x a ((List.range 3).mapM fun _ => option (string (2 ^ 19)))
    (fun o y => o.val.map (·.map (bytes ·.val)) = y ∧ ∀ z ∈ o.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19) r a' ⦄ := by
  obtain ⟨c, ec, hc⟩ := encrypted_cap
  have unf (rd : Reader (Option Bytes)) : ((List.range 3).mapM fun _ => rd) =
      rd >>= fun u => rd >>= fun v => rd >>= fun w => pure [u, v, w] := by simp [List.range_succ, List.mapM_append]
  unfold link.read_messages
  simp only [ec, bind_tc_ok]
  rw [unf, ← hc]
  refine got_try (got_optional x a ha c) fun u _ a₁ ⟨e₁, l₁⟩ h₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine got_try (got_optional x a₁ h₁ c) fun v _ a₂ ⟨e₂, l₂⟩ h₂ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine got_try (got_optional x a₂ h₂ c) fun w _ a₃ ⟨e₃, l₃⟩ h₃ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (spec_ok _).2 (Got.done ⟨by rw [← e₁, ← e₂, ← e₃]; rfl, fun z hz => ?_⟩ h₃)
  have : z = u ∨ z = v ∨ z = w := by simpa [Std.Array.make] using hz
  rcases this with rfl | rfl | rfl <;> assumption
theorem got_slot (slots : Std.Array (Option (Std.Array U8 64#usize)) 6#usize) (i : Usize) (hi : i.val < 6) :
    link.read_slot x a slots i ⦃ r a' s => Got x a (option (take 64))
      (fun _ w => ∃ o, s.val = slots.val.set i.val o ∧ o.map (bytes ·.val) = w) r a' ⦄ := by
  unfold link.read_slot option
  refine spec_bind (got_byte x a ha) ?_
  rintro ⟨r, a₁⟩ (⟨k, _, rfl, e, rfl, h0, h₁⟩ | ⟨rfl, e⟩)
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
    exact (spec_ok _).2 (Got.stop e)
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · step as ⟨s, hs⟩
    exact Got.next e h0 (Got.done ⟨none, by simp [hs], rfl⟩ h₁)
  · refine spec_bind (got_view x a₁ h₁) ?_
    rintro ⟨r, a₂⟩ (⟨v, _, rfl, e', rfl, h2, h₂⟩ | ⟨rfl, e'⟩)
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨s, hs⟩
      refine Got.next e h0 ?_
      show Got x a₁ (_ <$> take 64) _ _ _
      rw [map_eq_pure_bind]
      exact Got.next e' h2 (Got.done ⟨some v, by simp [hs], rfl⟩ h₂)
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
      refine (spec_ok _).2 (Got.next e h0 ?_)
      show Got x a₁ (_ <$> take 64) _ _ _
      rw [map_eq_pure_bind]
      exact Got.stop e'
  · rename_i h0' h1
    have e0 : k.val ≠ 0 := fun e => h0' (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    refine (spec_ok _).2 (Got.next e h0 ?_)
    split <;> first | contradiction | exact Got.fail
/-- A delivery as the decoder gives it: each message has at most 2^19 bytes. -/
theorem got_delivery : link.Delivery.decode x a ⦃ r a' => Got x a readCarried
    (fun d y => IsCarried d y ∧ ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19) r a' ⦄ := by
  unfold link.Delivery.decode readCarried
  refine got_try (got_messages x a ha) fun m _ a₁ ⟨e, l⟩ h₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  unfold link.Delivery.decode_loop
  refine spec_bind (many_loop (x := x) _ (fun i a s => link.read_slot x a s i) (option (take 64))
    (fun s l => (s.val.take l.length).map (·.map (bytes ·.val)) = l) 6#usize _ h₁ rfl ?_ ?_ ?_) ?_
  · intro it it' i a s b e en
    simp only [link.Delivery.decode_loop.body, en, bind_tc_ok]; rfl
  · rintro it it' ⟨a, s, b, e⟩ en
    simp only [link.Delivery.decode_loop.body, en, bind_tc_ok]; rfl
  · intro i a s l hi hl h hJ
    refine spec_mono (got_slot x a h s i hi) fun ⟨_, _, s'⟩ g => Got.imp g ?_
    rintro _ _ ⟨o, e, rfl⟩
    have ls : i.val < s.val.length := by simpa using hi
    rw [e, List.length_append, List.length_singleton, hl, List.take_add_one, List.getElem?_set_self ls, List.take_set_of_le le_rfl,
      List.map_append, ← hl, hJ]
    rfl
  · rintro ⟨a₂, s, b, e'⟩ g
    cases b
    · rcases g with ⟨_, _, h, _⟩ | ⟨h, g⟩ <;> cases h
      exact (spec_ok _).2 (Got.stop g)
    · rcases g with ⟨_, y, h, g, ⟨hJ, hl⟩, h2, h₂⟩ | ⟨h, _⟩ <;> cases h
      rw [hl, List.take_of_length_le (by simp)] at hJ
      exact (spec_ok _).2 (Got.next g h2 (Got.done ⟨⟨e, hJ⟩, l⟩ h₂))

omit ha in
theorem three_bytes {δ : Type} (k : ℕ → ℕ → ℕ → Reader δ) : (byte >>= fun u => byte >>= fun v => byte >>= fun w => k u v w) =
    take 3 >>= fun y => k (y[0]!).val (y[1]!).val (y[2]!).val := by
  funext y
  match y with
  | [] | [_] | [_, _] => rfl
  | u :: v :: w :: y =>
    show (k (number [u]) (number [v]) (number [w])).run y = (k u.val v.val w.val).run y
    simp [number]
omit ha in
theorem pairs (n : ℕ) : ((List.range n).mapM fun _ => (do pure (← word, ← word) : Reader (ℕ × ℕ))) = take (8 * n) >>= fun y =>
    pure ((List.range n).map fun i => (number ((y.drop (8 * i)).take 4), number ((y.drop (8 * i + 4)).take 4))) := by
  induction n with
  | zero => funext y; rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, ih]
    funext y
    have w (z : Bytes) : word.run z = if 4 ≤ z.length then some (number (z.take 4), z.drop 4) else none := by
      rw [word, map_run]; show (cut 4 z).map _ = _; unfold cut; split <;> rfl
    have t (m : ℕ) (z : Bytes) : (take m).run z = if m ≤ z.length then some (z.take m, z.drop m) else none := rfl
    show StateT.run _ y = StateT.run _ y
    simp only [StateT.run_bind, List.mapM_cons, List.mapM_nil, StateT.run_pure, t, bind_assoc, pure_bind]
    by_cases h1 : 8 * n ≤ y.length
    swap
    · rw [if_neg h1, if_neg (by omega)]; rfl
    rw [if_pos h1]
    simp only [Option.bind_eq_bind, Option.bind_some, w, List.length_drop]
    by_cases h2 : 8 * (n + 1) ≤ y.length
    · rw [if_pos (by omega), if_pos h2]
      simp only [Option.bind_some, List.length_drop]
      rw [if_pos (by omega)]
      simp only [Option.bind_some, Option.pure_def, List.drop_drop, List.map_append, List.map_singleton, Option.some.injEq,
        Prod.mk.injEq, List.drop_take, List.take_take]
      refine ⟨congrArg₂ _ (List.map_congr_left fun i hi => ?_) ?_, by congr 1⟩
      · have := List.mem_range.1 hi
        congr 3 <;> omega
      · congr 4 <;> omega
    · rw [if_neg h2]
      split
      · simp only [Option.bind_some, List.length_drop]; rw [if_neg (by omega)]; rfl
      · rfl
omit ha in
theorem number_at_spec (p : Slice U8) (i : Usize) (h : i.val + 4 ≤ p.val.length) :
    link.number_at p i ⦃ v => v.val = number (((bytes p.val).drop i.val).take 4) ⦄ := by
  have := p.property
  unfold link.number_at
  step*
  rw [u32_from_le, ← bytes_drop, ← bytes_take, four_list (List.take 4 _) (by simp; omega)]
  simp_all [Std.Array.make]
omit ha in
theorem items_from_spec (p : Slice U8) (n : Usize) (h : p.val.length = 8 * n.val) : link.items_from p n ⦃ v =>
    v.val.map (fun x => (x.1.val, x.2.val)) = (List.range n.val).map fun i =>
      (number (((bytes p.val).drop (8 * i)).take 4), number (((bytes p.val).drop (8 * i + 4)).take 4)) ⦄ := by
  have := p.property
  unfold link.items_from link.items_from_loop
  refine index_loop _ (fun k v => v.val.map (fun x => (x.1.val, x.2.val)) = (List.range k).map fun i =>
    (number (((bytes p.val).drop (8 * i)).take 4), number (((bytes p.val).drop (8 * i + 4)).take 4))) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have lv : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [link.items_from_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step with number_at_spec p j (by omega) as ⟨u, hu⟩
    step as ⟨j', hj'⟩
    step as ⟨k, hk⟩
    step with number_at_spec p k (by omega) as ⟨w, hw⟩
    step as ⟨r, hr⟩
    exact ⟨_, rfl, by rw [hr, List.map_append, hv, List.range_succ, List.map_append, List.map_singleton, List.map_singleton,
      hu, hw, hj, hk, hj']⟩
  · intro it it' v e hv
    simp only [link.items_from_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hv⟩
theorem got_listing : link.Session.decode x a ⦃ r a' => Got x a readListing
    (fun s z => listing s = z ∧ s.message.val.length ≤ 2 ^ 16 ∧ s.items.val.length ≤ 64) r a' ⦄ := by
  obtain ⟨c, ec, hc⟩ : ∃ c, link.MESSAGE_CAP = ok c ∧ c.val = 2 ^ 16 := by
    unfold link.MESSAGE_CAP; exact shifted _ 16 rfl (by norm_num)
  have span : params.NONCE_SPAN.val = 4 := by simp [global_simps]
  have most : params.MOST_ATTEMPTS.val = 16 := by simp [global_simps]
  have := usize_big
  unfold link.Session.decode readListing
  refine got_try (got_byte x a ha) fun k _ a₁ e h₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, ec, lift]
  split
  rotate_left 2
  · rename_i h0 h1
    have e0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    rw [if_pos (by omega)]; exact (spec_ok _).2 Got.fail
  all_goals
    rw [if_neg (by decide)]
    refine got_try (got_byte x a₁ h₁) fun pl _ a₂ e h₂ => ?_
    subst e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [three_bytes]
    refine got_try (got_take x a₂ 3#usize h₂) fun ro _ a₃ ⟨e, l⟩ h₃ => ?_
    subst e
    have l : ro.val.length = 3 := l
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨r0, e0⟩
    step as ⟨r1, e1⟩
    step as ⟨r2, e2⟩
    rw [← hc]
    refine got_try (got_string x a₃ c h₃) fun m _ a₄ ⟨e, lm⟩ h₄ => ?_
    subst e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨msg, hm⟩
    rw [times, bind_assoc]
    refine got_try (got_word x a₄ h₄) fun n _ a₅ e h₅ => ?_
    subst e
    have cs := cast_size n
    have cs' := cast_size params.NONCE_SPAN
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    step as ⟨cap, hcap⟩
    split
    · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Got.fail
    have hn : n.val ≤ 64 := by scalar_tac
    rw [if_neg (by omega)]
    erw [pairs, bind_assoc]
    step as ⟨w, hw⟩
    rw [show 8 * n.val = w.val by omega]
    refine got_try (got_take x a₅ w h₅) fun p _ a₆ ⟨e, lp⟩ h₆ => ?_
    subst e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, pure_bind]
    step with items_from_spec p (UScalar.cast .Usize n) (by omega) as ⟨v, hv⟩
    have lv := congrArg List.length hv
    simp only [List.length_map, List.length_range] at lv
    refine Got.done ⟨?_, by rw [hm]; omega, by dsimp only; omega⟩ h₆
    simp only [listing, hv, cs, hm, Listing.mk.injEq, and_true, true_and]
    simp [Std.Array.make, e0, e1, e2, bytes, l]
    decide
theorem got_session : link.read_session x a ⦃ r a' => Got x a readSession
    (fun s z => listing s = z ∧ s.message.val.length ≤ 2 ^ 16 ∧ s.items.val.length ≤ 64) r a' ⦄ := by
  obtain ⟨c, ec, hc⟩ := session_cap
  unfold link.read_session readSession
  simp only [ec, bind_tc_ok]
  rw [← hc]
  refine got_try (got_string x a c ha) fun s _ a₁ ⟨e, _⟩ h₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have none' (h : whole readListing (bytes s.val) = none) {rel : link.Session → Listing → Prop} :
      Got x a₁ (monadLift (whole readListing (bytes s.val))) rel (.Err .Malformed) a₁ := .inr ⟨rfl, by rw [h]; rfl⟩
  refine spec_bind (got_listing s 0#usize (by simp)) ?_
  rintro ⟨r, p⟩ (⟨v, w, rfl, e, h, -, h2⟩ | ⟨rfl, e⟩)
  · have e : readListing.run (bytes s.val) = some (w, rest s p) := e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    split
    · refine (spec_ok _).2 (none' ?_)
      rw [whole, e, Option.bind_some, if_neg]
      rw [List.drop_eq_nil_iff, bytes_length]; scalar_tac
    · refine (spec_ok _).2 (.inl ⟨v, w, rfl, ?_, h, le_rfl, h₁⟩)
      rw [whole, e, Option.bind_some, if_pos (by rw [List.drop_eq_nil_iff, bytes_length]; scalar_tac)]; rfl
  · have e : readListing.run (bytes s.val) = none := e
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
    exact (spec_ok _).2 (none' (by rw [whole, e]; rfl))
omit ha in
theorem facts_cap : ∃ c, link.FACTS_CAP = ok c ∧ c.val = 5120 := by
  have lim : params.LIMIT.val = 1024 := by simp [global_simps]
  have := usize_big
  have := cast_size params.LIMIT
  refine spec_imp_exists (?_ : link.FACTS_CAP ⦃ c => c.val = 5120 ⦄)
  unfold link.FACTS_CAP
  simp only [lift, bind_tc_ok]
  step as ⟨c, hc⟩
  omega
omit ha in
/-- One value, pushed. -/
theorem got_push {α β : Type} {f : Result (core.result.Result α Abort × Usize)} {rd : Reader β} {rel : α → β → Prop}
    (hf : f ⦃ r a₁ => Got x a rd rel r a₁ ⦄) (o : alloc.vec.Vec α) (l : List β) (h : List.Forall₂ rel o.val l)
    (hl : l.length < Usize.max)
    {K : core.result.Result α Abort × Usize → Result (core.result.Result Unit Abort × Usize × alloc.vec.Vec α)}
    (hk : ∀ v a₁, K (.Ok v, a₁) = do let o' ← o.push v; ok (.Ok (), a₁, o'))
    (he : ∀ a₁, K (.Err .Malformed, a₁) = ok (.Err .Malformed, a₁, o)) :
    (f >>= K) ⦃ y a₁ o' => Got x a rd (fun _ w => List.Forall₂ rel o'.val (l ++ [w])) y a₁ ⦄ := by
  have := h.length_eq
  refine spec_bind hf ?_
  rintro ⟨r, a₁⟩ (⟨v, w, rfl, e, hv, h1, h2⟩ | ⟨rfl, e⟩)
  · rw [hk]
    step as ⟨o', ho⟩
    exact .inl ⟨_, w, rfl, e, ho ▸ List.rel_append h (.cons hv .nil), h1, h2⟩
  · rw [he]; exact (spec_ok _).2 (.inr ⟨rfl, e⟩)
omit ha in
/-- The end of a loop of readings. -/
theorem got_close {α β : Type} {rd : Reader β} {rel rel' : α → β → Prop}
    {f : Result (Usize × α × Bool × Abort)} (hf : f ⦃ a' s b e => Got x a rd rel (if b then .Ok s else .Err e) a' ⦄)
    (h : ∀ v w, rel v w → rel' v w) {K : Usize × α × Bool × Abort → Result (core.result.Result α Abort × Usize)}
    (hk : ∀ a' s b e, K (a', s, b, e) = if b = true then ok (.Ok s, a') else ok (.Err e, a')) :
    (f >>= K) ⦃ r a' => Got x a rd rel' r a' ⦄ := by
  refine spec_bind hf ?_
  rintro ⟨a', s, b, e⟩ g
  rw [hk]
  cases b <;> exact (spec_ok _).2 (Got.imp g h)
theorem got_givens : link.read_givens x a ⦃ r a' => Got x a (times 5120 readOffered)
    (fun o l => List.Forall₂ IsOffered o.val l ∧ l.length ≤ 5120) r a' ⦄ := by
  obtain ⟨c, ec, hc⟩ := facts_cap
  have := usize_big
  unfold link.read_givens times
  refine got_try (got_word x a ha) fun n _ a₁ e h₁ => ?_
  subst e
  have cs := cast_size n
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, ec]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Got.fail
  have hn : n.val ≤ 5120 := by scalar_tac
  rw [if_neg (by omega), ← cs]
  unfold link.read_givens_loop
  refine got_close x a₁ (many_loop _ (fun _ a s => link.read_given x a s) readOffered
    (fun s l => List.Forall₂ IsOffered s.val l) _ _ h₁ .nil ?_ ?_ ?_) (fun _ _ h => ⟨h.1, by omega⟩) fun _ _ _ _ => rfl
  · intro it it' i a s b e en
    simp only [link.read_givens_loop.body, en, bind_tc_ok]; rfl
  · rintro it it' ⟨a, s, b, e⟩ en
    simp only [link.read_givens_loop.body, en, bind_tc_ok]; rfl
  · intro i a s l hi hl h hJ
    exact got_push x a (got_given x a h) s l hJ (by omega)
      (fun _ _ => by simp only [uncurry_apply_pair, branch_ok, bind_tc_ok])
      fun _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
theorem got_deliveries : link.read_deliveries x a ⦃ r a' => Got x a (times 12 readCarried)
    (fun o l => List.Forall₂ (fun d y => IsCarried d y ∧ ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19) o.val l ∧
      l.length ≤ 12) r a' ⦄ := by
  have hc : link.ROUNDS_CAP.val = 12 := by simp [global_simps]
  have := usize_big
  unfold link.read_deliveries times
  refine got_try (got_word x a ha) fun n _ a₁ e h₁ => ?_
  subst e
  have cs := cast_size n
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 Got.fail
  have hn : n.val ≤ 12 := by scalar_tac
  rw [if_neg (by omega), ← cs]
  unfold link.read_deliveries_loop
  refine got_close x a₁ (many_loop _ (fun _ a s => link.read_delivery x a s) readCarried
    (fun s l => List.Forall₂ _ s.val l) _ _ h₁ .nil ?_ ?_ ?_) (fun _ _ h => ⟨h.1, by omega⟩) fun _ _ _ _ => rfl
  · intro it it' i a s b e en
    simp only [link.read_deliveries_loop.body, en, bind_tc_ok]; rfl
  · rintro it it' ⟨a, s, b, e⟩ en
    simp only [link.read_deliveries_loop.body, en, bind_tc_ok]; rfl
  · intro i a s l hi hl h hJ
    exact got_push x a (got_delivery x a h) s l hJ (by omega)
      (fun _ _ => by simp only [uncurry_apply_pair, branch_ok, bind_tc_ok])
      fun _ => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]

omit ha in
/-- The caps that a decoded request meets. -/
def Capped : link.Request → Prop
  | .Start s g => s.message.val.length ≤ 2 ^ 16 ∧ s.items.val.length ≤ 64 ∧ g.val.length ≤ 5120
  | .Next _ d => ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19
  | .Replay s g ds => s.message.val.length ≤ 2 ^ 16 ∧ s.items.val.length ≤ 64 ∧ g.val.length ≤ 5120 ∧ ds.val.length ≤ 12 ∧
      ∀ d ∈ ds.val, ∀ z ∈ d.inbox.val, ∀ m ∈ z, m.val.length ≤ 2 ^ 19
theorem got_request : link.read_request x a ⦃ r a' => Got x a (do
    match ← byte with
    | 0 => pure (.start (← readSession) (← times 5120 readOffered))
    | 1 => pure (.next (← take 64) (← readCarried))
    | 2 => pure (.replay (← readSession) (← times 5120 readOffered) (← times 12 readCarried))
    | _ => failure) (fun q y => IsAsked q y ∧ Capped q) r a' ⦄ := by
  unfold link.read_request
  refine got_try (got_byte x a ha) fun k _ a₁ e h₁ => ?_
  subst e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  split
  · refine got_try (got_session x a₁ h₁) fun s _ a₂ e h₂ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine got_try (got_givens x a₂ h₂) fun g _ a₃ e' h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (Got.done ⟨⟨e.1, e'.1⟩, e.2.1, e.2.2, e'.1.length_eq ▸ e'.2⟩ h₃)
  · refine got_try (got_view x a₁ h₁) fun s _ a₂ e h₂ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine got_try (got_delivery x a₂ h₂) fun g _ a₃ e' h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact (spec_ok _).2 (Got.done ⟨⟨e, e'.1⟩, e'.2⟩ h₃)
  · refine got_try (got_session x a₁ h₁) fun s _ a₂ e h₂ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine got_try (got_givens x a₂ h₂) fun g _ a₃ e' h₃ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine got_try (got_deliveries x a₃ h₃) fun d l a₄ e'' h₄ => ?_
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine (spec_ok _).2 (Got.done ⟨⟨e.1, e'.1, e''.1.imp fun _ _ h => h.1⟩, e.2.1, e.2.2, e'.1.length_eq ▸ e'.2,
      e''.1.length_eq ▸ e''.2, fun y hy => ?_⟩ h₄)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    exact (List.forall₂_iff_get.1 e''.1).2 j hj (e''.1.length_eq ▸ hj) |>.2
  · rename_i h0 h1 h2
    have e0 : k.val ≠ 0 := fun e => h0 (UScalar.eq_equiv _ _ |>.2 e)
    have e1 : k.val ≠ 1 := fun e => h1 (UScalar.eq_equiv _ _ |>.2 e)
    have e2 : k.val ≠ 2 := fun e => h2 (UScalar.eq_equiv _ _ |>.2 e)
    split <;> first | contradiction | exact (spec_ok _).2 Got.fail
omit ha
theorem request_decode_spec : link.Request.decode x ⦃ r =>
    Gives r ((readAsked (bytes x.val)).elim (.error .Malformed) .ok) fun q y => IsAsked q y ∧ Capped q ⦄ := by
  unfold link.Request.decode
  refine spec_bind (got_key x 0#usize (by simp)) ?_
  rintro ⟨r, a⟩ (⟨_, s, rfl, e₀, -, h₀, h₁⟩ | ⟨rfl, e⟩)
  swap
  · have e' : readAsked (bytes x.val) = none := by
      rw [readAsked, whole, StateT.run_bind, show (take 32).run (bytes x.val) = none from e]; rfl
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
    rw [e']; exact (spec_ok _).2 rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (got_request x a h₁) ?_
  rintro ⟨r, p⟩ g
  rcases Got.next e₀ h₀ (k := fun _ => _) g with ⟨v, w, rfl, e, h, -, h2⟩ | ⟨rfl, e⟩
  · have e' : readAsked (bytes x.val) = if rest x p = [] then some w else none := congrArg (Option.bind · _) e
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    rw [e']
    split
    · rw [if_neg (by rw [List.drop_eq_nil_iff, bytes_length]; scalar_tac)]; exact (spec_ok _).2 rfl
    · rw [if_pos (by rw [List.drop_eq_nil_iff, bytes_length]; scalar_tac)]; exact (spec_ok _).2 h
  · have e' : readAsked (bytes x.val) = none := congrArg (Option.bind · _) e
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
    rw [e']; exact (spec_ok _).2 rfl
theorem formatted_spec (ctx m : Slice U8) :
    link.formatted ctx m ⦃ r => r.map (bytes ·.val) = formed (bytes ctx.val) (bytes m.val) ⦄ := by
  have := usize_big
  obtain ⟨cap, ec, hc⟩ := shifted 16#i32 16 rfl (by norm_num)
  unfold link.formatted formed
  simp only [bytes_length, link.MESSAGE_CAP, ec, bind_tc_ok, lift]
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  split
  · rw [if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_pos (by scalar_tac)]
  have l : ctx.val.length < 256 := by scalar_tac
  generalize ev : alloc.slice.Slice.into_vec _ = v
  have hv : v.val = [0#u8, UScalar.cast .U8 ctx.len] := ev ▸ rfl
  refine spec_bind (Rust.extend_spec v ctx (by simp [hv]; omega)) fun a ea => ?_
  refine spec_bind (Rust.extend_spec a m (by simp [ea, hv]; scalar_tac)) fun b eb => (spec_ok _).2 ?_
  simp [eb, ea, hv, Rust.byte, Fin.ext_iff, Nat.mod_eq_of_lt l]
theorem formed_length {ctx m ap : Bytes} (h : formed ctx m = some ap) : ap.length ≤ 2 ^ 16 := by
  unfold formed at h
  split at h <;> cases h
  simp only [List.length_cons, List.length_append]; omega
theorem reads : Words64 → Reads := fun _ =>
  ⟨fun x => spec_mono (request_decode_spec x) fun r h => by
    revert h; cases r <;> cases readAsked (bytes x.val) <;> simp only [Gives, Option.elim] <;> tauto,
    valid_spec, fact_encode_spec⟩

end Refine.Stateless
