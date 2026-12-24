import Refine.GraupelKeygen.Proof.LateBase
import Refine.GraupelReshare.Proof.Store
import Refine.GraupelReshare.Proof.Values
import Refine.Graupel.Proof.Keys
/-! # src/late.rs: what a party stores -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}

variable {s : late.Late} {st : Late} {ch : Chan} {L : moulin_mpc.channel.Landed} {l : Landed}
open Refine.Graupel.Residues (zz_mut zz_new zz_get)

omit X in theorem first_places (n : ℕ) : (first n).places .all = List.range n ∧ (first n).places .signers = List.range n := by
  simp [first, Parties.places]
omit X in theorem erase_flatMap (F : ℕ → Bytes) (me : ℕ) :
    ∀ n, ((List.range n).erase me).flatMap F = (List.range n).flatMap fun j => if j = me then [] else F j
  | 0 => rfl
  | n + 1 => by
    rw [erase_range_succ, List.flatMap_append, erase_flatMap F me n, List.range_succ, List.flatMap_append]
    split <;> simp [*]
omit X in theorem le_one (x : U8) : Wire.le 1 x.val = [byte x] := by
  rw [le_eq]; simp only [Rust.le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one]
  congr 1; ext; have := x.hBounds; simp [Fin.ofNat]

omit X in theorem residual_engine {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    error.Abort.Insts.CoreConvertFromAbort (.Err e) = ok (.Err (.Engine e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, error.Abort.Insts.CoreConvertFromAbort.from]

section
variable {N : ℕ} (hc : ChannelIs s.channel ch) (hp : ch.party) (hN : ch.parties = first N) (h128 : N ≤ 128)
include hc hp hN
omit X in theorem place_below : ch.place < N := by
  have := (hc.keys hp).1; rwa [hN, (first_places N).1, List.mem_range] at this
omit X hc hp in theorem other_mem {j : ℕ} (hj : j < N) (ne : j ≠ ch.place) : j ∈ ch.parties.others .all ch.place :=
  mem_others.2 ⟨ne, by rw [hN, (first_places N).1]; exact List.mem_range.2 hj⟩
theorem tag_spec' (i j : Usize) (key) (hi : i.val < N) (hj : j.val < N) (ne : i.val ≠ j.val) (me : i.val = ch.place ∨ j.val = ch.place) :
    late.Late.tag s i j key ⦃ t => bytes t.val = ch.tag calls (Wire.ascii "stored") i.val j.val (bytes key.val) ⦄ := by
  have lab : bytes moulin_mpc.labels.ECHO.val = purpose "echo" := by unfold moulin_mpc.labels.ECHO; rw [toStr_bytes _ (by decide)]; decide
  have mem {k : ℕ} (h : k < N) : k ∈ ch.parties.places .all := by rw [hN, (first_places N).1]; exact List.mem_range.2 h
  obtain ⟨k, e, hk, ek⟩ : ∃ k, late.Late.other s i j = ok k ∧ k.val ∈ ch.parties.others .all ch.place ∧
      (if i.val = ch.place then j.val else i.val) = k.val := by
    unfold late.Late.other
    by_cases c : i.val = ch.place
    · exact ⟨j, if_pos (UScalar.eq_of_val_eq (c.trans hc.place.symm)), other_mem hN hj (by omega), if_pos c⟩
    · exact ⟨i, if_neg fun e : i = s.channel.place => c (by rw [e]; exact hc.place), other_mem hN hi c, if_neg c⟩
  unfold late.Late.tag
  rw [e, bind_tc_ok]
  refine spec_bind (number_bytes_spec hc.are (mem hi)) fun a ha => ?_
  refine spec_bind (number_bytes_spec hc.are (mem hj)) fun b hb => ?_
  refine spec_bind (key_spec hc hp hk) fun z hz => ?_
  refine spec_bind (title_spec (e := .Stored) (by simp)) fun v hv => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (answers.prf _ _ _) fun r hr => ?_
  refine spec_bind (stream_bytes hr 32#usize) fun ⟨t, _⟩ ht => (spec_ok _).2 ?_
  rw [ht.1, Chan.tag, ek, hz, lab]
  simp [parts, ha, hb, hv, hc.dg, titleOf]
theorem add_tag_spec (i j : Usize) (key) (tags : alloc.vec.Vec U8) (hi : i.val < N) (hj : j.val < N)
    (me : i.val = ch.place ∨ j.val = ch.place) (room : tags.val.length ≤ 2 ^ 20) : late.Late.add_tag s i j key tags ⦃ t =>
      bytes t.val = bytes tags.val ++ if i.val = j.val then [] else ch.tag calls (Wire.ascii "stored") i.val j.val (bytes key.val) ⦄ := by
  have := usize_big
  unfold late.Late.add_tag
  split
  · have ne : i.val ≠ j.val := by scalar_tac
    refine spec_bind (tag_spec' hc hp hN i j key hi hj ne me) fun a ha => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_mono (extend_spec tags a.to_slice (by simp; omega)) fun r hr => ?_
    rw [hr, bytes_append, if_neg ne, to_slice_val, ha]
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac), List.append_nil])
include h128
theorem tags_spec (me n : Usize) (handle id) (hme : me.val = ch.place) (hn : n.val = N) (two : 2 ≤ N) :
    late.Late.tags s me n handle id ⦃ t => let tag (i j : ℕ) := ch.tag calls (Wire.ascii "stored") i j (bytes id.val)
      let others := ch.parties.others .signers ch.place
      bytes t.val.val = bytes handle.val ++ [.ofNat 256 (ch.place + 1), .ofNat 256 (N - 1)] ++ others.flatMap (tag ch.place) ++ others.flatMap (tag · ch.place) ⦄ := by
  have := usize_big
  have lt := place_below hc hp hN
  have len (F : ℕ → Bytes) (hF : ∀ j, (F j).length = 32) (k : ℕ) :
      ((List.range k).flatMap fun j => if j = ch.place then [] else F j).length ≤ 32 * k := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]; split <;> simp only [hF, List.length_nil] <;> omega
  have htag : moulin_mpc.wire.TAG.val = 32 := by unfold moulin_mpc.wire.TAG; rfl
  unfold late.Late.tags
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc'⟩
  simp only [zz_new, zz_mut, bind_tc_ok, Std.lift, Std.uncurry_apply_pair]
  refine spec_bind (extend_spec _ _ (by simp; omega)) fun v hv => ?_
  have e3 : (UScalar.cast .U8 n).val = N := by scalar_tac
  have lv : v.val.length = 64 := by rw [hv]; simp
  have e4 : (UScalar.cast .U8 me).val = ch.place := by scalar_tac
  step as ⟨p, hp'⟩
  step as ⟨u, hu⟩
  have lu : u.val.length = 65 := by rw [hu]; simp [lv]
  step as ⟨d, hd⟩
  step as ⟨v', hv'⟩
  have h0 : bytes v'.val = bytes handle.val ++ [.ofNat 256 (ch.place + 1), .ofNat 256 (N - 1)] := by
    rw [hv', hu, hv, List.append_assoc, bytes_append]
    simp only [with_capacity_val, List.nil_append, to_slice_val, List.cons_append, bytes_cons, bytes_nil]
    congr 2
    · ext; simp [Fin.ofNat]; omega
    · congr 1; ext; simp [Fin.ofNat]; omega
  have l0 : v'.val.length = 66 := by rw [← bytes_length, h0]; simp
  rw [hN, Parties.others, (first_places N).2, erase_flatMap, erase_flatMap]
  unfold late.Late.tags_loop0
  refine spec_bind (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes o.val.val = bytes v'.val ++
      (List.range k).flatMap fun j => if j = ch.place then [] else ch.tag calls (Wire.ascii "stored") ch.place j (bytes id.val))
    (fun o : zeroize.Zeroizing (alloc.vec.Vec U8) => bytes o.val.val = bytes v'.val ++
      (List.range N).flatMap fun j => if j = ch.place then [] else ch.tag calls (Wire.ascii "stored") ch.place j (bytes id.val))
    _ _ _ (by simp) (by simp) (fun k it it' o hk en ho => ?_) fun it it' o en ho => ?_) fun t1 h1 => ?_
  · simp only [late.Late.tags_loop0.body, en, bind_tc_ok, zz_mut, Std.uncurry_apply_pair]
    have := len _ (fun j => tag_length calls ch (Wire.ascii "stored") ch.place j (bytes id.val)) k.val
    refine spec_bind (add_tag_spec hc hp hN me k id o.val (by omega) (by omega) (.inl hme) (by
      rw [← bytes_length, ho, List.length_append, bytes_length]; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, ho, List.range_succ, List.flatMap_append, hme]; simp [eq_comm]
  · simp only [late.Late.tags_loop0.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ ho⟩
  have l1 : t1.val.val.length ≤ 66 + 32 * N := by
    have := len _ (fun j => tag_length calls ch (Wire.ascii "stored") ch.place j (bytes id.val)) N
    rw [← bytes_length, h1, List.length_append, bytes_length]; omega
  unfold late.Late.tags_loop1
  refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes o.val.val = bytes t1.val.val ++
      (List.range k).flatMap fun j => if j = ch.place then [] else ch.tag calls (Wire.ascii "stored") j ch.place (bytes id.val))
    _ _ _ _ (by simp) (by simp) (fun k it it' o hk en ho => ?_) fun it it' o en ho => ?_
  · simp only [late.Late.tags_loop1.body, en, bind_tc_ok, zz_mut, Std.uncurry_apply_pair]
    have := len _ (fun j => tag_length calls ch (Wire.ascii "stored") j ch.place (bytes id.val)) k.val
    refine spec_bind (add_tag_spec hc hp hN k me id o.val (by omega) (by omega) (.inr hme) (by
      rw [← bytes_length, ho, List.length_append, bytes_length]; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, ho, List.range_succ, List.flatMap_append, hme]; simp
  · simp only [late.Late.tags_loop1.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, h1, h0, hn]⟩
theorem set_pair_key_spec (h : Hashes U) (j : Usize) (keys : Slice U8) (hj : j.val < N) (hl : keys.val.length = 32 * N) :
    late.Late.set_pair_key s j keys ⦃ r => if j.val = ch.place then r = keys else ∃ a : List U8, a.length = 32 ∧
      bytes a = U.storedKey (ch.key j.val) ch.sid (min ch.place j.val + 1) (max ch.place j.val + 1) ∧
      r.val = keys.val.take (32 * j.val) ++ a ++ keys.val.drop (32 * j.val + 32) ⦄ := by
  have := usize_big
  have lt := place_below hc hp hN
  have hpl := hc.place
  have hpk : moulin_mpc.channel.PAIR_KEY.val = 32 := by unfold moulin_mpc.channel.PAIR_KEY; rfl
  unfold late.Late.set_pair_key
  split
  swap
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have ne : j.val ≠ ch.place := by scalar_tac
  have order : (if s.channel.place < j then (do let i ← s.channel.place + 1#usize; let i1 ← j + 1#usize; ok (i, i1))
      else (do let i ← j + 1#usize; let i1 ← s.channel.place + 1#usize; ok (i, i1)) : Result (Usize × Usize)) ⦃ a b =>
      a.val = min ch.place j.val + 1 ∧ b.val = max ch.place j.val + 1 ⦄ := by
    split
    · step as ⟨a, ha⟩; step as ⟨b, hb⟩; constructor <;> scalar_tac
    · step as ⟨a, ha⟩; step as ⟨b, hb⟩; constructor <;> scalar_tac
  step with order as ⟨lo, hi, e1, e2⟩
  have mo := other_mem hN hj ne
  refine spec_bind (key_spec hc hp mo) fun z hz => ?_
  have lz : z.val.length = 32 := by
    obtain ⟨-, k1, k2⟩ := hc.keys hp
    rw [hN, (first_places N).1, List.length_range] at k1
    rw [← bytes_length, hz, k2 _ mo]; simp; omega
  refine spec_bind (h.storedKey z _ lo hi lz (by omega) (by omega)) fun a ha => ?_
  simp only [zz_new, zz_get, bind_tc_ok, Refine.Graupel.full_index]
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  rw [hpk] at h7 h9
  step as ⟨s1, back, hs1, hs1', hback⟩
  have l1 : s1.length = a.to_slice.length := by rw [hs1']; simp; omega
  step as ⟨s3, hs3⟩
  rw [if_neg ne]
  refine ⟨a.val, by simp, by rw [ha, hz, hc.sid, e1, e2], ?_⟩
  rw [hback, hs3, h7]
  have : a.val.length = 32 := by simp
  rw [show (keys.setSlice! (32 * j.val) a.to_slice.val).val = keys.val.setSlice! (32 * j.val) a.val by simp, List.setSlice!, this, Nat.min_eq_left (by omega), List.take_of_length_le (l := a.val) (by omega)]
theorem pair_keys_spec (h : Hashes U) (n : Usize) (hn : n.val = N) : late.Late.pair_keys s n ⦃ v => v.val.val.length = 32 * N ∧
    bytes v.val.val = (List.range N).flatMap fun j => if j = ch.place then List.replicate 32 0 else
      U.storedKey (ch.key j) ch.sid (min ch.place j + 1) (max ch.place j + 1) ⦄ := by
  have := usize_big
  have hpk : moulin_mpc.channel.PAIR_KEY.val = 32 := by unfold moulin_mpc.channel.PAIR_KEY; rfl
  unfold late.Late.pair_keys
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  simp only [zz_new, bind_tc_ok]
  unfold late.Late.pair_keys_loop
  refine index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U8)) => ∃ a : List U8, a.length = 32 * k ∧
      o.val.val = a ++ List.replicate (32 * (N - k)) 0#u8 ∧ bytes a = (List.range k).flatMap fun j => if j = ch.place then
        List.replicate 32 0 else U.storedKey (ch.key j) ch.sid (min ch.place j + 1) (max ch.place j + 1))
    _ _ _ _ (by simp) ⟨[], by simp, by simp [hv, hi, hpk, hn], by simp⟩ (fun k it it' o hk en ⟨a, la, ea, ha⟩ => ?_)
    fun it it' o en ⟨a, la, ea, ha⟩ => ?_
  · simp only [late.Late.pair_keys_loop.body, en, bind_tc_ok, zz_mut, Std.uncurry_apply_pair, Std.lift, alloc.vec.Vec.deref_mut]
    have split : List.replicate (32 * (N - k.val)) 0#u8 = List.replicate 32 0#u8 ++ List.replicate (32 * (N - (k.val + 1))) 0#u8 := by
      rw [← List.replicate_add]; congr 1; omega
    refine spec_bind (set_pair_key_spec hc hp hN h128 h k _ (by omega) ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · show o.val.val.length = _
      simp [ea, la]; omega
    rw [List.range_succ, List.flatMap_append, ← ha]
    split at hr
    · refine ⟨a ++ List.replicate 32 0#u8, by simp [la]; omega, by simp [hr, ea, split], by simp [*]; rfl⟩
    · obtain ⟨b, lb, eb, er⟩ := hr
      refine ⟨a ++ b, by simp [la, lb]; omega, ?_, by simp [*]⟩
      show r.val = _
      rw [er]; show List.take _ o.val.val ++ b ++ List.drop _ o.val.val = _
      rw [ea, ← la, List.take_left, split, ← List.drop_drop, List.drop_left, List.drop_left' (by simp)]
  · simp only [late.Late.pair_keys_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simp [ea, la, hn], by rw [ea, hn, Nat.sub_self, ← hn, ← ha]; simp⟩
end

omit X in theorem front_spec (z o : zeroize.Zeroizing (alloc.vec.Vec U32)) (x : ℕ → ZQ) (hz : Limbs 15420 z.val.val x) (ho : o.val.val = []) :
    late.Late.store_loop ⟨0#usize, graupel_fhe.opening.LIMBS⟩ z o ⦃ y => Limbs 15360 y.val.val x ⦄ := by
  have := usize_big
  have hl : z.val.val.length = 6 * 15420 := hz.1
  have hop : draws.places.OPENING.val = 15360 := by unfold draws.places.OPENING; rfl
  rw [Refine.Graupel.Residues.limbs_val]
  unfold late.Late.store_loop
  refine spec_mono (index_loop _ (fun k (o : zeroize.Zeroizing (alloc.vec.Vec U32)) => o.val.val.length = 15360 * k ∧
      o.val.val = (List.range k).flatMap fun i => (z.val.val.drop (15420 * i + 0)).take 15360)
    (fun o : zeroize.Zeroizing (alloc.vec.Vec U32) => o.val.val.length = 15360 * 6 ∧
      o.val.val = (List.range 6).flatMap fun i => (z.val.val.drop (15420 * i + 0)).take 15360) _ _ _ (by simp)
    (by simp [ho]) (fun k it it' o hk en ho => ?_) fun it it' o en ho => ?_) fun o ho => ?_
  · have hk' : k.val < 6 := by scalar_tac
    simp only [late.Late.store_loop.body, en, bind_tc_ok, zz_mut, zz_get, Std.uncurry_apply_pair]
    step as ⟨p1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨p3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e1] at e2; rw [e3] at e4
    step as ⟨t, et, lt⟩
    have lt : t.val.length = 15360 := by rw [show t.val.length = _ from lt]; omega
    step with extend_spec' core.clone.CloneU32 (fun _ => rfl) o.val t (by omega) as ⟨o', eo⟩
    refine ⟨_, rfl, by rw [eo, List.length_append]; omega, ?_⟩
    rw [eo, et, List.range_succ, List.flatMap_append, ← ho.2]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.slice]
    rw [show i5.val - i2.val = 15360 by omega, show i2.val = 15420 * k.val + 0 by omega]
  · simp only [late.Late.store_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · refine ⟨by omega, fun i hi k hk => ?_⟩
    rw [ho.2, Refine.GraupelReshare.Values.flatMap_range_take _ _ _ _ (by omega) hl, getElem!_pos _ _ (by simp; omega), List.getElem_map,
      List.getElem_range, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    exact hz.2 i hi k (by omega)

set_option maxRecDepth 8000 in
theorem store_spec (hU : Lawful U) (h : Moved U s st ch L l) (hr : st.round = 31) :
    late.Late.store s L ⦃ r => Gives (fun x z => MoveIs x (.store z)) r (Late.store calls U { st with ch, round := 32 } l) ⦄ := by
  obtain ⟨w, hK, hH, -, -⟩ := hU
  obtain ⟨s₀, h₀, es, -, hc, ech, hl⟩ := h
  obtain ⟨c, n, rfl⟩ : ∃ c n, s = { s₀ with channel := c, round := n } := ⟨_, _, es⟩
  obtain ⟨dg, rfl⟩ : ∃ dg, ch = { st.ch with dg := dg } := ⟨_, ech⟩
  clear es ech
  have := usize_big
  obtain ⟨-, hp, hN, -⟩ := h₀.channel
  obtain ⟨-, ⟨cT, cO, cK⟩, ⟨t2, tN, h128, -, valid⟩, hhk, -⟩ := h₀.held
  obtain ⟨-, title, h31⟩ := h₀.check
  obtain ⟨some', hm⟩ := h31 hr
  obtain ⟨l₀, e₀⟩ := Option.ne_none_iff_exists'.1 some'
  obtain ⟨-, ht⟩ := h₀.table
  obtain ⟨htab, -, ht, hh⟩ := ht (by omega)
  have ho := h₀.opened
  rw [if_neg (by omega)] at ho
  obtain ⟨ho, -, hρ⟩ := ho
  have lt : st.ch.place < st.com.N := place_below (ch := { st.ch with dg := dg }) hc hp hN
  have hn : s₀.committee.keys.len.val = st.com.N := by rw [vec_len_val, Committee.N, ← cK]; simp [owned]
  rw [e₀] at hm
  rw [hr, show ofAll 31 = [echo st.check.title [.bytes 64] .signers .signers] by rw [title (by omega)]; rfl] at hl
  unfold late.Late.store Late.store
  refine spec_bind (check_settle w hc (fun _ => by show st.ch.place < st.ch.parties.signers.length; simpa [hN, first] using lt)
    (show CheckIs _ s₀.check st.check (some l₀) from hm) hl) fun ⟨r, mc⟩ hs => ?_
  simp only [e₀, due, engine, Except.mapError, ok_bind]
  dsimp only at hs ⊢
  cases e : st.check.settle calls st.ch.sid l₀ l with
  | error a =>
    rw [e] at hs
    cases r with
    | Ok _ => exact hs.elim
    | Err b =>
      obtain rfl : b = a := hs
      simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_engine]
      exact (spec_ok _).2 rfl
  | ok u =>
  rw [e] at hs
  cases r with
  | Err _ => exact hs.elim
  | Ok _ =>
  simp only [branch_ok, bind_tc_ok, late.Late.sizes, Std.lift, ok_bind, zz_get, zz_new, zz_mut, Std.uncurry_apply_pair, Refine.Graupel.full_index,
    alloc.vec.Vec.deref_mut]
  refine spec_bind Refine.GraupelFhe.Ring.new_spec fun ring hring => ?_
  refine spec_bind (public_key_spec _ _ st.pub.t (U.matrix st.pub.rho) (by simpa using ht)) fun pk hpk => ?_
  rw [hρ] at hpk
  step as ⟨r1, a1, b1⟩
  have lo : s₀.opened.val.length = 222784 := by rw [← ints_length, ho]; simp
  step as ⟨x, ex, lx⟩
  have lx : x.val.length = 15360 := by rw [show x.val.length = _ from lx]; omega
  have gx : ∀ k < 15360, x.val[k]!.val = st.pub.opened (At.ok + k) := fun k hk => by
    have := congrArg (·[122880 + k]?) ho
    simp only [ints, upTo, List.getElem?_map, List.getElem?_range (show 122880 + k < At.bits by simp only [At.bits]; omega),
      List.getElem?_eq_getElem (show 122880 + k < s₀.opened.val.length by omega), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos _ _ (by omega), ← this]; simp [ex, List.slice, a1]
  refine spec_bind (Refine.GraupelFhe.Ring.from_integers_spec' hring x (by omega) fun a ha => ?_) fun z hz => ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    rw [← getElem!_pos x.val k hk, gx k (by omega)]
    exact (opened_sizes st.pub _).1.trans (by norm_num)
  have hop : draws.places.OPENING.val = 15360 := by unfold draws.places.OPENING; rfl
  refine spec_bind (Refine.GraupelFhe.Ring.residues_spec hring _ _ _ (by omega) (by rw [deref_val]; exact hz)) fun sh hsh => ?_
  refine spec_bind (front_spec _ _ _ h₀.points rfl) fun pts hpts => ?_
  rw [hop] at hsh
  refine spec_bind (Refine.GraupelFhe.Ring.add_limbs hring _ _ 15360 _ _ hsh (by simpa using hpts)) fun sum hsum => ?_
  have hsum : Limbs 15360 sum.val fun k => (st.pub.opened (At.ok + k) : ZQ) + st.points k := ⟨hsum.1, fun i hi k hk => by
    rw [hsum.2 i hi k hk]; beta_reduce
    rw [Refine.GraupelFhe.coefficient_ofFirst _ _ hk, if_pos (by omega), gx k hk]⟩
  refine spec_bind (pair_keys_spec (s := { s₀ with channel := c, round := n, check := mc }) hc hp hN h128 hH _ hn) fun keys ⟨lk, hkeys⟩ => ?_
  dsimp only at hkeys
  have eT : (UScalar.cast .U8 (UScalar.cast .Usize s₀.committee.threshold)).val = st.com.T := by rw [← cT]; scalar_tac
  have eN : (UScalar.cast .U8 s₀.committee.keys.len).val = st.com.N := by scalar_tac
  generalize hg : (⟨c.digest, UScalar.cast .U8 (UScalar.cast .Usize s₀.committee.threshold), UScalar.cast .U8 s₀.committee.keys.len, pk,
    s₀.table_hash⟩ : graupel.key.GroupKey) = g
  have eg : Refine.Graupel.groupBytes g = dg ++ Wire.le 1 st.com.T ++ Wire.le 1 st.com.N ++
      (PK.of (st.pub.rho, U.matrix st.pub.rho) st.pub.t).encode ++ st.hash := by
    rw [← hg, ← eT, ← eN, le_one, le_one, ← hh, ← hpk, ← show bytes c.digest.val = dg from hc.dg]
    simp [Refine.Graupel.groupBytes]
  refine spec_bind (Pₘ := fun d : Array U8 64#usize => bytes d.val = U.keyId (Refine.Graupel.groupBytes g)) ?_ fun id hid => ?_
  · unfold graupel.key.GroupKey.id
    refine spec_bind (Refine.Graupel.Keys.group_encode_spec g) fun gb hgb => ?_
    refine spec_mono (hH.keyId _ (by rw [deref_val, ← bytes_length, hgb, Refine.Graupel.Keys.groupBytes_length])) fun d hd => ?_
    rw [hd, deref_val, hgb]
  rw [eg] at hid
  refine spec_bind (tags_spec (s := { s₀ with channel := c, round := n, check := mc }) hc hp hN h128 _ _ _ id hc.place hn (by omega))
    fun tags htags => ?_
  dsimp only at htags
  have small : ∀ y ∈ sum.val, y.val < 2 ^ 28 := fun y hy =>
    Refine.Graupel.Keys.range_lt (by simp [hsum.1]) (Refine.Graupel.Keys.limbs_range hsum) _ (List.mem_map_of_mem hy)
  refine spec_bind (Refine.Graupel.sharing_write_spec _ (by simp [Slice.length, hsum.1]) (by simp [Slice.length, hsum.1])
    (by simpa using small)) fun wr hwr => ?_
  rw [deref_val, show (alloc.vec.Vec.val ⟨sum⟩ : List U32) = sum.val from rfl, Refine.GraupelReshare.limbBytes_of_limbs hsum] at hwr
  refine spec_bind (hH.record _ _ (by rw [deref_val, ← bytes_length, hwr, Refine.GraupelReshare.limbBytes_length])
    (by rw [deref_val]; omega)) fun rec hrec => ?_
  refine spec_bind (hH.coinKey _ _ _ (by simp)) fun ck hck => ?_
  unfold graupel_reshare.Committee.hash
  refine spec_bind (hH.committee _ _ _ (by rw [deref_val, ← vec_len_val]; omega) fun k hk => ?_) fun com hcom => ?_
  · rw [← bytes_length]
    exact hK.sizes.1 _ (valid _ (by rw [← cK]; exact List.mem_map_of_mem (by simpa using hk)))
  have eP : (UScalar.cast .U8 c.place).val = st.ch.place := by have := hc.place; scalar_tac
  step as ⟨i4, h4⟩
  simp only [graupel.key.KeyShare.new, bind_tc_ok]
  refine spec_bind (Refine.GraupelReshare.marks.2.1 _) fun out hout => ?_
  rw [deref_val, htags, hid] at hout
  generalize hA : List.flatMap (fun j => Chan.tag calls { st.ch with dg := dg } (Wire.ascii "stored") st.ch.place j _) _ = A at hout ⊢
  generalize hB : List.flatMap (fun j => Chan.tag calls { st.ch with dg := dg } (Wire.ascii "stored") j st.ch.place _) _ = B at hout ⊢
  have others : (st.ch.parties.others .signers st.ch.place).length = st.com.N - 1 := by
    rw [hN, Parties.others, (first_places _).2, List.length_erase_of_mem (List.mem_range.2 lt), List.length_range]
  have lA : A.length = 32 * (st.com.N - 1) := by rw [← hA, flatMap_length fun _ => tag_length .., others]
  have lB : B.length = 32 * (st.com.N - 1) := by rw [← hB, flatMap_length fun _ => tag_length .., others]
  cases out with
  | Err a =>
    obtain ⟨va, -, ea⟩ := spec_imp_exists (vec_spec A (by omega))
    obtain ⟨vb, -, eb⟩ := spec_imp_exists (vec_spec B (by omega))
    have la : va.val.length = 32 * (st.com.N - 1) := by rw [← bytes_length, ea, lA]
    refine (hout.2 ⟨c.digest, unbyte (.ofNat 256 (st.ch.place + 1)), ⟨va⟩, ⟨vb⟩⟩ ⟨st.com.N - 1, by omega, by omega, la, by rw [← lB, ← eb, bytes_length]⟩ ?_).elim
    simp only [Refine.GraupelReshare.keptBytes, ea, eb, alloc.vec.Vec.length, la, Nat.mul_div_cancel_left _ (show 0 < 32 by omega),
      byte_unbyte]
  | Ok kept =>
  obtain ⟨ok', ek⟩ := hout
  obtain ⟨m, -, -, l1, l2⟩ := _root_.id ok'
  have lens := congrArg List.length ek
  simp only [Refine.GraupelReshare.keptBytes, List.length_append, bytes_length, lA, lB, List.length_cons, List.length_nil, Array.length_eq] at lens
  have l1' : kept.sent.val.val.length = 32 * m := l1
  have l2' : kept.expected.val.val.length = 32 * m := l2
  obtain ⟨ek, e3⟩ := List.append_inj' ek (by rw [bytes_length, lB]; omega)
  obtain ⟨ek, e2⟩ := List.append_inj' ek (by rw [bytes_length, lA]; omega)
  obtain ⟨e1, ep⟩ := List.append_inj' ek rfl
  have ep : kept.party = i4 := UScalar.eq_of_val_eq (by
    have := congrArg Fin.val (List.cons.inj ep).1
    simp only [byte_val, Fin.val_ofNat] at this
    omega)
  simp only [core.result.Result.ok, due_some, branch_ok, bind_tc_ok]
  refine spec_bind (low_part_spec _ st.pub.t (by simpa using ht)) fun t0 ht0 => (spec_ok _).2 ?_
  have gT : g.threshold.val = st.com.T := by rw [← hg]; exact eT
  have gN : g.parties.val = st.com.N := by rw [← hg]; exact eN
  refine ⟨htab, eg, by dsimp only; omega, hsum, hkeys, ?_, cO, ?_, by simp [Array.repeat, bytes]; rfl, rfl, ⟨e1.trans hc.dg, ep,
    hg ▸ (Array.eq_iff _ _).2 (bytes_injective e1), by dsimp only; rw [alloc.vec.Vec.length, gN, ← lB, ← e3, bytes_length]⟩, e2, e3, ht0,
    ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega, by dsimp only; omega, ⟨_, hsum⟩,
      by dsimp only; omega⟩, ok'⟩
  · dsimp only
    rw [hck, hrec, deref_val, deref_val, hwr, hkeys, to_slice_val, hhk, show bytes c.digest.val = dg from hc.dg]
  · dsimp only
    rw [hcom, deref_val, cT, cO, cK]; rfl
end Refine.GraupelKeygen
