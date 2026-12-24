import Refine.Gyre.Proof.Links
import Refine.Gyre.Proof.Decode
import Rust.Gyre.Funs.Newcomer
/-! # newcomer.rs, and the statements that online.rs signs -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre
set_option maxRecDepth 20000

theorem sig_val : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
theorem words_val : circuit.N1.val = 1280 := by unfold circuit.N1; rfl
theorem packed_1280 : Party.packedLen 1280 = 3680 := rfl
theorem bytes_of_slice {b s : Slice U8} {i j n : ℕ} (h : s.val = List.slice i j b.val) (e : j = i + n) :
    bytes s.val = Party.cut (bytes b.val) i n := by rw [h, slice_cut _ _ _ _ e]
theorem cut_cut (b : Bytes) (i n j k : ℕ) (h : j + k ≤ n) : Party.cut (Party.cut b i n) j k = Party.cut b (i + j) k := by
  simp only [Party.cut, List.drop_take, List.take_take, List.drop_drop]
  rw [min_eq_left (by omega)]
theorem unpack_cut (b : Bytes) (i n j k : ℕ) (h : j + Party.packedLen k ≤ n) (hb : i + n ≤ b.length) :
    Party.unpack (Party.cut b i n) j k = Party.unpack b (i + j) k := by
  have hl : (Party.cut b i n).length = n := by simp [Party.cut]; omega
  cases e : Party.unpack b (i + j) k with
  | none =>
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => ?_
    obtain ⟨h1, h2, -⟩ := Party.unpack_some hv
    rw [cut_cut b i n j _ h] at h2
    unfold Party.unpack at e
    rw [dif_pos ⟨by omega, v, h1, h2⟩] at e
    cases e
  | some v =>
    obtain ⟨h1, h2, -⟩ := Party.unpack_some e
    rw [← cut_cut b i n j _ h] at h2
    have c : j ≤ (Party.cut b i n).length ∧ ∃ v : List Fq, v.length = k ∧ Party.pack v = Party.cut (Party.cut b i n) j (Party.packedLen k) :=
      ⟨by omega, v, h1, h2⟩
    unfold Party.unpack
    rw [dif_pos c]
    exact congrArg some (Party.pack_injective (c.2.choose_spec.1.trans h1.symm) (c.2.choose_spec.2.trans h2.symm))
theorem take_128 (b : Bytes) : b.take 128 = Party.cut b 0 64 ++ Party.cut b 64 64 := by
  rw [Party.cut, Party.cut, List.drop_zero, ← List.take_add]
theorem entry_of_all {c : task.Committee} {i : ℕ} (h : i ∈ (committee c).all) : Entry c i := by
  simp only [Party.Committee.all, Party.upTo, List.mem_range'_1, committee, strings, List.length_map] at h
  exact ⟨h.1, by omega⟩
/-- What a valid task gives the code. -/
theorem TaskIs.keyed [Ext] {O : Party.Oracles} {x : task.Task} {m : Party.Task} (hx : TaskIs x m) (hv : m.Valid O) :
    Keyed x.committee ∧ (∀ c ∈ x.target, Keyed c) ∧ x.committee.f.val ≤ 64 := by
  have h1 : (committee x.committee).Valid O := hx.who ▸ hv.1
  refine ⟨Keyed.of_valid h1, fun c hc => Keyed.of_valid (hv.2.2.1 _ (by rw [hx.target, Option.mem_def.1 hc]; rfl)).1, ?_⟩
  have a := h1.2.1; have b := h1.2.2.1; have c := h1.2.2.2.1
  simp only [committee] at a b c
  omega

@[step] theorem online_request_spec (ctx msg : Slice U8) (h : msg.val.length + 257 ≤ Usize.max) :
    online.request ctx msg ⦃ r => r.map (bytes ·.val) =
      if ctx.val.length ≤ 255 then some (0 :: Party.byte ctx.val.length :: bytes ctx.val ++ bytes msg.val) else none ⦄ := by
  unfold online.request
  by_cases hl : ¬ ctx.val.length ≤ 255
  · rw [if_neg hl]
    dsimp only
    rw [if_pos (by scalar_tac)]
    exact (spec_ok _).2 rfl
  rw [not_not] at hl
  dsimp only
  rw [if_neg (by scalar_tac)]
  simp only [lift, bind_tc_ok, Std.Array.to_slice, alloc.slice.Slice.into_vec]
  step as ⟨r1, hr1⟩
  · simp; omega
  step as ⟨r2, hr2⟩
  · simp [hr1]; omega
  rw [if_pos hl]
  simp only [Option.map_some, hr2, hr1, Option.some.injEq]
  simp [Rust.bytes, Array.make]
  exact ⟨rfl, Fin.ext (by simp [byte, Party.byte, UScalar.cast_val_eq])⟩

variable [X : Ext] {O : Party.Oracles}

@[step] theorem give_statement_spec (hA : Answers O) (t s v : Array U8 64#usize) (d : Slice U8) (h : d.val.length + 192 ≤ Usize.max) :
    online.give_statement t s v d ⦃ r => bytes r.val = O.digest 22 (bytes t.val ++ bytes s.val ++ bytes v.val ++ bytes d.val) ⦄ := by
  unfold online.give_statement
  simp only [lift, bind_tc_ok]
  step as ⟨b0, h0⟩
  refine spec_bind (Rust.extend_spec _ _ (by simp [h0]; omega)) fun b1 h1 => ?_
  refine spec_bind (Rust.extend_spec _ _ (by simp [h1, h0]; omega)) fun b2 h2 => ?_
  refine spec_bind (Rust.extend_spec _ _ (by simp [h2, h1, h0]; omega)) fun b3 h3 => ?_
  refine spec_mono (hA.digest _ _) fun y hy => ?_
  rw [hy, show message.OF_GIVEN.val = 22 by unfold message.OF_GIVEN; rfl]
  simp [h3, h2, h1, h0, Rust.bytes]
@[step] theorem receipt_statement_spec (hA : Answers O) (n c : Array U8 64#usize) :
    newcomer.receipt_statement n c ⦃ r => bytes r.val = O.digest 25 (bytes n.val ++ bytes c.val) ⦄ := by
  unfold newcomer.receipt_statement
  simp only [lift, bind_tc_ok]
  have big := @usize_big
  step as ⟨b0, h0⟩
  refine spec_bind (Rust.extend_spec _ _ (by simp [h0]; omega)) fun b1 h1 => ?_
  refine spec_mono (hA.digest _ _) fun y hy => ?_
  rw [hy, show message.OF_RECEIPT.val = 25 by unfold message.OF_RECEIPT; rfl]
  simp [h1, h0, Rust.bytes]
@[step] theorem approval_statement_spec (hA : Answers O) (record : Array U8 64#usize) (key : finish.Key) (rho : Rho) (t : Vec 6 Fq)
    (hk : KeyIs key rho t) (req : Slice U8) (h : req.val.length + 128 ≤ Usize.max) :
    online.approval_statement record key req ⦃ r =>
      bytes r.val = O.digest 21 (bytes record.val ++ Party.keyName O rho t ++ bytes req.val) ⦄ := by
  unfold online.approval_statement
  simp only [lift, bind_tc_ok]
  step as ⟨b0, h0⟩
  refine spec_bind (key_name_spec key rho t hk hA) fun a ha => ?_
  refine spec_bind (Rust.extend_spec _ _ (by simp [h0]; omega)) fun b1 h1 => ?_
  refine spec_bind (Rust.extend_spec _ _ (by simp [h1, h0]; omega)) fun b2 h2 => ?_
  refine spec_mono (hA.digest _ _) fun y hy => ?_
  rw [hy, show message.OF_APPROVAL.val = 21 by unfold message.OF_APPROVAL; rfl, ← ha]
  simp [h2, h1, h0, Rust.bytes]
@[step] theorem is_request_spec (b : Slice U8) : online.is_request b ⦃ r => r = true ↔ Party.Member.IsRequest (bytes b.val) ⦄ := by
  unfold online.is_request Party.Member.IsRequest
  have lb : (bytes b.val).length = b.val.length := by simp [Rust.bytes]
  dsimp only
  split
  · step as ⟨i1, e1⟩
    have g0 : ((bytes b.val).getD 0 0).val = i1.val := by
      rw [e1, List.getD_eq_getElem _ _ (by rw [lb]; scalar_tac)]; simp [Rust.bytes, Rust.byte]
    split
    · rename_i hz
      step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
      have g1 : ((bytes b.val).getD 1 0).val = i5.val := by
        rw [e5, e4, List.getD_eq_getElem _ _ (by rw [lb]; scalar_tac)]; simp [Rust.bytes, Rust.byte]
      try refine (spec_ok _).2 ?_
      have : ((bytes b.val).getD 0 0) = 0 := Fin.ext (by rw [g0, hz]; rfl)
      simp only [decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, this, true_and, lb, g1]
      constructor
      · intro h; exact ⟨by scalar_tac, by scalar_tac⟩
      · intro h; scalar_tac
    · rename_i hz
      refine (spec_ok _).2 ?_
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ h _; apply hz; apply UScalar.eq_of_val_eq; rw [← g0, h]; rfl
  · refine (spec_ok _).2 ?_
    simp only [Bool.false_eq_true, false_iff, not_and, lb]
    intro h; scalar_tac
@[step] theorem approved_by_spec (hW : Words64) (hA : Answers O) (t : task.Task) (x : Party.Member) (hx : TaskIs t x.task)
    (kc : Keyed t.committee) (b : Slice U8) (hb : b.val.length < 2 ^ 60) :
    online.approved_by t b ⦃ r => r.map (·.val) = x.approvals O (bytes b.val) ⦄ := by
  classical
  unfold online.approved_by
  have big := links_max hW
  have eid := sig_val
  have e2 : (bytes b.val).length = b.val.length := by simp [Rust.bytes]
  simp only [core.option.Option.as_ref, bind_tc_ok]
  have hs := hx.sharing
  generalize t.sharing = ts at hs
  generalize hm : x.task.sharing = ms at hs
  cases hs with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    simp [Party.Member.approvals, hm]
  | @some sh s hsh =>
  simp only [Rust.branch_some, bind_tc_ok]
  refine spec_bind (committee_parties_spec _ hx.small.1) fun all hall => ?_
  refine spec_bind (parties_at_spec b 0#usize _) fun o ho => ?_
  rw [Rust.deref_val, hall, ← hx.who] at ho
  change _ = Party.parties _ 0 _ at ho
  rcases o with _ | l
  · simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    simp [Party.Member.approvals, hm, ← ho]
  simp only [Option.map_some] at ho
  have hle := parties_le ho.symm
  have e1 : (nats l.val).length = l.val.length := by simp [nats]
  have hT : x.task.who.T = t.committee.t.val := by rw [hx.who]; rfl
  simp only [Rust.branch_some, bind_tc_ok, Party.Member.approvals, hm, ← ho, Option.bind_eq_bind, Option.bind_some, e1, hT]
  step as ⟨i1, hi1⟩
  have : (alloc.vec.Vec.len l).val * i1.val ≤ 255 * 4628 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨stop, hstop⟩
  have es : stop.val = 1 + l.val.length * (1 + Party.sigBytes) := by rw [hstop, hi2, hi1, eid, vec_len_val]
  rw [← es]
  split
  · rename_i hc
    exact (spec_ok _).2 (by rw [if_neg fun c => by simp at hc; exact hc c.1]; rfl)
  rename_i hc
  have hc : l.val.length = t.committee.t.val := by simpa using hc
  split
  · rename_i hd
    exact (spec_ok _).2 (by rw [if_neg fun c => by have := c.2.1; scalar_tac]; rfl)
  rename_i hd
  have hd : stop.val < b.val.length := by scalar_tac
  step as ⟨rest0, hrest0⟩
  have er0 : bytes rest0.val = (bytes b.val).drop stop.val := by rw [hrest0]; simp [Rust.bytes]
  refine spec_bind (is_request_spec rest0) fun ir hir => ?_
  rw [er0] at hir
  split
  swap
  · rename_i hq
    exact (spec_ok _).2 (by rw [if_neg fun c => hq (hir.2 c.2.2.1)]; rfl)
  rename_i hq
  refine spec_bind (committee_name_spec _ kc hA) fun nm hnm => ?_
  step as ⟨rest, hrest⟩
  have lr : rest.val.length ≤ b.val.length := by rw [hrest]; simp
  refine spec_bind (approval_statement_spec hA nm _ _ _ hsh.1 rest (by omega)) fun what hwhat => ?_
  rw [hnm, ← hx.who, show bytes rest.val = (bytes b.val).drop stop.val by rw [hrest]; simp [Rust.bytes]] at hwhat
  step as ⟨i6, hi6⟩
  have e6 : i6.val = 1 + l.val.length := by rw [hi6]; simp
  refine spec_bind (committee_all_signed_spec _ _ _ what b i6 (fun j hj => entry_of_all ?_) (by
    rw [Rust.deref_val, e6]; unfold Party.sigBytes at es; omega) hA) fun ok hok => ?_
  · rw [← hx.who]; exact ((parties_some ho.symm).2.2 _ (List.mem_map_of_mem (by rwa [Rust.deref_val] at hj))).2
  rw [Rust.deref_val, approval_bytes, hwhat, e6] at hok
  have hiff : ok = true ↔ x.task.who.allSigned O (nats l.val) "gyre/approval"
      (O.digest 21 (x.task.who.name O ++ Party.keyName O s.rho s.t ++ (bytes b.val).drop stop.val)) (bytes b.val) (1 + l.val.length) := by
    rw [hok, Party.Committee.allSigned, e1, hx.who]; rfl
  split
  · rename_i h1
    exact (spec_ok _).2 (by rw [if_pos ⟨hc, by omega, hir.1 hq, hiff.1 h1⟩]; rfl)
  · rename_i h1
    exact (spec_ok _).2 (by rw [if_neg fun c => h1 (hiff.2 c.2.2.2)]; rfl)

@[step] theorem newcomer_parcel_len_spec (hA : Answers O) : newcomer.parcel_len ⦃ n => n.val = 5248 ⦄ := by
  unfold newcomer.parcel_len
  have := Rust.usize_big
  refine spec_bind (packed_len_spec _ (by rw [words_val]; decide)) fun i hi => ?_
  rw [words_val, packed_1280] at hi
  refine spec_bind (kem_bytes_spec hA) fun k hk => ?_
  step*
omit X in
theorem unpad_spec (share pad : field.Shares) (v : List Fq) (p : ℕ → Fq) (hv : Holds share.val v) (hl : v.length = 1280)
    (hp : Streams pad 1280 p) : newcomer.unpad share pad ⦃ r => Holds r.val (v.mapIdx fun c a => a - p c) ⦄ := by
  unfold newcomer.unpad newcomer.unpad_loop
  have hp' := (holds_range.1 hp).reads
  have e1 := words_val
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Fq, F = (v.getD · 0) := ⟨_, rfl⟩
  refine index_loop _ (fun k (a : field.Shares × field.Shares) => a.2 = pad ∧ Has a.1.val 1280 fun i =>
    if i < k then F i - p i else F i) _ _ _ _ (by simp) ⟨rfl, hl ▸ (holds_iff.1 hv).congr fun i _ => by simp [hF]⟩ ?_ ?_
  · rintro c it it' ⟨a, pd⟩ hc e ⟨rfl, h⟩
    simp only [newcomer.unpad_loop.body, e, bind_tc_ok]
    have la := h.1
    dsimp only at la h
    refine spec_bind (read_vec h.reads rfl (by omega)) fun y hy => spec_bind (read_vec hp' rfl (by omega)) fun z hz => ?_
    rw [if_neg (lt_irrefl _)] at hy
    refine spec_bind (sub_is hy hz) fun u hu => ?_
    step as ⟨old, back, hold, hback⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hback]
    refine (by simpa using h.set (i := c.val) hu : Has _ _ _).congr fun i hi => ?_
    by_cases ei : i = c.val
    · subst ei; rw [Function.update_self, if_pos (Nat.lt_succ_self _)]
    · rw [Function.update_of_ne ei]
      by_cases c1 : i < c.val
      · rw [if_pos c1, if_pos (by omega)]
      · rw [if_neg c1, if_neg (by omega)]
  · rintro it it' ⟨a, pd⟩ e ⟨rfl, h⟩
    simp only [newcomer.unpad_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, holds_iff.2 ?_⟩
    rw [List.length_mapIdx, hl]
    refine h.congr fun i hi => ?_
    rw [if_pos (by omega)]
    simp [hF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < v.length)]
theorem gave_spec (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O) (giver : U32)
    (hg : Entry x.committee giver.val) (b : Slice U8) (i n : Usize) (hb : i.val + 64 * n.val + 4627 ≤ b.val.length) :
    newcomer.gave x giver b i n ⦃ r => r = true ↔ Party.Gave O m giver.val (bytes b.val) i.val n.val ⦄ := by
  unfold newcomer.gave
  have eid := sig_val
  have hmax := b.property
  obtain ⟨k1, k2, -⟩ := hx.keyed hv
  step as ⟨i1, hi1⟩
  step as ⟨stop, hstop⟩
  refine spec_bind (task_name_spec x m hx k1 k2 hA) fun a ha => ?_
  refine spec_bind (digest_at_spec b _ (by simp; omega)) fun a1 ha1 => spec_bind (digest_at_spec b _ (by simp; omega)) fun a2 ha2 => ?_
  step as ⟨s, hs, ls⟩
  refine spec_bind (give_statement_spec hA a a1 a2 s (by scalar_tac)) fun what hwhat => ?_
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1⟩
  refine spec_mono (committee_signed_spec _ giver _ what s1 hg hA) fun r hr => ?_
  rw [hr, given_bytes, hwhat, ha, ha1, ha2, bytes_of_slice hs (n := 64 * n.val) (by omega), bytes_of_slice hs1 (n := 4627) (by omega), hstop, hi1,
    Party.Gave, Party.giveText, take_128, hx.who, List.append_assoc (m.name O)]
  rfl
theorem all_gave_spec (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O) (b : Slice U8)
    (l : Slice U32) (hl : ∀ j ∈ l.val, Entry x.committee j.val) (i n : Usize)
    (hb : i.val + l.val.length * (64 * n.val + 4627) ≤ b.val.length) :
    newcomer.all_gave x b l i n ⦃ r => r = true ↔
      ∀ k < l.val.length, Party.Gave O m ((nats l.val).getD k 0) (bytes b.val) (i.val + k * (64 * n.val + 4627)) n.val ⦄ := by
  unfold newcomer.all_gave newcomer.all_gave_loop
  have eid := sig_val
  have hmax := b.property
  refine spec_mono (all_loop _ (fun k => Party.Gave O m ((nats l.val).getD k 0) (bytes b.val) (i.val + k * (64 * n.val + 4627)) n.val)
    _ _ _ (by simp) ?_ ?_) fun r hr => by simpa using hr
  · intro k it it' ok _ hk e
    simp only [newcomer.all_gave_loop.body, e, bind_tc_ok]
    have hk' : k.val < l.val.length := by simpa using hk
    have hmul : k.val * (64 * n.val + 4627) + (64 * n.val + 4627) ≤ l.val.length * (64 * n.val + 4627) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk'
    step as ⟨j, hj⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have e2 : i2.val = 64 * n.val + 4627 := by omega
    have : k.val * i2.val ≤ Usize.max := by rw [e2]; omega
    step as ⟨i3, hi3⟩
    rw [e2] at hi3
    step as ⟨i4, hi4⟩
    refine spec_bind (gave_spec hA x m hx hv j (hl _ (hj ▸ List.getElem_mem _)) b i4 n (by omega)) fun g hg => ?_
    rw [show j.val = (nats l.val).getD k.val 0 by simp [hj, nats, List.getD_eq_getElem?_getD, hk'], hi4, hi3] at hg
    split
    · rename_i h1; exact (spec_ok _).2 ⟨_, rfl, fun c => ⟨c, hg.1 h1⟩, fun c => c.1⟩
    · rename_i h1; exact (spec_ok _).2 ⟨_, rfl, fun c => (by cases c), fun c => absurd (hg.2 c.2) h1⟩
  · intro it it' ok e
    simp only [newcomer.all_gave_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem moved_spec (hW : Words64) (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (b : Slice U8) :
    newcomer.moved x b ⦃ r => r = true ↔ Party.Moved O m (bytes b.val) ⦄ := by
  classical
  unfold newcomer.moved
  have big := links_max hW
  have eid := sig_val
  have e2 : (bytes b.val).length = b.val.length := by simp [Rust.bytes]
  have ht := hx.target
  have hsm := hx.small.2
  have hk := hx.keyed (O := O)
  cases hn : x.target with
  | none => exact (spec_ok _).2 (by simp [Party.Moved, ht, hn])
  | some next =>
  rw [hn] at ht hsm hk
  have hs := hx.sharing
  generalize x.sharing = ts at hs
  generalize hm : m.sharing = ms at hs
  cases hs with
  | none => exact (spec_ok _).2 (by simp [Party.Moved, hm])
  | @some sh s hsh =>
  simp only [Option.map_some] at ht
  have key : Party.Moved O m (bytes b.val) ↔ ∃ l ∈ Party.parties (bytes b.val) 128 m.who.all,
      m.Valid O ∧ l.length = m.who.f + 1 ∧
      (bytes b.val).length = 129 + l.length * (1 + (64 * (committee next).keys.length + Party.sigBytes)) +
        (committee next).keys.length * Party.sigBytes ∧
      (committee next).allSigned O (committee next).all "gyre/stored"
        (O.digest 25 ((Party.made O ((bytes b.val).take 64) (Party.cut (bytes b.val) 64 64) s.rho s.t).name ++ (committee next).name O)) (bytes b.val)
        (129 + l.length * (1 + (64 * (committee next).keys.length + Party.sigBytes))) ∧
      ∀ k < l.length, Party.Gave O m (l.getD k 0) (bytes b.val)
        (129 + l.length + k * (64 * (committee next).keys.length + Party.sigBytes)) (committee next).keys.length := by
    simp only [Party.Moved, ht, hm, Option.mem_def, Option.some.injEq, exists_eq_left']
  rw [key]
  refine spec_bind (task_valid_spec x m hx hA) fun v hv => ?_
  split
  swap
  · rename_i h1
    exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, c, _⟩ => (h1 (hv.2 c)).elim⟩
  rename_i h1
  have hv := hv.1 h1
  obtain ⟨k1, k2, k3⟩ := hk hv
  have few := (k2 next rfl).few
  refine spec_bind (committee_parties_spec _ hx.small.1) fun all hall => ?_
  refine spec_bind (parties_at_spec b 128#usize _) fun o ho => ?_
  rw [Rust.deref_val, hall, ← hx.who] at ho
  change _ = Party.parties _ 128 _ at ho
  rcases o with _ | l
  · exact (spec_ok _).2 ⟨nofun, fun ⟨l, hl, _⟩ => by rw [← ho] at hl; cases hl⟩
  simp only [Option.map_some] at ho
  have hle := parties_le ho.symm
  have e1 : (nats l.val).length = l.val.length := by simp [nats]
  have hf : m.who.f = x.committee.f.val := by rw [hx.who]; rfl
  have en : (committee next).keys.length = next.keys.val.length := by simp [committee, strings]
  have small := (hsm next rfl).1
  have pick : ∀ P : List ℕ → Prop, (∃ l' ∈ Party.parties (bytes b.val) 128 m.who.all, P l') ↔ P (nats l.val) := fun P => by
    rw [← ho]; simp
  rw [pick]
  simp only [e1, hf, en, Party.sigBytes, e2]
  step as ⟨fr, hfr⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  rw [vec_len_val] at hfr hi2
  have : (alloc.vec.Vec.len l).val * i3.val ≤ 255 * 2 ^ 38 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨i4, hi4⟩
  step as ⟨rc, hrc⟩
  have e3 : i3.val = 64 * next.keys.val.length + 4627 := by omega
  rw [vec_len_val, e3] at hi4
  have erc : 129 + l.val.length * (1 + (64 * next.keys.val.length + 4627)) = rc.val := by
    have : l.val.length * (1 + (64 * next.keys.val.length + 4627)) = l.val.length + l.val.length * (64 * next.keys.val.length + 4627) := by
      ring
    omega
  rw [erc]
  step as ⟨i6, hi6⟩
  split
  · rename_i hc
    exact (spec_ok _).2 ⟨nofun, fun c => by simp at hc; exact (hc (c.2.1.trans hi6.symm)).elim⟩
  rename_i hc
  have hc : l.val.length = x.committee.f.val + 1 := by rw [← hi6]; simpa using hc
  have : (alloc.vec.Vec.len next.keys).val * task.ID_SIG_BYTES.val ≤ 128 * 4627 := Nat.mul_le_mul (by simpa using few) eid.le
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  rw [vec_len_val, eid] at hi8
  split
  · rename_i hd
    exact (spec_ok _).2 ⟨nofun, fun c => by simp at hd; exact (hd (by omega)).elim⟩
  rename_i hd
  have hd : b.val.length = rc.val + next.keys.val.length * 4627 := by simp at hd; omega
  refine spec_bind (digest_at_spec b _ (by simp; omega)) fun a1 ha1 => spec_bind (digest_at_spec b _ (by simp; omega)) fun a2 ha2 => ?_
  rw [key_clone, bind_tc_ok]
  refine spec_bind (sharing_made_spec a1 a2 _ _ _ hsh.1 hA) fun s1 ⟨_, hs1⟩ => ?_
  refine spec_bind (committee_parties_spec _ (hsm next rfl)) fun all' hall' => ?_
  have lall : all'.val.length = next.keys.val.length := by
    have := congrArg List.length hall'; simpa [nats, Party.Committee.all, Party.upTo, en] using this
  refine spec_bind (committee_name_spec next (k2 next rfl) hA) fun a3 ha3 => spec_bind (receipt_statement_spec hA _ _) fun a4 ha4 => ?_
  refine spec_bind (committee_all_signed_spec _ _ _ a4 b rc (fun j hj => entry_of_all
    (hall' ▸ List.mem_map_of_mem (by rwa [Rust.deref_val] at hj))) (by rw [Rust.deref_val, lall]; omega) hA) fun b1 hb1 => ?_
  have hiff : b1 = true ↔ (committee next).allSigned O (committee next).all "gyre/stored"
      (O.digest 25 ((Party.made O ((bytes b.val).take 64) (Party.cut (bytes b.val) 64 64) s.rho s.t).name ++ (committee next).name O))
      (bytes b.val) rc.val := by
    rw [hb1, Rust.deref_val, stored_bytes, ha4, ha3, hs1.2, ha1, ha2, Party.Committee.allSigned, ← hall']
    simp only [nats, List.length_map]; rfl
  split
  · rename_i h2
    refine spec_mono (all_gave_spec hA x m hx hv b (alloc.vec.Vec.deref l) (fun j hj => entry_of_all ?_) fr (alloc.vec.Vec.len next.keys) (by
      rw [Rust.deref_val, vec_len_val]; omega)) fun b2 hb2 => ?_
    · rw [← hx.who]; exact ((parties_some ho.symm).2.2 _ (List.mem_map_of_mem (by rwa [Rust.deref_val] at hj))).2
    rw [hb2, Rust.deref_val, vec_len_val, hfr]
    exact ⟨fun c => ⟨hv, by omega, by omega, hiff.1 h2, c⟩, fun c => c.2.2.2.2⟩
  · rename_i h2
    exact (spec_ok _).2 ⟨nofun, fun c => absurd (hiff.2 c.2.2.2.1) h2⟩
@[step] theorem may_erase_spec (hW : Words64) (hA : Answers O) (share : task.Share) (sm : Party.Share) (h : ShareIs share sm)
    (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (b : Slice U8) :
    newcomer.may_erase share x b ⦃ r => r = true ↔ Party.MayErase O sm m (bytes b.val) ⦄ := by
  unfold newcomer.may_erase Party.MayErase
  have keyed : Party.Moved O m (bytes b.val) → Keyed x.committee := fun ⟨_, _, _, _, _, _, v, _⟩ => (hx.keyed v).1
  have hs := hx.sharing
  generalize x.sharing = ts at hs
  generalize hm : m.sharing = ms at hs
  cases hs with
  | none => exact (spec_ok _).2 ⟨nofun, fun ⟨⟨_, _, _, e, _⟩, _⟩ => by rw [hm] at e; cases e⟩
  | @some sh s hsh =>
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  rw [array_ne, bind_tc_ok]
  split <;> rename_i e1
  · simp only [decide_eq_true_eq] at e1
    exact (spec_ok _).2 ⟨nofun, fun g => (e1 (by rw [← array_bytes, h.sharing.2, hsh.2, g.2.2])).elim⟩
  have e1 : share.sharing.name = sh.name := by simpa using e1
  refine spec_bind (committee_name_total _ hA) fun cn hcn => ?_
  rw [array_ne, bind_tc_ok]
  split <;> rename_i e2
  · simp only [decide_eq_true_eq] at e2
    exact (spec_ok _).2 ⟨nofun, fun g => (e2 (by rw [← array_bytes, h.committee, hcn.1 (keyed g.1), g.2.1, hx.who])).elim⟩
  have e2 : share.committee = cn := by simpa using e2
  refine spec_mono (moved_spec hW hA x m hx b) fun r hr => hr.trans ⟨fun g => ⟨g, ?_, ?_⟩, (·.1)⟩
  · rw [← h.committee, e2, hcn.1 (keyed g), hx.who]
  · rw [← h.sharing.2, ← hsh.2, e1]
theorem lt_at {k : ℕ} : ∀ {A B : Bytes}, A.take k = B.take k → (ha : k < A.length) → (hb : k < B.length) → A[k] ≠ B[k] →
    (A < B ↔ A[k] < B[k]) := by
  induction k with
  | zero =>
    rintro (_ | ⟨a, A⟩) (_ | ⟨b, B⟩) _ ha hb h
    iterate 3 simp at ha hb
    simp_all [List.cons_lt_cons_iff]
  | succ k ih =>
    rintro (_ | ⟨a, A⟩) (_ | ⟨b, B⟩) e ha hb h
    iterate 3 simp at ha hb
    obtain ⟨rfl, e'⟩ := List.cons.inj (show a :: A.take k = b :: B.take k from e)
    simpa [List.cons_lt_cons_iff] using ih e' (by simpa using ha) (by simpa using hb) h
theorem before_spec (a b : Array U8 32#usize) : newcomer.before a b ⦃ r => r = true ↔ bytes a.val < bytes b.val ⦄ := by
  unfold newcomer.before newcomer.before_loop
  have la : (bytes a.val).length = 32 := by simp
  have lb : (bytes b.val).length = 32 := by simp
  refine index_loop _ (fun k (s : Bool × Bool) => if s.1 then (s.2 = true ↔ bytes a.val < bytes b.val)
    else s.2 = false ∧ (bytes a.val).take k = (bytes b.val).take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨d, l⟩ hk e h
    have hk : k.val < 32 := hk
    simp only [newcomer.before_loop.body, e, bind_tc_ok]
    cases d with
    | true => exact (spec_ok _).2 ⟨_, rfl, h⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      step as ⟨x, ex⟩; step as ⟨y, ey⟩
      have ga : (bytes a.val)[k.val] = byte x := by simp [bytes, ex]
      have gb : (bytes b.val)[k.val] = byte y := by simp [bytes, ey]
      split
      · rename_i ne
        step as ⟨x', ex'⟩; step as ⟨y', ey'⟩
        refine ⟨_, rfl, ?_⟩
        have ne' : (bytes a.val)[k.val] ≠ (bytes b.val)[k.val] := by
          rw [ga, gb]; intro c; have := congrArg Fin.val c; simp only [byte] at this; scalar_tac
        simp only [↓reduceIte, decide_eq_true_eq]
        rw [lt_at h.2 (by omega) (by omega) ne', ga, gb, ex', ey', ← ex, ← ey]
        exact Iff.rfl
      · rename_i eq
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have xy : x = y := UScalar.eq_of_val_eq (by simpa using eq)
        exact ⟨h.1, by rw [List.take_add_one, List.take_add_one, h.2, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), ga, gb, xy]⟩
  · rintro it it' ⟨d, l⟩ e h
    simp only [newcomer.before_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    cases d with
    | true => exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h
      simp [h.1, h.2]
theorem may_erase_abandoned_spec (hW : Words64) (hA : Answers O) (share : task.Share) (sm : Party.Share) (h : ShareIs share sm)
    (c : task.Committee) (hc : Small c) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (b : Slice U8) :
    newcomer.may_erase_abandoned share c x b ⦃ r => r = true ↔ Party.MayEraseAbandoned O sm (committee c) m (bytes b.val) ⦄ := by
  unfold newcomer.may_erase_abandoned Party.MayEraseAbandoned
  have hs := hx.sharing
  generalize x.sharing = ts at hs
  generalize hm : m.sharing = ms at hs
  cases hs with
  | none => exact (spec_ok _).2 ⟨nofun, fun ⟨⟨_, _, _, e, _⟩, _⟩ => by rw [hm] at e; cases e⟩
  | @some sh s hsh =>
  have htg := hx.target
  cases ht : x.target with
  | none => exact (spec_ok _).2 ⟨nofun, fun ⟨⟨_, e, _⟩, _⟩ => by rw [htg, ht] at e; cases e⟩
  | some next =>
  rw [ht] at htg
  simp only [htg, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
  refine spec_bind (committee_valid_spec c hc hA) fun w hw => ?_
  split
  swap
  · rename_i h2; exact (spec_ok _).2 ⟨nofun, fun e => (h2 (hw.2 e.2.1)).elim⟩
  rename_i h2
  have hw := hw.1 h2
  refine spec_bind (committee_name_spec _ (.of_valid hw) hA) fun cn hcn => ?_
  rw [array_ne, bind_tc_ok]
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    exact (spec_ok _).2 ⟨nofun, fun g => (e (by rw [← array_bytes, h.committee, hcn, g.2.2.1])).elim⟩
  rename_i e1
  have e1 : share.committee = cn := by simpa using e1
  rw [array_ne, bind_tc_ok]
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    exact (spec_ok _).2 ⟨nofun, fun g => (e (by rw [← array_bytes, hsh.2]; exact g.2.2.2.1)).elim⟩
  rename_i e2
  have e2 : c.origin = sh.name := by simpa using e2
  rw [array_ne, bind_tc_ok]
  split
  · rename_i e
    simp only [decide_eq_true_eq] at e
    exact (spec_ok _).2 ⟨nofun, fun g => (e (array_bytes.1 g.2.2.2.2.1)).elim⟩
  rename_i e3
  have e3 : c.parent = next.parent := by simpa using e3
  refine spec_bind (before_spec _ _) fun q hq => ?_
  split
  swap
  · rename_i e; exact (spec_ok _).2 ⟨nofun, fun g => (e (hq.2 g.2.2.2.2.2)).elim⟩
  rename_i e4
  refine spec_mono (moved_spec hW hA x m hx b) fun u hu => ?_
  exact hu.trans ⟨fun mv => ⟨mv, hw, by rw [← h.committee, e1, hcn], by rw [← hsh.2, ← e2]; rfl, array_bytes.2 e3, hq.1 e4⟩, (·.1)⟩
theorem unwrap_spec (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (hv : m.Valid O)
    (n : Usize) (j : U32) (hj : 1 ≤ j.val ∧ j.val ≤ n.val) (link : Array U8 64#usize) (giver : U32) (hg : Entry x.committee giver.val)
    (b : Slice U8) (i : Usize) (hb : i.val + 64 * n.val + 4627 + 5248 ≤ b.val.length) :
    newcomer.unwrap x n j link giver b i ⦃ r => Option.Rel (fun s v => Holds s.val v ∧ v.length = 1280) r
      (Party.unwrap O m n.val j.val (bytes link.val) giver.val (bytes b.val) i.val) ⦄ := by
  classical
  unfold newcomer.unwrap
  have eid := sig_val
  have hmax := b.property
  have e2 : (bytes b.val).length = b.val.length := by simp [Rust.bytes]
  step as ⟨i0, hi0⟩
  step as ⟨i1, hi1⟩
  step as ⟨fr, hfr⟩
  refine spec_bind (newcomer_parcel_len_spec hA) fun i2 hi2 => ?_
  step as ⟨i3, hi3⟩
  step as ⟨s, hs⟩
  have efr : fr.val = i.val + 64 * n.val + 4627 := by omega
  refine spec_bind (hA.digest _ _) fun a ha => ?_
  rw [bytes_of_slice hs (n := 5248) (by omega), show message.OF_GIFT.val = 23 by unfold message.OF_GIFT; rfl] at ha
  step as ⟨i4, hi4⟩
  have e4 : i4.val = j.val := by rw [hi4]; exact cast_usize_u32 j
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  refine spec_bind (digest_at_spec b i7 (by omega)) fun a1 ha1 => ?_
  rw [show i7.val = i.val + 64 * (j.val - 1) by omega] at ha1
  rw [array_eq, bind_tc_ok]
  simp only [Party.unwrap, Party.sigBytes, Party.kemBytes, packed_1280, ← efr, Nat.reduceAdd, ← ha, ← ha1, ← bytes_arr_inj,
    Option.bind_eq_bind]
  split
  swap
  · rename_i h1
    rw [if_pos fun c => h1 (by simpa using c.1)]; exact (spec_ok _).2 .none
  rename_i h1
  refine spec_bind (gave_spec hA x m hx hv giver hg b i n (by omega)) fun g hgv => ?_
  split
  swap
  · rename_i h2
    rw [if_pos fun c => h2 (hgv.2 c.2)]; exact (spec_ok _).2 .none
  rename_i h2
  rw [if_neg (not_not.2 ⟨by simpa using h1, hgv.1 h2⟩), unpack_cut _ _ _ _ _ (by rw [packed_1280]) (by omega)]
  refine spec_bind (kem_bytes_spec hA) fun k hk => ?_
  step as ⟨i9, hi9⟩
  refine spec_bind (unpack_spec b i9 _ (by rw [words_val]; decide)) fun o ho => ?_
  rw [words_val, hi9, hk] at ho
  generalize hu : Party.unpack (bytes b.val) (fr.val + 1568) 1280 = u at ho
  cases ho with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    exact .none
  | @some sv v hsv =>
  have lv : v.length = 1280 := (Party.unpack_some hu).1
  simp only [Rust.branch_some, bind_tc_ok]
  refine spec_bind (kem_bytes_spec hA) fun k' hk' => ?_
  step as ⟨i11, hi11⟩
  step as ⟨ct, hct⟩
  have ect : bytes ct.val = (Party.cut (bytes b.val) fr.val 5248).take 1568 := by
    rw [bytes_of_slice hct (n := 1568) (by omega), Party.cut, Party.cut, List.take_take]; rfl
  refine spec_bind (hA.linkKemSeed link) fun z2 hz2 => ?_
  step as ⟨a2, ea2⟩
  refine spec_bind (hA.decapsulate a2 ct) fun o1 ho1 => ?_
  rw [ea2, hz2, ect] at ho1
  rw [← ho1]
  rcases o1 with _ | secret
  · simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    exact .none
  simp only [Rust.branch_some, bind_tc_ok]
  step as ⟨sk, esk⟩
  refine spec_bind (digest_at_spec b _ (by simp; omega)) fun a3 ha3 => spec_bind (digest_at_spec b _ (by simp; omega)) fun a4 ha4 => ?_
  refine spec_bind (hA.givePad sk ct a3 a4 giver j) fun pad hpad => ?_
  refine spec_bind (unpad_spec sv pad v _ hsv lv hpad) fun r hr => (spec_ok _).2 (.some ⟨?_, by simp [lv]⟩)
  rw [ha3, ha4, ect, esk] at hr
  exact hr
omit X in
theorem gifts_eq {me : Party.Identity} {m : Party.Task} {j : ℕ} {link : Bytes} {held : Option Party.Share} {b : Bytes}
    {next : Party.Committee} {old : Party.Sharing} (ht : m.target = some next) (hs : m.sharing = some old) :
    Party.gifts O me m j link held b = open Classical in
      if ¬ (m.Valid O ∧ j ∈ next.all ∧ next.keys.getD (j - 1) [] = me.vk ∧ held = none ∧
        O.kemKey (O.linkKemSeed link) = next.linkKey j) then .error .notApproved
      else (Party.parties b 128 m.who.all).elim (.error .malformed) fun l =>
        if b.length ≠ 129 + l.length * (1 + (64 * next.keys.length + 4627 + 5248)) then .error .malformed
        else .ok ((List.range l.length).filterMap fun k => (Party.unwrap O m next.keys.length j link (l.getD k 0) b
          (129 + l.length + k * (64 * next.keys.length + 4627 + 5248))).map (l.getD k 0, ·)) := by
  simp only [Party.gifts, ht, hs]
  split
  · rfl
  cases Party.parties b 128 m.who.all with
  | none => rfl
  | some l =>
    simp only [Option.elim_some, Party.sigBytes, Party.kemBytes, packed_1280, Nat.add_assoc, Nat.reduceAdd]
    split
    · rfl
    have (g : ℕ → ℕ → Option (ℕ × List Fq)) : l.mapIdx g = (List.range l.length).map fun k => g k (l.getD k 0) :=
      List.ext_getElem (by simp) fun k h1 h2 => by
        have : k < l.length := by simpa using h1
        simp [List.getD_eq_getElem?_getD, this]
    rw [this, List.filterMap_map]; rfl
/-- The result of `receive` reads as the model's. -/
def Received : core.result.Result (task.Share × alloc.vec.Vec U8) message.Abort → Except Party.Abort (Party.Share × Bytes) → Prop
  | .Ok a, .ok b => ShareIs a.1 b.1 ∧ bytes a.2.val = b.2
  | .Err e, .error e' => abort e = e'
  | _, _ => False
omit X in
theorem vec_ne (a b : alloc.vec.Vec U8) :
    alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8 a b = .ok (decide (a.val ≠ b.val)) := by
  have key : ∀ u v : List U8, u.length = v.length → (u.zip v).anyM (m := Result)
      (fun x => match x with | (x0, x1) => core.cmp.PartialEqU8.ne x0 x1) = .ok (decide (u ≠ v)) := by
    intro u
    induction u with
    | nil => intro v h; cases v <;> simp_all [pure]
    | cons x u ih =>
      intro v h
      cases v with
      | nil => simp at h
      | cons y v =>
        have := ih v (by simpa using h)
        by_cases e : x = y
        · simpa [e] using this
        · have e' : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
          simp [e, e', pure]
  unfold alloc.vec.partial_eq.PartialEqVec.ne
  split
  · exact key _ _ ‹_›
  · have : a.val ≠ b.val := fun h => ‹¬ _› (congrArg List.length h)
    simp [this]

/-- `Party.Receives`, with a property `D` of the degree, the gifts and the result of decoding. -/
def ReceivesBy (D : ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq)) → Prop) (O : Party.Oracles) (me : Party.Identity) (x : Party.Task)
    (j : ℕ) (link : Bytes) (held : Option Party.Share) (b : Bytes) (r : Except Party.Abort (Party.Share × Bytes)) : Prop :=
  match Party.gifts O me x j link held b, x.sharing, x.target with
  | .error e, _, _ => r = .error e
  | .ok l, some old, some next => ∃ d, D x.who.f l d ∧ r = d.elim (.error .tooFew) fun g =>
      let s := Party.made O (b.take 64) (Party.cut b 64 64) old.rho old.t
      let v := Party.through ((g.take (x.who.f + 1)).map (·.1)) (g.map (·.2)) 0 1280
      .ok (⟨s, next.name O, j, x.wide, (v.getD · 0), link⟩, me.sign O "gyre/stored" (O.digest 25 (s.name ++ next.name O)))
  | _, _, _ => False
/-- On the inputs of a newcomer, the result of the decoder has the property `D`. -/
def DecodesBy (D : ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq)) → Prop) : Prop :=
  ∀ (points : alloc.vec.Vec U32) (vectors : alloc.vec.Vec field.Shares) (f len : Usize) (l : List (ℕ × List Fq)), l.map (·.1) = nats points.val →
    List.Forall₂ (fun s a => Holds s.val a.2 ∧ a.2.length = len.val) vectors.val l → (nats points.val).Nodup → (∀ p ∈ nats points.val, p < q) →
    f.val ≤ 64 → points.val.length ≤ 256 → len.val = 1280 → poly.decode points vectors f len ⦃ r => ∃ d, (Party.Decodes f.val 1280 l d ∧ D f.val l d) ∧
      Option.Rel (fun (x : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares) g =>
        nats x.1.val = g.map (·.1) ∧ List.Forall₂ (fun s a => Holds s.val a.2) x.2.val g) r d ⦄
theorem newcomer_receive_by {D} (hD : DecodesBy D) (hW : Words64) (hA : Answers O) (me : task.Identity) (x : task.Task) (m : Party.Task)
    (hx : TaskIs x m) (j : U32) (link : Array U8 64#usize) (held : Option task.Share) (h : Option Party.Share)
    (hh : Option.Rel ShareIs held h) (b : Slice U8) (hedge : Array U8 64#usize) :
    newcomer.take_gifts me x j link held b hedge ⦃ r => ∃ out,
      ReceivesBy D O (identity me (bytes hedge.val)) m j.val (bytes link.val) h (bytes b.val) out ∧ Received r out ⦄ := by
  classical
  unfold newcomer.take_gifts
  have big := links_max hW
  have eid := sig_val
  have e2 : (bytes b.val).length = b.val.length := by simp [Rust.bytes]
  have refuse (e : message.Abort) (hg : Party.gifts O (identity me (bytes hedge.val)) m j.val (bytes link.val) h (bytes b.val) =
      .error (abort e)) : (Result.ok (core.result.Result.Err e) : Result (core.result.Result (task.Share × alloc.vec.Vec U8) message.Abort))
      ⦃ r => ∃ out, ReceivesBy D O (identity me (bytes hedge.val)) m j.val (bytes link.val) h (bytes b.val) out ∧ Received r out ⦄ :=
    (spec_ok _).2 ⟨.error (abort e), by simp only [ReceivesBy, hg], rfl⟩
  have okor {T : Type} (o : Option T) (e : message.Abort) : core.option.Option.ok_or o e =
      .ok (o.elim (.Err e) .Ok) := by cases o <;> rfl
  have back (e : message.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (task.Share × alloc.vec.Vec U8) (core.convert.FromSame message.Abort) (.Err e) = .ok (.Err e) := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp only [core.option.Option.as_ref, okor, bind_tc_ok]
  have ht := hx.target
  have hsm := hx.small.2
  have hk := hx.keyed (O := O)
  cases hn : x.target with
  | none =>
    simp only [Option.elim_none, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back]
    exact refuse _ (by simp only [Party.gifts, ht, hn]; rfl)
  | some next =>
  rw [hn] at ht hsm hk
  simp only [Option.map_some] at ht
  have hs := hx.sharing
  cases hsx : x.sharing with
  | none =>
    rw [hsx] at hs
    simp only [Option.elim_none, Option.elim_some, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back]
    have hm : m.sharing = none := by generalize m.sharing = ms at hs; cases hs; rfl
    exact refuse _ (by simp only [Party.gifts, ht, hm]; rfl)
  | some sh =>
  rw [hsx] at hs
  obtain ⟨s, hm, hsh⟩ : ∃ s, m.sharing = some s ∧ SharingIs sh s := by
    generalize m.sharing = ms at hs; cases hs; exact ⟨_, rfl, ‹_›⟩
  have ge := gifts_eq (O := O) (me := identity me (bytes hedge.val)) (j := j.val) (link := bytes link.val) (held := h)
    (b := bytes b.val) ht hm
  have en : (committee next).keys.length = next.keys.val.length := by simp [committee, strings]
  have hall : j.val ∈ (committee next).all ↔ 1 ≤ j.val ∧ j.val ≤ next.keys.val.length := by
    simp only [Party.Committee.all, Party.upTo, List.mem_range'_1, en]; omega
  simp only [Option.elim_some, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (task_valid_spec x m hx hA) fun v hv => ?_
  split
  swap
  · rename_i h1; exact refuse _ (by rw [ge, if_pos fun c => h1 (hv.2 c.1)]; rfl)
  rename_i h1
  have hv := hv.1 h1
  obtain ⟨k1, k2, k3⟩ := hk hv
  have k2 := k2 next rfl
  have few := k2.few
  split
  · rename_i h2; exact refuse _ (by rw [ge, if_pos fun c => by have := (hall.1 c.2.1).1; scalar_tac]; rfl)
  rename_i h2
  have j1 : 1 ≤ j.val := by scalar_tac
  have ec := cast_usize_u32 j
  simp only [lift, bind_tc_ok]
  split
  · rename_i h3; exact refuse _ (by rw [ge, if_pos fun c => by have := (hall.1 c.2.1).2; scalar_tac]; rfl)
  rename_i h3
  have j2 : j.val ≤ next.keys.val.length := by scalar_tac
  step as ⟨i2, hi2⟩
  step as ⟨vk, hvk⟩
  have evk : (committee next).keys.getD (j.val - 1) [] = bytes vk.val := by
    rw [hvk, ← strings_getD]; simp only [committee, hi2, ec]
  rw [vec_ne, bind_tc_ok]
  split
  · rename_i h4
    exact refuse _ (by rw [ge, if_pos fun c => by simp at h4; exact h4 (bytes_inj.1 (evk.symm.trans c.2.2.1))]; rfl)
  rename_i h4
  have c3 : (committee next).keys.getD (j.val - 1) [] = (identity me (bytes hedge.val)).vk := by
    simp at h4; rw [evk, h4]; rfl
  cases hh with
  | some _ => exact refuse _ (by rw [ge, if_pos fun c => nomatch c.2.2.2.1]; rfl)
  | none =>
  have c4 : (none : Option Party.Share) = none := rfl
  refine (if_neg (c := (none : Option task.Share).isSome = true) nofun).symm ▸ ?_
  refine spec_bind (hA.linkKemSeed link) fun z hz => ?_
  step as ⟨a, ea⟩
  have ha : bytes a.val = O.linkKemSeed (bytes link.val) := by rw [ea, hz]
  refine spec_bind (hA.kemKey a) fun ek ⟨hek, _⟩ => ?_
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) ek () = .ok ek.slice by
    simp [alloc.vec.Vec.index], bind_tc_ok]
  refine spec_bind (committee_link_key_spec next j ⟨j1, j2⟩ k2 hA) fun lk ⟨hlk, _⟩ => ?_
  rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) lk () = .ok lk from rfl, bind_tc_ok,
    ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq ek.slice lk), bind_tc_ok]
  have hkey : ek.slice.val = lk.val ↔ O.kemKey (O.linkKemSeed (bytes link.val)) = (committee next).linkKey j.val := by
    rw [← ha, ← hek, ← hlk, bytes_inj]; rfl
  split
  · rename_i h6; exact refuse _ (by rw [ge, if_pos fun c => by simp at h6; exact h6 (hkey.2 c.2.2.2.2)]; rfl)
  rename_i h6
  rw [if_neg (not_not.2 ⟨hv, hall.2 ⟨j1, j2⟩, c3, c4, hkey.1 (by simpa using h6)⟩)] at ge
  refine spec_bind (committee_parties_spec _ hx.small.1) fun all hall' => ?_
  refine spec_bind (parties_at_spec b 128#usize _) fun o ho => ?_
  rw [Rust.deref_val, hall', ← hx.who] at ho
  change _ = Party.parties _ 128 _ at ho
  rw [← ho] at ge
  rcases o with _ | l
  · simp only [Option.elim_none, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back]
    exact refuse _ ge
  simp only [Option.map_some, Option.elim_some, en] at ho ge
  have hle := parties_le ho.symm
  obtain ⟨-, rl, ml⟩ := parties_some ho.symm
  have e1 : (nats l.val).length = l.val.length := by simp [nats]
  rw [e1, e2] at ge
  simp only [Option.elim_some, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨fr, hfr⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  refine spec_bind (newcomer_parcel_len_spec hA) fun i6 hi6 => ?_
  rw [vec_len_val] at hfr hi4
  step as ⟨size, hsize⟩
  have es : size.val = 64 * next.keys.val.length + 4627 + 5248 := by omega
  have : (alloc.vec.Vec.len l).val * size.val ≤ 255 * 2 ^ 20 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  rw [vec_len_val] at hi9
  rw [← es, ← hfr] at ge
  have hexp : l.val.length * (1 + size.val) = l.val.length + l.val.length * size.val := by ring
  split
  · rename_i h7; exact refuse _ (by rw [ge, if_pos fun c => by simp at h7; exact h7 (by omega)]; rfl)
  rename_i h7
  have hb : b.val.length = fr.val + l.val.length * size.val := by simp at h7; omega
  rw [if_neg (not_not.2 (by omega))] at ge
  let g (k : ℕ) : Option (ℕ × List Fq) := (Party.unwrap O m next.keys.val.length j.val (bytes link.val) ((nats l.val).getD k 0)
    (bytes b.val) (fr.val + k * size.val)).map ((nats l.val).getD k 0, ·)
  let I (k : ℕ) (a : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares) : Prop :=
    ((List.range k).filterMap g).map (·.1) = nats a.1.val ∧ List.Forall₂ (fun s (c : ℕ × List Fq) => Holds s.val c.2 ∧ c.2.length = 1280)
      a.2.val ((List.range k).filterMap g) ∧ (nats a.1.val).Sublist ((nats l.val).take k) ∧ a.2.val.length ≤ k
  unfold newcomer.take_gifts_loop
  refine spec_bind (index_loop _ I (I l.val.length) _ _ _ (by simp) (by simp [I, nats]) ?_ ?_) fun ⟨ps, vs⟩ ⟨h1, h2, h3, _⟩ => ?_
  · rintro k it it' ⟨ps, vs⟩ hk e ⟨h1, h2, h3, h4⟩
    simp only [newcomer.take_gifts_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 h3 h4
    have hk' : k.val < l.val.length := by simpa using hk
    have hmul : k.val * size.val + size.val ≤ l.val.length * size.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk'
    have hmax := b.property
    step as ⟨gv, hgv⟩
    have eg : gv.val = (nats l.val).getD k.val 0 := by rw [hgv]; exact party_at hk'
    have mg : gv.val ∈ nats l.val := by rw [hgv]; exact List.mem_map_of_mem (List.getElem_mem _)
    have ht' : (nats l.val).take (k.val + 1) = (nats l.val).take k.val ++ [gv.val] := by
      rw [List.take_add_one, eg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    step as ⟨i3, hi3⟩
    step as ⟨i4', hi4'⟩
    have hu := unwrap_spec hA x m hx hv (alloc.vec.Vec.len next.keys) j (by simpa using ⟨j1, j2⟩) link gv
      (entry_of_all (hx.who ▸ (ml _ mg).2)) b i4' (by rw [vec_len_val]; omega)
    rw [← hsx, ← hn]
    refine spec_bind hu fun o ho => ?_
    rw [vec_len_val, hi4', hi3, eg] at ho
    generalize hU : Party.unwrap O m next.keys.val.length j.val (bytes link.val) ((nats l.val).getD k.val 0) (bytes b.val)
      (fr.val + k.val * size.val) = u at ho
    cases ho with
    | none =>
      have : g k.val = none := by simp only [g, hU]; rfl
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [I, List.range_succ, List.filterMap_append, List.filterMap_cons, this, List.filterMap_nil, List.append_nil, ht']
      exact ⟨h1, h2, h3.trans (List.sublist_append_left _ _), by omega⟩
    | @some sv w hw =>
      have : g k.val = some (gv.val, w) := by simp only [g, hU, eg]; rfl
      have lp := h3.length_le
      simp only [nats, List.length_map, List.length_take] at lp
      step as ⟨gv', hgv'⟩
      obtain rfl : gv' = gv := by rw [hgv', hgv]
      step as ⟨ps1, hps⟩
      step as ⟨vs1, hvs⟩
      refine ⟨_, rfl, ?_⟩
      simp only [I, List.range_succ, List.filterMap_append, List.filterMap_cons, this, List.filterMap_nil, ht', hps, hvs, List.map_append, h1]
      refine ⟨by simp [nats], List.rel_append h2 (.cons hw .nil), ?_, by simp; omega⟩
      rw [nats, List.map_append]; exact h3.append (.refl _)
  · rintro it it' ⟨ps, vs⟩ e h
    simp only [newcomer.take_gifts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  dsimp only at h1 h2 h3
  rw [List.take_of_length_le e1.le] at h3
  have nd : (nats ps.val).Nodup := (rl.imp ne_of_lt).sublist h3
  have lt : ∀ p ∈ nats ps.val, p < q := fun p hp => ((entry_of_all (hx.who ▸ (ml _ (h3.subset hp)).2)).2.trans k1.few).trans_lt (by decide)
  have lp : ps.val.length ≤ 256 := by have := h3.length_le; simp only [nats, List.length_map] at this e1 hle; omega
  have hf : m.who.f = x.committee.f.val := by rw [hx.who]; rfl
  refine spec_bind (hD ps vs _ _ _ h1 (by rwa [words_val]) nd lt k3 lp words_val) fun o ⟨d, ⟨hd, hd'⟩, hrel⟩ => ?_
  rw [← hf] at hd hd'
  cases hrel with
  | none =>
    simp only [Option.elim_none, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, back]
    exact (spec_ok _).2 ⟨.error .tooFew, by simp only [ReceivesBy, ge, hm, ht]; exact ⟨none, hd', rfl⟩, rfl⟩
  | @some pv gl hgl =>
  obtain ⟨p1, v1⟩ := pv
  obtain ⟨g1, g2⟩ := hgl
  dsimp only at g1 g2
  obtain ⟨sub, many, -⟩ := hd.1 gl rfl
  have l1 : p1.val.length = gl.length := by simpa [nats] using congrArg List.length g1
  simp only [Option.elim_some, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨i12, hi12⟩
  step as ⟨s4, hs4⟩
  have e4 : nats s4.val = (gl.take (m.who.f + 1)).map (·.1) := by
    rw [hs4, List.map_take, ← g1, hf, ← hi12]; simp [nats, List.slice, List.map_take]
  have s4sub : (nats s4.val).Sublist (nats ps.val) := by rw [e4, ← h1]; exact ((List.take_sublist _ _).trans sub).map _
  have l4 : s4.val.length ≤ gl.length := by have := congrArg List.length e4; simp [nats] at this; omega
  have lg : gl.length ≤ 256 := by have := congrArg List.length h1; have := sub.length_le; simp [nats] at *; omega
  refine spec_bind (weights_spec s4 0#u32 (nd.sublist s4sub) (fun p hp => lt p (s4sub.subset hp)) (by decide) (by omega)) fun ws hws => ?_
  have lw := hws.length
  simp only [List.length_map, nats] at lw
  have len : ∀ c ∈ gl, c.2.length = 1280 := fun c hc => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 (sub.subset hc)
    exact ((List.forall₂_iff_get.1 h2).2 k (h2.length_eq ▸ hk) hk).2
  refine spec_bind (combine_spec _ _ _ _ (gl.map (·.2)) (by rwa [Rust.deref_val]) ?_ (by simp [nats]; omega) (by rw [words_val]; decide)
    (by rw [Rust.deref_val]; omega)) fun s1 hs1 => ?_
  · rw [Rust.deref_val, List.forall₂_map_right_iff, words_val]
    refine List.forall₂_iff_zip.2 ⟨g2.length_eq, fun {a c} hac => ?_⟩
    have hh := (List.forall₂_iff_zip.1 g2).2 hac
    have := hh.length.trans (len c (List.of_mem_zip hac).2)
    exact ⟨this.ge, by rwa [List.take_of_length_le this.le]⟩
  rw [← through_eq, e4, words_val] at hs1
  refine spec_bind (digest_at_spec b _ (by simp; omega)) fun a1 ha1 => spec_bind (digest_at_spec b _ (by simp; omega)) fun a2 ha2 => ?_
  rw [key_clone, bind_tc_ok]
  refine spec_bind (sharing_made_spec a1 a2 _ _ _ hsh.1 hA) fun sg ⟨_, hsg⟩ => ?_
  refine spec_bind (committee_name_spec next k2 hA) fun a5 ha5 => spec_bind (receipt_statement_spec hA _ _) fun a4 ha4 => ?_
  refine spec_bind (identity_sign_spec me _ a4 hedge hA) fun rc hrc => spec_bind (committee_name_spec next k2 hA) fun a3 ha3 => ?_
  step as ⟨z, hz⟩
  rw [ha1, ha2] at hsg
  rw [stored_bytes, identity_sign_eq, ha4, ha5, hsg.2] at hrc
  refine ⟨.ok (⟨Party.made O ((bytes b.val).take 64) (Party.cut (bytes b.val) 64 64) s.rho s.t, (committee next).name O, j.val, m.wide,
    fun i => (Party.through ((gl.take (m.who.f + 1)).map (·.1)) (gl.map (·.2)) 0 1280).getD i 0, bytes link.val⟩, bytes rc.val),
    by simp only [ReceivesBy, ge, hm, ht]; exact ⟨some gl, hd', by rw [hrc]; rfl⟩, ⟨hsg, ha3, rfl, hx.wide, ?_, by simp [hz]⟩, rfl⟩
  have lt1 : (Party.through ((gl.take (m.who.f + 1)).map (·.1)) (gl.map (·.2)) 0 1280).length = 5 * 256 := by simp [Party.through]
  change Holds s1.val (Party.through _ _ 0 1280) at hs1
  have hh := holds_iff.1 hs1
  rw [lt1] at hh
  exact holds_ofFn.2 (hh.congr fun i hi => by simp only [Gyre.Circuit.nth, dif_pos hi])
@[step] theorem newcomer_receive_spec (hW : Words64) (hA : Answers O) (me : task.Identity) (x : task.Task) (m : Party.Task)
    (hx : TaskIs x m) (j : U32) (link : Array U8 64#usize) (held : Option task.Share) (h : Option Party.Share)
    (hh : Option.Rel ShareIs held h) (b : Slice U8) (hedge : Array U8 64#usize) :
    newcomer.take_gifts me x j link held b hedge ⦃ r => ∃ out,
      Party.Receives O (identity me (bytes hedge.val)) m j.val (bytes link.val) h (bytes b.val) out ∧ Received r out ⦄ :=
  newcomer_receive_by (D := (Party.Decodes · 1280)) (fun ps vs f len l h1 h2 h3 h4 h5 h6 e =>
    spec_mono (decode_spec ps vs f len l h1 h2 h3 h4 h5 h6 (by omega)) fun _ ⟨d, hd, hr⟩ => ⟨d, ⟨e ▸ hd, e ▸ hd⟩, hr⟩)
    hW hA me x m hx j link held h hh b hedge
end Refine.Gyre
