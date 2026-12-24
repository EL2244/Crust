import Refine.Graupel.Statement.Stored
import Refine.Graupel.Proof.Hash
import Refine.Graupel.Proof.Keys
import Refine.Mldsa.Proof.Verify
/-! # Records at rest: the seal and shares -/
noncomputable section
namespace Refine.Graupel.Stored
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel Fips204.Keccak
open Hash Residues Refine.GraupelFhe

theorem e_new : wire.Parts.new = graupel_hash.wire.Parts.new := by with_unfolding_all rfl
theorem e_with : wire.Parts.with = graupel_hash.wire.Parts.with := by with_unfolding_all rfl
theorem e_part : wire.Parts.part = graupel_hash.wire.Parts.part := by with_unfolding_all rfl
theorem e_number : wire.Parts.number = graupel_hash.wire.Parts.number := by with_unfolding_all rfl
theorem e_sha3 : hash.sha3 = graupel_hash.hash.sha3 := by with_unfolding_all rfl
theorem e_kmac : hash.kmac = graupel_hash.hash.kmac := by with_unfolding_all rfl
theorem e_bytes : hash.bytes = graupel_hash.hash.bytes := by with_unfolding_all rfl
theorem e_two : hash.number = graupel_hash.hash.number := by with_unfolding_all rfl

theorem check_length (r : Bytes) : (check r).length = 32 := by simp [check, sha3]
theorem sealed_length (r : Bytes) : (sealed r).length = r.length + 32 := by rw [sealed, List.length_append, check_length]
theorem sealed_inj {r r' : Bytes} (h : sealed r = sealed r') : r = r' :=
  (List.append_inj' h (by rw [check_length, check_length])).1
theorem stored_spec (x : Slice U8) (hx : x.length ≤ 2 ^ 24) :
    hash.stored x ⦃ d => bytes d.val = sha3 64 (hashBytes ("graupel/stored", [bytes x.val])) ⦄ := by
  unfold hash.stored
  rw [e_new, e_with, e_sha3]
  step with new_spec as ⟨p0, h0⟩
  step with with_spec _ _ h0 (by simp) rfl (by simpa using hx) as ⟨p1, h1⟩
  exact sha3_spec _ _ "graupel/stored" h1 (by unfold hash.label.STORED; decide) (by decide)

theorem equal_spec (a b : Slice U8) : stored.equal a b ⦃ r => (r ↔ a.val = b.val) ⦄ := by
  unfold stored.equal
  dsimp only
  split
  · exact (spec_ok _).2 ⟨nofun, fun e => by have := congrArg List.length e; scalar_tac⟩
  have hl : a.val.length = b.val.length := by scalar_tac
  have run : stored.equal_loop ⟨0#usize, a.len⟩ a b 0#u8 ⦃ w => (w = 0#u8 ↔ a.val = b.val) ⦄ := by
    unfold stored.equal_loop
    refine index_loop _ (fun k w => w = 0#u8 ↔ ∀ j < k, a.val[j]! = b.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' w hi hn hw
      have h1 : k.val < a.val.length := by scalar_tac
      have h2 : k.val < b.val.length := by omega
      simp only [stored.equal_loop.body, hn, bind_tc_ok]
      step*
      refine ⟨_, rfl, ?_⟩
      have e : wrong1 = 0#u8 ↔ w = 0#u8 ∧ a.val[k.val]! = b.val[k.val]! := by
        simp only [UScalar.eq_equiv_bv_eq, wrong1_post1, i2_post1, i_post, i1_post]; simp [h1, h2]
      rw [e, hw]
      constructor
      · rintro ⟨p, q⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [p j hj, q]
      · exact fun p => ⟨fun j hj => p j (by omega), p _ (by omega)⟩
    · intro it it' w hn hw
      simp only [stored.equal_loop.body, hn, bind_tc_ok]
      refine ⟨_, rfl, hw.trans ⟨fun p => List.ext_getElem hl fun j h1 h2 => ?_, fun p j _ => by rw [p]⟩⟩
      simpa [h1, h2] using p j (by simpa using h1)
  step with run as ⟨w, hw⟩
  simp only [core.hint.black_box, ct.open, bind_tc_ok]
  exact (spec_ok _).2 (by simpa using hw)

theorem cut_eq {d : Std.Array U8 64#usize} {s : Slice U8} {r} (ed : bytes d.val = sha3 64 (hashBytes ("graupel/stored", [r])))
    (es : s.val = List.slice 0 32 d.to_slice.val) : bytes s.val = check r := by
  rw [es, check, ← ed, to_slice_val, ← bytes_take]; rfl
theorem seal_spec (r : Slice U8) (h : r.length ≤ 2 ^ 24) : stored.seal r ⦃ y => bytes y.val.val = sealed (bytes r.val) ⦄ := by
  have := usize_big
  unfold stored.seal stored.CHECKSUM
  step as ⟨n, en⟩
  have z : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl
  have z' : (alloc.vec.Vec.with_capacity U8 n).length = 0 := rfl
  simp only [zz_new, zz_mut, bind_tc_ok]
  step as ⟨v, ev⟩
  have lv : v.length = r.length := by rw [alloc.vec.Vec.length, ev, z]; simp
  step with stored_spec r h as ⟨d, ed⟩
  step as ⟨s, es, ls⟩
  step as ⟨w, ew⟩
  rw [ew, ev, z, bytes_append, cut_eq ed es]; rfl
theorem open_spec (x : Slice U8) (h : x.length ≤ 2 ^ 24) : stored.open x ⦃ out => match out with
    | .Ok r => sealed (bytes r.val) = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ r, sealed r ≠ bytes x.val ⦄ := by
  unfold stored.open stored.CHECKSUM
  dsimp only
  split
  · refine (spec_ok _).2 ⟨rfl, fun r e => ?_⟩
    have := congrArg List.length e
    rw [sealed_length, bytes_length] at this
    scalar_tac
  step as ⟨n, en⟩
  step as ⟨r, t, lr, lt, er, et⟩
  step with stored_spec r (by scalar_tac) as ⟨d, ed⟩
  step as ⟨s, es, ls⟩
  step with equal_spec as ⟨b, hb⟩
  have whole : bytes x.val = bytes r.val ++ bytes t.val := by rw [er, et, ← bytes_append, List.take_append_drop]
  split
  · exact (spec_ok _).2 (by rw [whole, hb.1 ‹_›, cut_eq ed es]; rfl)
  · refine (spec_ok _).2 ⟨rfl, fun r' e => ‹¬ _› (hb.2 (bytes_injective ?_))⟩
    obtain ⟨p, q⟩ := List.append_inj' (e.trans whole) (by rw [check_length, bytes_length]; scalar_tac)
    rw [cut_eq ed es, ← q, p]
theorem seals : Seals := ⟨equal_spec, seal_spec, open_spec⟩

theorem share_short {k : key.KeyShare} (h : ShareOk k) : (shareBytes k).length ≤ 2 ^ 19 := by
  have := (Keys.shareBytes_parts h (bytes_unbytes _).symm).2.2.1
  have := h.1.2.2
  rw [unbytes_length] at *
  omega
theorem unseal_spec : Loads stored.KeyShare.unseal fun _ => True := fun x h => by
  unfold stored.KeyShare.unseal
  refine spec_bind (open_spec x h) ?_
  rintro (r | e) out <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq]
  · refine spec_mono (Keys.share_decode_spec r) ?_
    rintro (k | e) o
    · exact ⟨o.1, o.2.1, trivial, o.2.2 ▸ out⟩
    · exact ⟨o.1, fun k a b _ c => o.2 k a b (sealed_inj (c.trans out.symm))⟩
  · exact (spec_ok _).2 ⟨out.1, fun k _ _ _ => out.2 _⟩
theorem dealt_of_bytes {k k' : key.KeyShare} (ok : ShareOk k) (ok' : ShareOk k') (h : shareBytes k = shareBytes k') (d : Dealt k) :
    Dealt k' := by
  obtain ⟨g, -, -, -, a, -, b⟩ := Keys.fields_of_bytes ok ok' h
  simp only [groupBytes] at g
  obtain ⟨g, t⟩ := List.append_inj' g (by simp)
  rw [List.append_assoc, List.append_assoc] at g
  obtain ⟨u, -⟩ := List.append_inj g (by simp)
  refine ⟨Std.Array.ext _ _ ?_, a ▸ d.2.1, b ▸ d.2.2⟩
  rw [← bytes_injective u, ← bytes_injective t, d.1]
theorem unseal_dealt_spec : Loads stored.KeyShare.unseal_dealt Dealt := fun x h => by
  unfold stored.KeyShare.unseal_dealt
  refine spec_bind (unseal_spec x h) ?_
  rintro (k | e) out <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, residual_eq, array_eq]
  swap
  · exact (spec_ok _).2 ⟨out.1, fun k a b _ => out.2 k a b trivial⟩
  have zero : k.origin = Array.repeat 64#usize 0#u8 ↔ AllZero k.origin.val := by
    refine ⟨fun e y m => ?_, fun z => Std.Array.ext _ _ ((List.eq_replicate_iff.2 ⟨k.origin.property, fun y m =>
      (UScalar.eq_of_val_eq (z y m) : y = 0#u8)⟩).trans (Array.repeat_val ..).symm)⟩
    rw [e, Array.repeat_val] at m; rw [(List.mem_replicate.1 m).2]; rfl
  have no (n : ¬ Dealt k) : (Abort.Malformed = .Malformed) ∧ ∀ k', ShareOk k' → Unerased k' → Dealt k' → sealed (shareBytes k') ≠ bytes x.val :=
    ⟨rfl, fun k' a _ d e => n (dealt_of_bytes a out.1 (sealed_inj (e.trans out.2.2.2.symm)) d)⟩
  by_cases c1 : k.group.handle = k.group.table
  · by_cases c2 : k.order = 0#u64
    · by_cases c3 : k.origin = Array.repeat 64#usize 0#u8
      · simp only [c1, c2, c3, decide_true, if_true, bind_tc_ok]
        exact (spec_ok _).2 ⟨out.1, out.2.1, ⟨c1, by rw [c2]; rfl, zero.1 c3⟩, out.2.2.2⟩
      · simp only [c1, c2, c3, decide_true, decide_false, if_true, bind_tc_ok, Bool.false_eq_true, if_false]
        exact (spec_ok _).2 (no fun d => c3 (zero.2 d.2.2))
    · simp only [c1, c2, decide_true, if_true, if_false, bind_tc_ok, Bool.false_eq_true]
      exact (spec_ok _).2 (no fun d => c2 (UScalar.eq_of_val_eq d.2.1))
  · simp only [c1, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 (no fun d => c1 d.1)
theorem shares : Shares := by
  refine ⟨fun k ok => ?_, unseal_spec, unseal_dealt_spec⟩
  unfold stored.KeyShare.sealed
  step with Keys.share_encode_spec k ok as ⟨z, ez⟩
  simp only [zz_get, bind_tc_ok]
  have := share_short ok
  refine spec_mono (seal_spec _ (by rw [Slice.length, deref_val, ← bytes_length, ez]; omega)) fun y hy => by rw [hy, deref_val, ez]

theorem damage : Damage := fun r x y h e => by
  have o : sealed (bytes y.val) = bytes x.val := by
    have := open_spec x h
    rwa [e, spec_ok] at this
  refine ⟨fun r' q => List.append_inj' (o.trans q) (by rw [check_length, check_length]) |>.imp id fun c => ?_, fun m hm q => ?_⟩
  · have p := (List.append_inj' (o.trans q) (by rw [check_length, check_length])).1
    rwa [← p]
  have l : (bytes y.val).length = r.length := by
    have := congrArg List.length (o.trans q)
    rw [sealed_length, List.length_append, List.length_take, List.length_replicate, sealed_length] at this
    rw [sealed_length] at hm
    omega
  rw [sealed_length] at hm q
  by_cases c : m ≤ 32
  · left
    have := congrArg (List.take r.length) (o.trans q)
    rw [sealed, List.take_left' l, List.take_append_of_le_length (by rw [List.length_take, sealed_length]; omega), List.take_take,
      min_eq_left (by omega), sealed, List.take_left' rfl] at this
    rw [← o, this]
  · right
    have := congrArg (List.drop r.length) (o.trans q)
    rw [sealed, List.drop_left' l, List.drop_append, List.drop_of_length_le (by rw [List.length_take]; omega), List.length_take,
      sealed_length, List.drop_replicate, List.nil_append] at this
    rw [this]; congr 1; omega
end Refine.Graupel.Stored
