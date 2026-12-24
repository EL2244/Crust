import Sylvanite.Spec.Code.ApiDefs
import Sylvanite.Proof.Impl.ProtoMain
import Sylvanite.Proof.Impl.Erase
import Sylvanite.Proof.Impl.Transcript
/-! The parts of the API that do not depend on the suite. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

theorem widen_eq (e) : api.widen e = .ok (err e) := by cases e <;> rfl

theorem gather_spec (a b : Str) (x₀ : U8) (hl : a.length = b.length) :
    api.gather a b x₀ ⦃ x => x = 0#u8 ↔ x₀ = 0#u8 ∧ a = b ⦄ := by
  unfold api.gather api.gather_loop
  apply loop.spec_decr_nat (fun (p : U8 × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ (p.1 = 0#u8 ↔ x₀ = 0#u8 ∧ a.val.take p.2.val = b.val.take p.2.val))
  · rintro ⟨x, i⟩ ⟨h1, h2⟩
    unfold api.gather_loop.body
    dsimp only at *
    split
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw, hw'⟩
      step as ⟨y, hy, hy'⟩
      step as ⟨z, hz⟩
      step as ⟨j, hj⟩
      have hi : i.val < a.val.length := by scalar_tac
      have hi' : i.val < b.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi', hz]
      have e : y = 0#u8 ↔ x = 0#u8 ∧ u = v := by
        simp only [U8.eq_equiv_bv_eq, hy', hw']
        simp [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
      rw [e, h2, hu, hv]
      constructor
      · rintro ⟨⟨o, p⟩, q⟩; rw [p, q]; exact ⟨o, rfl⟩
      · rintro ⟨o, p⟩
        have := List.append_inj p (by simp; omega)
        exact ⟨⟨o, this.1⟩, by simpa using this.2⟩
    · have : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this, List.take_length, show a.val.length = b.val.length from hl, List.take_length, Slice.eq_iff]
  · simp

theorem same_bytes_spec (a b : Str) : api.same_bytes a b ⦃ r => r = true ↔ a = b ⦄ := by
  unfold api.same_bytes
  dsimp only
  split
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro rfl; simp at h
  · step with gather_spec a b _ (by scalar_tac) as ⟨x, hx⟩
    step as ⟨r, hr⟩
    simp [hr, hx]

theorem gather_words_spec (a b : Slice U64) (hl : a.length = b.length) :
    api.gather_words a b ⦃ x => x = 0#u64 ↔ a = b ⦄ := by
  unfold api.gather_words api.gather_words_loop
  apply loop.spec_decr_nat (fun (p : U64 × Usize) => a.length - p.2.val)
    (fun p => p.2.val ≤ a.length ∧ (p.1 = 0#u64 ↔ a.val.take p.2.val = b.val.take p.2.val))
  · rintro ⟨x, i⟩ ⟨h1, h2⟩
    unfold api.gather_words_loop.body
    dsimp only at *
    split
    · step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw, hw'⟩
      step as ⟨y, hy, hy'⟩
      step as ⟨z, hz⟩
      step as ⟨j, hj⟩
      have hi : i.val < a.val.length := by scalar_tac
      have hi' : i.val < b.val.length := by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hj, List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi', hz]
      have e : y = 0#u64 ↔ x = 0#u64 ∧ u = v := by
        simp only [U64.eq_equiv_bv_eq, hy', hw']
        simp [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
      rw [e, h2, hu, hv]
      constructor
      · rintro ⟨p, q⟩; rw [p, q]
      · intro p
        have := List.append_inj' p rfl
        exact ⟨this.1, List.singleton_inj.1 this.2⟩
    · have : i.val = a.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [h2, this, List.take_length, show a.val.length = b.val.length from hl, List.take_length, Slice.eq_iff]
  · simp

theorem damaged_spec (s : api.Server) : api.Server.damaged s ⦃ b => b = true ↔ Damaged s ⦄ := by
  unfold api.Server.damaged Damaged
  split; swap
  · rename_i h; simp [h]
  rename_i c
  dsimp only
  split
  · rename_i h
    simp only [WP.spec_ok, true_iff]
    refine ⟨c, fun e => ?_⟩
    rw [e] at h; simp at h
  · step with gather_words_spec s.key.st.deref s.second.deref (by simp only [Slice.length, deref_val]; scalar_tac) as ⟨x, hx⟩
    step as ⟨r, hr⟩
    rw [Slice.eq_iff, deref_val, deref_val, ← alloc.vec.Vec.eq_iff] at hx
    simp [hr, hx, c]

open Classical in
theorem damaged_eq (s : api.Server) : api.Server.damaged s = .ok (decide (Damaged s)) := by
  obtain ⟨r, e, h⟩ := WP.spec_imp_exists (damaged_spec s)
  rw [e]; congr 1; rw [Bool.eq_iff_iff, h, decide_eq_true_iff]

theorem IsServer.whole {cx srv} (h : IsServer cx srv) : ¬ Damaged srv := by
  obtain ⟨_, _, _, -, rfl⟩ := h; exact fun h => h.2 rfl

theorem bytesV_inj {a b : List U8} (h : bytesV a = bytesV b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => U8.bv_eq_imp_eq _ _ e) h

theorem digestBytes_inj {a b : Words} (h : digestBytes a = digestBytes b) : a = b :=
  digestV_inj (List.ofFn_injective (Hash.bytes_injective h))

theorem from_bytes_spec (b : DigestArr) : transcript.digest_from_bytes b ⦃ d => Same b d ⦄ :=
  WP.spec_mono (Transcript.digest_from_bytes_spec b) fun _ h => h.symm

theorem to_bytes_spec (d : Words) : transcript.digest_to_bytes d ⦃ b => Same b d ⦄ :=
  Transcript.digest_to_bytes_spec d

theorem Same.left {b b' d} (h : Same b d) (h' : Same b' d) : b = b' :=
  Aeneas.Std.Array.ext _ _ (bytesV_inj (h.trans h'.symm))

theorem Same.right {b d d'} (h : Same b d) (h' : Same b d') : d = d' :=
  digestBytes_inj (h.symm.trans h')

theorem from_bytes_eq {b d} (h : Same b d) : transcript.digest_from_bytes b = .ok d := by
  obtain ⟨d', e, h'⟩ := WP.spec_imp_exists (from_bytes_spec b)
  rw [e, h'.right h]

/-- `Same` is the graph of a bijection, so uniform bytes give a uniform digest. -/
theorem same_iff : ∃ e : DigestArr ≃ Words, ∀ b d, Same b d ↔ e b = d := by
  choose f _ hf using fun b => WP.spec_imp_exists (from_bytes_spec b)
  choose g _ hg using fun d => WP.spec_imp_exists (to_bytes_spec d)
  exact ⟨⟨f, g, fun b => (hg _).left (hf b), fun d => (hf _).right (hg d)⟩,
    fun b d => ⟨fun h => (hf b).right h, fun h => h ▸ hf b⟩⟩

/-! ### References and outputs -/

theorem ref_len : params.REF_LEN = num(digestBytes + 1)#usize := by unfold params.REF_LEN; rfl

theorem make_ref_spec (id kid) : api.make_ref id kid ⦃ r => IsRef r id kid ⦄ := by
  unfold api.make_ref
  rw [ref_len]
  step as ⟨s, back, h1, h2, h3⟩
  step with to_bytes_spec as ⟨a, ha⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have la : a.val.length = num(digestBytes) := by simp
  rw [IsRef, h3, hs2, hs1, ← ha]
  simp [List.setSlice!, bytesV, la, List.take_of_length_le la.le]

theorem IsRef.unique {r r' id kid} (h : IsRef r id kid) (h' : IsRef r' id kid) : r = r' :=
  Aeneas.Std.Array.ext _ _ (bytesV_inj (h.trans h'.symm))

theorem IsRef.inj {r id id' kid kid'} (h : IsRef r id kid) (h' : IsRef r id' kid') :
    id = id' ∧ kid = kid' :=
  have := List.cons.inj (h.symm.trans h')
  ⟨U8.bv_eq_imp_eq _ _ this.1, digestBytes_inj this.2⟩

theorem to_outputs_spec (d : Slice Words) :
    api.to_outputs d ⦃ bs => List.Forall₂ Same bs.val d.val ⦄ := by
  unfold api.to_outputs api.to_outputs_loop
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec DigestArr × Usize) => d.length - p.2.val)
    (fun p => p.2.val ≤ d.length ∧ List.Forall₂ Same p.1.val (d.val.take p.2.val))
  · rintro ⟨o, i⟩ ⟨h1, h2⟩
    unfold api.to_outputs_loop.body
    dsimp only at *
    split
    · have hi : i.val < d.val.length := by scalar_tac
      have hl := h2.length_eq
      have := d.property
      step as ⟨a, ha⟩
      step with to_bytes_spec as ⟨b, hb⟩
      step as ⟨o1, ho1⟩
      step as ⟨j, hj⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, hj, List.take_succ_eq_append_getElem hi]
      exact List.rel_append h2 (.cons (ha ▸ hb) .nil)
    · simp only [WP.spec_ok]
      rwa [List.take_of_length_le (by scalar_tac)] at h2
  · simp [alloc.vec.Vec.with_capacity]

theorem parse_ref_spec (b : Str) : api.parse_ref b ⦃ r => match r with
    | .Ok x => x.val = b.val
    | .Err e => b.length ≠ num(digestBytes + 1) ∧ e = .Deserialize ⦄ := by
  unfold api.parse_ref
  rw [ref_len]
  dsimp only
  split
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩
  · step as ⟨s, back, h1, h2⟩
    step as ⟨s1, hs1⟩
    rw [h2, hs1, Array.from_slice_val _ _ (by scalar_tac)]

theorem take_digest (b : Block) : (Hash.bytes (List.ofFn b)).take num(digestBytes) = encD (Hash.digest b) := by
  rw [show List.ofFn b = List.ofFn (Hash.digest b) ++ (List.ofFn b).drop num(digestWords) by
    simp [List.ofFn_succ, Hash.digest], Hash.bytes_append, List.take_left' (by simp)]
  rfl

theorem derive_seed_spec (id master label) : api.derive_seed id master label ⦃ r => match r with
    | .Ok seed => num(digestBytes) ≤ master.length ∧ bytesV seed.val = encD (Hash.digest (hashFn
        ("Sylvanite-v1-DeriveKey".toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0, id.bv] ++
          Hash.bytes [BitVec.ofNat 64 master.length] ++ bytesV master.val ++ bytesV label.val)))
    | .Err e => master.length < num(digestBytes) ∧ e = .InvalidInput ⦄ := by
  unfold api.derive_seed params.DIGEST_BYTES
  dsimp only
  split
  · simp only [WP.spec_ok]; exact ⟨by scalar_tac, trivial⟩
  · step with Hashing.new_spec as ⟨h, hh⟩
    step as ⟨s, hs⟩
    step with Hashing.absorb_spec _ _ _ hh as ⟨h1, hh1⟩
    step as ⟨s1, hs1⟩
    step with Hashing.absorb_spec _ _ _ hh1 as ⟨h2, hh2⟩
    step as ⟨i2, hi2⟩
    step with Hashing.absorb_word_spec _ _ _ hh2 as ⟨h3, hh3⟩
    step with Hashing.absorb_spec _ _ _ hh3 as ⟨h4, hh4⟩
    step with Hashing.absorb_spec _ _ _ hh4 as ⟨h5, hh5⟩
    step with Hashing.finish_spec _ _ hh5 as ⟨sr, hsr⟩
    step as ⟨s2, back, hs2, hb⟩
    have l2 : s2.length = num(digestBytes) := by simp [Slice.length, hs2]
    step with Hashing.squeeze_spec _ _ _ s2 hsr (by omega) as ⟨r, s3, h6, h7⟩
    have l3 : s3.val.length = num(digestBytes) := by
      have := congrArg List.length h7
      simpa [l2, bytesV] using this
    have e : i2.bv = BitVec.ofNat 64 master.length := by
      apply BitVec.eq_of_toNat_eq
      have : master.length < 2 ^ 64 := by
        have := master.property; have := Usize.cMax_bound; have := Usize.bounds_eq; scalar_tac
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, hi2]
      show (UScalar.cast .U64 master.len).val = _
      simp
    have d : bytesV s.val ++ bytesV s1.val =
        "Sylvanite-v1-DeriveKey".toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0, id.bv] := by
      rw [hs, hs1]; unfold api.DERIVE; rfl
    refine ⟨by scalar_tac, ?_⟩
    rw [hb, Array.from_slice_val _ _ l3, h7, l2, List.nil_append, d, e]
    rw [List.drop_zero, take_digest]
    simp [hashFn, Hash.bytes]

/-! ### Sessions -/

theorem erase_session (s) : api.Session.erase s = .ok (erased s) := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists (erase_strings_spec s.st.inputs.slice)
  obtain ⟨b, eb, lb, hb⟩ := WP.spec_imp_exists (erase_words32_spec s.st.src.slice)
  obtain ⟨c, ec, lc, hc⟩ := WP.spec_imp_exists (erase_elements_spec s.st.blind.slice)
  have : (⟨a⟩ : alloc.vec.Vec _) = each (each fun _ => 0#u8) s.st.inputs :=
    alloc.vec.Vec.ext _ _ (by rw [each, alloc.vec.Vec.from_val]; exact ha)
  simp [api.Session.erase, lift, alloc.vec.Vec.deref_mut, erased, ea, eb, ec, this,
    filled_of lb hb, filled_elements lc hc]

theorem erase_server (s) : api.Server.erase s = .ok (erasedServer s) := by
  obtain ⟨a, ea, la, ha⟩ := WP.spec_imp_exists (erase_words_spec s.key.st.slice)
  obtain ⟨b, eb, lb, hb⟩ := WP.spec_imp_exists (erase_words_spec s.second.slice)
  obtain ⟨c, ec, lc, hc⟩ := WP.spec_imp_exists (erase_elements_spec s.key.ek.k.slice)
  obtain ⟨d, ed, ld, hd⟩ := WP.spec_imp_exists (erase_bytes_spec s.sk.slice)
  simp [api.Server.erase, lift, alloc.vec.Vec.deref_mut, erasedServer, erasedEk, ea, eb, ec, ed,
    filled_of la ha, filled_of lb hb, filled_elements lc hc, filled_of ld hd]

theorem erase_evaluator (s) : api.Evaluator.erase s = .ok { s with ek := erasedEk s.ek } := by
  obtain ⟨c, ec, lc, hc⟩ := WP.spec_imp_exists (erase_elements_spec s.ek.k.slice)
  simp [api.Evaluator.erase, lift, alloc.vec.Vec.deref_mut, erasedEk, ec, filled_elements lc hc]

theorem spent (k : api.PublicKey) (s : api.Session) (resp) (h : s.used = true ∨ s.id ≠ k.cx.s.id) :
    api.PublicKey.finalize k s resp = .ok (.Err .Verify, erased s) := by
  unfold api.PublicKey.finalize
  by_cases u : s.used = true
  · simp [u, erase_session, erased]
  · simp [u, h.resolve_left u, erase_session, erased]

theorem finalize_fresh (k : api.PublicKey) (st resp r) : client.finalize k.cx st resp = .ok r →
    ∃ r', api.PublicKey.finalize k ⟨k.cx.s.id, false, st⟩ resp =
        .ok (r', erased ⟨k.cx.s.id, false, st⟩) ∧
      match r with
      | .Ok ds => ∃ bs, r' = .Ok bs ∧ List.Forall₂ Same bs.val ds.val
      | .Err e => r' = .Err (err e) := by
  intro e
  unfold api.PublicKey.finalize api.PublicKey.outputs
  cases r with
  | Err e' => exact ⟨_, by simp [e, widen_eq, erase_session], rfl⟩
  | Ok ds =>
    obtain ⟨bs, e1, h1⟩ := WP.spec_imp_exists (to_outputs_spec ds.deref)
    obtain ⟨z, e2, -⟩ := WP.spec_imp_exists (erase_digests_spec ds.slice)
    exact ⟨_, by simp [e, e1, e2, lift, alloc.vec.Vec.deref_mut, erase_session], bs, rfl,
      by rwa [deref_val] at h1⟩

theorem spends (k : api.PublicKey) (s : api.Session) (resp o)
    (h : api.PublicKey.finalize k s resp = .ok o) : o.2 = erased s := by
  by_cases c : s.used = true ∨ s.id ≠ k.cx.s.id
  · cases Result.ok_injective ((spent k s resp c).symm.trans h); rfl
  · obtain ⟨i, u, st⟩ := s
    simp only [not_or, not_not, Bool.not_eq_true] at c
    obtain ⟨rfl, rfl⟩ := c
    cases e : client.finalize k.cx st resp with
    | ret r =>
      obtain ⟨r', e', -⟩ := finalize_fresh k st resp r e
      cases Result.ok_injective (e'.symm.trans h); rfl
    | vis a b => unfold api.PublicKey.finalize api.PublicKey.outputs at h; simp [e] at h
    | div => unfold api.PublicKey.finalize api.PublicKey.outputs at h; simp [e] at h

theorem finalize_one_eq (k s resp r s') : api.PublicKey.finalize k s resp = .ok (r, s') →
    api.PublicKey.finalize_one k s resp = .ok (match r with
      | .Ok bs => bs.val.head?.elim (.Err .Verify) .Ok
      | .Err e => .Err e, s') := by
  intro e
  unfold api.PublicKey.finalize_one
  cases r with
  | Err e' => simp [e]
  | Ok bs =>
    obtain ⟨z, e2, -⟩ := WP.spec_imp_exists (erase_outputs_spec bs.slice)
    by_cases l : bs.len = 0#usize
    · have : bs.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
      simp [e, this]
    · obtain ⟨x, e1, hx⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_usize_spec bs 0#usize (by scalar_tac))
      have : bs.val.head? = some x := by
        rw [List.head?_eq_getElem?, hx]; exact List.getElem?_eq_getElem _
      simp [e, l, e1, e2, this, lift, alloc.vec.Vec.deref_mut]

theorem suite_none {id : U8} (h : id.val < 2 ∨ 5 < id.val) : suites.suite id = .ok none := by
  unfold suites.suite
  split <;> first | rfl | exact absurd h (by decide)

theorem api_common : Common where
  same := same_iff
  sameBytes := same_bytes_spec
  parseRef := parse_ref_spec
  deriveSeed := derive_seed_spec
  spends := spends
  spent := spent
  finalizeOne := finalize_one_eq
  eraseSession := erase_session
  eraseServer := erase_server
  eraseEvaluator := erase_evaluator
  unknown id h := by
    have e := suite_none h
    have a : ∀ pk, api.PublicKey.validate_any id pk = bad .InvalidKey := fun pk => by
      simp [api.PublicKey.validate_any, api.context_for_key, e, bad]
    refine ⟨a, fun pk r => ?_, ?_⟩
    · obtain ⟨x, e1, -⟩ := WP.spec_imp_exists (Array.index_usize_spec r 0#usize (by simp))
      unfold api.PublicKey.validate
      simp [e1, a, bad]
    · simp [api.PublicKey.shorten, api.PublicKey.from_short, api.Server.generate, api.Server.from_seed,
        api.generate, api.Server.load, api.Evaluator.load, api.context, api.context_for_key, e, bad,
        sylvanite_ct.hide_ref, api.from_pair, api.twice]

end Sylvanite.Impl.Api
