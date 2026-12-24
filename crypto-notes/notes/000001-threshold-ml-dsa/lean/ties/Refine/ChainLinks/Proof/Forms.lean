import Refine.ChainLinks.Statement
import Refine.Handshake.Proof.Stock
/-! The calls of chain-handshake's forms, at each parameter set and on long messages. -/
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake

theorem framed_spec (ns m : Slice U8) (h1 : Short ns) (h2 : Short m) :
    forms.frame ns m ⦃ r => bytes r.val = framed (bytes ns.val) (bytes m.val) ⦄ := by
  unfold forms.frame Short framed at *
  have := usize_big
  refine spec_bind (frame_loop_spec _ _ (by simp; omega)) fun ⟨o, r⟩ ⟨h3, h4, h5⟩ => ?_
  simp at h3 h4 h5
  step*
  any_goals (simp only [*, List.length_append, List.length_singleton]; omega)
  rw [bytes_length, ← h5, r_post, out2_post, out1_post]
  simp only [bytes_append, bytes_cons, bytes_nil]
  congr 4
  exact Fin.ext (by simp [i_post])

theorem name_spec (k : Slice U8) : hash.«name» k ⦃ r => bytes r.val = nameOf (bytes k.val) ⦄ :=
  spec_mono (name_hash used deterministic k) fun _ h => h.trans (List.Vector.toList_ofFn _)

variable {set : params.Set} {pk sk ns m s : Bytes}
theorem Valid.needs (h : Valid set pk ns m s) : pk.length = (par set).pkLen ∧ s.length = (par set).sigLen ∧
    (expandA (par set) Fips204.real used (pkDecode (par set) pk).1).isSome := by
  obtain ⟨mu, e⟩ : ∃ mu, verifyMu (par set) Fips204.real used pk mu s = some true :=
    ⟨_, by simpa [Fips204.verify, verifyInternal] using h.2⟩
  exact ⟨(Verifier.verifyMu_needs e).1, (Verifier.verifyMu_needs e).2.1, (Verifier.verifyMu_needs e).2.2.2⟩

theorem expand_forms (set : params.Set) (k : Slice U8) :
    forms.expand set k = if Filled (par set) (bytes k.val) then verify.PublicKey.expand set k else ok none := by
  obtain ⟨b, e, rfl⟩ := spec_imp_exists (filled_spec set k)
  simp only [forms.expand, e, bind_tc_ok, decide_eq_true_eq]

theorem verify_forms (key : verify.PublicKey) (hk : IsPublic key pk) (u : Filled (par key.set) pk) (ns m sig : Slice U8) (h1 : Short ns) (h2 : Short m) :
    forms.verify key ns m sig ⦃ r => r = true ↔ Valid key.set pk (bytes ns.val) (bytes m.val) (bytes sig.val) ⦄ := by
  unfold forms.verify
  simp only [lift, bind_tc_ok]
  refine spec_bind (framed_spec ns m h1 h2) fun f hf => ?_
  refine spec_mono (public_verify_spec key _ _ sig hk) fun b hb => ?_
  simpa only [deref_val, hf, empty_val, bytes_nil, Valid, u, true_and] using hb

theorem sign_forms (key : sign.SigningKey) (pub : verify.PublicKey) (hs : IsSigning key sk) (hp : IsPublic pub pk)
    (u : Filled (par pub.set) pk) (e : key.set = pub.set) (ns m : Slice U8) (h1 : Short ns) (h2 : Short m) :
    forms.sign key pub ns m ⦃ r => r.map (bytes ·.val) = released pub.set pk sk (bytes ns.val) (bytes m.val) ⦄ := by
  unfold forms.sign
  refine spec_bind (framed_spec ns m h1 h2) fun f hf => ?_
  have once : ∀ z : alloc.vec.Vec U8, z.val.length = (par pub.set).sigLen →
      key.sign (Array.to_slice (Std.Array.empty U8)) f.deref (Array.repeat 32#usize 0#u8) z.slice
        ⦃ r => signature pub.set sk (bytes ns.val) (bytes m.val) = if r.1 then some (bytes r.2.val) else none ⦄ := fun z lz => by
    refine spec_mono (signing_sign_spec key _ f.deref (Array.repeat 32#usize 0#u8) z.slice hs) fun ⟨made, s3⟩ w => ?_
    have z32 : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by decide
    have lz : z.slice.val.length = (par pub.set).sigLen := lz
    simp only [e, deref_val, hf, empty_val, bytes_nil, z32, lz, true_and] at w
    obtain ⟨w0, -, w⟩ := w
    cases made
    · simpa [signature] using w0
    · exact w rfl
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  step as ⟨n', hn'⟩
  step as ⟨z', hz'⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, core.hint.black_box]
  refine spec_bind (once z (by simp [hz, hn])) fun ⟨made, s3⟩ w1 => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (once z' (by simp [hz', hn'])) fun ⟨again, s7⟩ w2 => ?_
  simp only [Std.uncurry_apply_pair, forms.passes, lift, bind_tc_ok]
  refine spec_bind (public_verify_spec pub _ _ _ hp) fun b hb => ?_
  simp only [deref_val, vec_mk_val, hf, empty_val, bytes_nil] at hb w1 w2
  replace hb : b = true ↔ Valid pub.set pk (bytes ns.val) (bytes m.val) (bytes s3.val) := hb.trans (and_iff_right u).symm
  unfold released
  cases made
  · simp only [Bool.false_eq_true, if_false] at w1
    simp [forms.agreed, wipe_ok, w1]
  simp only [if_true] at w1
  cases again
  · simp [w1] at w2
  simp only [if_true, w1, Option.some.injEq] at w2
  have same : s3.val = s7.val := bytes_injective w2
  cases b
  · have : ¬ Valid pub.set pk (bytes ns.val) (bytes m.val) (bytes s3.val) := fun v => by simpa using hb.2 v
    simp [forms.agreed, wipe_ok, w1, this, Option.filter]
  simp only [forms.agreed, Bool.and_self, if_true]
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) (⟨s3⟩ : alloc.vec.Vec U8) () = .ok s3 from rfl,
    bind_tc_ok, slice_eq, bind_tc_ok]
  simp only [deref_val, vec_mk_val, same, decide_true, if_true, wipe_ok, bind_tc_ok, spec_ok]
  simp [w1, hb.1 rfl, Option.filter]

theorem named_forms (set : params.Set) (p ns m s : Slice U8) (h1 : Short ns) (h2 : Short m) :
    forms.verify_named set p ns m s ⦃ r => r = true ↔
      ValidNamed set (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) ⦄ := by
  unfold forms.verify_named ValidNamed
  step as ⟨n, hn⟩
  split
  · rename_i c
    have c : s.val.length < (par set).pkLen := by scalar_tac
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro _ v
    have := v.needs.1
    simp at this; omega
  step as ⟨k, hk⟩
  have ek : bytes k.val = (bytes s.val).take (par set).pkLen := by simp [hk, hn, List.slice, bytes_take]
  refine spec_bind (name_spec k) fun a ha => ?_
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    .ok a.to_slice from rfl, bind_tc_ok, slice_eq, bind_tc_ok, to_slice_val]
  have e : a.val = p.val ↔ nameOf ((bytes s.val).take (par set).pkLen) = bytes p.val := by
    rw [← ek, ← ha, bytes_inj]
  split
  · rename_i c
    step as ⟨t, ht⟩
    rw [ek] at ht
    split
    swap
    · rename_i u
      exact (spec_ok _).2 (iff_of_false nofun fun v => u (ht.trans (decide_eq_true v.2.1)))
    rename_i u
    have u : Filled (par set) ((bytes s.val).take (par set).pkLen) := of_decide_eq_true (ht.symm.trans u)
    simp only [lift, bind_tc_ok]
    refine spec_bind (framed_spec ns m h1 h2) fun f hf => ?_
    step as ⟨r, hr⟩
    refine spec_mono (verify_spec _ _ _ _ _) fun b hb => ?_
    simp only [hb, ek, deref_val, hf, empty_val, bytes_nil, hr, hn, bytes_drop, e.1 (by simpa using c), u, true_and, Valid]
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun y => absurd (e.2 y) (by simpa using c)

/-- Under the keys of a seed each signature verifies, so it is released. -/
theorem released_of_made {seed} (h : keyGen (par set) Fips204.real used seed = some (pk, sk)) (u : Filled (par set) pk) :
    released set pk sk ns m = signature set sk ns m := by
  have c := Fips204.correct (par set) (par_stock set) Fips204.real used pk sk
  obtain ⟨-, l2, hp⟩ := c.1 _ h
  unfold released
  cases e : signature set sk ns m with
  | none => rfl
  | some s =>
    have : Valid set pk ns m s := ⟨u, (c.2 l2 hp _ _ [] [] s).2.2.1 (Option.join_eq_some_iff.1 e)⟩
    simp [this]
theorem released_passes (h : s ∈ released set pk sk ns m) : pk.length = (par set).pkLen ∧ s.length = (par set).sigLen ∧
    ValidNamed set (nameOf pk) ns m (pk ++ s) := by
  have v : Valid set pk ns m s := by simpa using (Option.mem_filter_iff.1 h).2
  refine ⟨v.needs.1, v.needs.2.1, ?_⟩
  rw [ValidNamed, List.take_left' v.needs.1, List.drop_left' v.needs.1]
  exact ⟨rfl, v⟩

end Refine.ChainLinks
