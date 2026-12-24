import Refine.Handshake.Proof.Steps
import Refine.Mldsa.Proof.Claim
import Refine.Mldsa.Proof.Listed
import Channels.Main
import Consensus.Proof.Keys
/-! The ML-DSA-65 identity. -/
namespace Refine.Handshake
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels chain_handshake Fips204 Refine.Mldsa

theorem frame_loop_spec (out : alloc.vec.Vec U8) (n : Usize) (h : out.val.length + n.val < Usize.max) :
    forms.frame_loop out n ⦃ r => r.2.val < 128 ∧ r.1.val.length ≤ out.val.length + n.val ∧
      bytes r.1.val ++ [.ofNat 256 r.2.val] = bytes out.val ++ varint n.val ⦄ := by
  unfold forms.frame_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U8 × Usize => x.2.val) (fun x : alloc.vec.Vec U8 × Usize =>
    x.1.val.length + x.2.val ≤ out.val.length + n.val ∧
    bytes x.1.val ++ varint x.2.val = bytes out.val ++ varint n.val) _ _ (out, n) ?_ ⟨le_rfl, rfl⟩
  rintro ⟨o, r⟩ ⟨h1, h2⟩
  simp only [forms.frame_loop.body] at h1 h2 ⊢
  split
  · rename_i c
    have c : 128 ≤ r.val := by scalar_tac
    step*
    refine ⟨by simp only [*, List.length_append, List.length_singleton]; omega, ?_, by omega⟩
    rw [← h2, varint.eq_def r.val, if_neg (by omega)]
    simp only [*, bytes_append, List.append_assoc, List.singleton_append, bytes_cons, bytes_nil]
    congr 2
    exact Fin.ext (by simp [*])
  · rename_i c
    have c : r.val < 128 := by scalar_tac
    simp only [spec_ok]
    exact ⟨c, by omega, by rw [← h2, varint, if_pos c]⟩
@[step] theorem frame_spec (ns m : Slice U8) (h1 : ns.val.length ≤ 2 ^ 18) (h2 : m.val.length ≤ 2 ^ 18) :
    forms.frame ns m ⦃ r => bytes r.val = varint ns.val.length ++ bytes ns.val ++ bytes m.val ⦄ := by
  unfold forms.frame
  have := usize_big
  refine spec_bind (frame_loop_spec _ _ (by simp; omega)) fun ⟨o, r⟩ ⟨h3, h4, h5⟩ => ?_
  simp at h3 h4 h5
  step*
  any_goals (simp only [*, List.length_append, List.length_singleton]; omega)
  rw [← h5, r_post, out2_post, out1_post]
  simp only [bytes_append, bytes_cons, bytes_nil]
  congr 4
  exact Fin.ext (by simp [i_post])

theorem empty_val : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
theorem signed_frame (sk ns m : Bytes) : signed sk (frame ns m) =
    (Fips204.sign ml65 Fips204.real used sk (varint ns.length ++ ns ++ m) [] (List.replicate 32 0)).join := by
  simp [signed, frame]
theorem verifies_iff (P : Channels.Parts) (d : Bool) (peer ns m s : Bytes) : Channels.Verifies (setting P d) peer (frame ns m) s ↔
    Channels.«name» (setting P d) (keyOf (setting P d) peer s) = peer ∧ Filled ml65 (keyOf (setting P d) peer s) ∧ Fips204.verify ml65 Fips204.real used
      (keyOf (setting P d) peer s) (varint ns.length ++ ns ++ m) (bare (setting P d) s) [] = some (some true) := by
  simp [Channels.Verifies, setting, screened, Consensus.standard, frame]

theorem wipe_ok (a : alloc.vec.Vec U8) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a =
      ok (alloc.vec.Vec.new U8) := by
  obtain ⟨m, hm⟩ := each_ok a.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

theorem sign_checked {me : forms.Stock} {d pk sk} (h : IsStock me d pk sk) (ns m : Slice U8) (h1 : ns.val.length ≤ 2 ^ 18)
    (h2 : m.val.length ≤ 2 ^ 18) {sig : Bytes} (e : signed sk (frame (bytes ns.val) (bytes m.val)) = some sig) :
    forms.sign me.key me.expanded ns m ⦃ r => ∃ v, r = some v ∧ bytes v.val = sig ∧ v.val.length = 3309 ⦄ := by
  unfold forms.sign
  obtain ⟨seed, hk⟩ := h.made
  have c := Fips204.correct ml65 (.inr (.inl rfl)) Fips204.real used pk sk
  obtain ⟨-, l2, hp⟩ := c.1 _ hk
  rw [signed_frame, bytes_length] at e
  have ok := (c.2 l2 hp _ _ [] [] sig).2.2.1 (Option.join_eq_some_iff.1 e)
  step as ⟨f, hf⟩
  have once : ∀ z : alloc.vec.Vec U8, z.val.length = (par me.expanded.set).sigLen →
      me.key.sign (Array.to_slice (Std.Array.empty U8)) f.deref (Array.repeat 32#usize 0#u8) z.slice
        ⦃ r => r.1 = true ∧ bytes r.2.val = sig ⦄ := fun z lz => by
    refine spec_mono ((claim_holds.2.2.2.2.1 me.key sk h.signing _ f.deref (Array.repeat _ 0#u8) (Array.repeat _ 0#u8)
      (Array.repeat 32#usize 0#u8) z.slice).1) fun ⟨made, s3⟩ w => ?_
    have z32 : bytes (Array.repeat 32#usize 0#u8).val = List.replicate 32 0 := by decide
    have lz : z.slice.val.length = ml65.sigLen := by rw [show z.slice.val = z.val from rfl, lz, h.set']; rfl
    simp only [h.set, par, deref_val, hf, empty_val, bytes_nil, z32, e, lz] at w
    obtain ⟨w0, -, w⟩ := w
    obtain rfl : made = true := w0.2 ⟨trivial, rfl⟩
    exact ⟨rfl, (Option.some.inj (w rfl)).symm⟩
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  step as ⟨n', hn'⟩
  step as ⟨z', hz'⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, core.hint.black_box]
  refine spec_bind (once z (by simp [hz, hn])) fun ⟨made, s3⟩ ⟨w1, w2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (once z' (by simp [hz', hn'])) fun ⟨again, s7⟩ ⟨w3, w4⟩ => ?_
  simp only [Std.uncurry_apply_pair, forms.passes, lift, bind_tc_ok]
  refine spec_bind ((claim_holds.2.2.2.2.2.1 me.expanded pk h.expanded).1 _ _ _) fun b hb => ?_
  simp only at w1 w2 w3 w4
  simp only [h.set', par, deref_val, vec_mk_val, hf, w2, empty_val, bytes_nil, ok, iff_true] at hb
  have same : s3.val = s7.val := bytes_injective (w2.trans w4.symm)
  simp only [forms.agreed, w1, w3, hb, Bool.and_self, if_true]
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) (⟨s3⟩ : alloc.vec.Vec U8) () = .ok s3 from rfl,
    bind_tc_ok, slice_eq, bind_tc_ok]
  simp only [deref_val, vec_mk_val, same, decide_true, if_true, wipe_ok, bind_tc_ok, spec_ok]
  exact ⟨_, rfl, w2, by rw [vec_mk_val, ← bytes_length, w2]; exact (lens _ _ _ _ ok).2⟩

theorem named_spec (P : Channels.Parts) (p ns m s : Slice U8) (h1 : ns.val.length ≤ 2 ^ 18) (h2 : m.val.length ≤ 2 ^ 18) :
    forms.verify_named .MlDsa65 p ns m s ⦃ r => r = true ↔
      Channels.Verifies (setting P true) (bytes p.val) (frame (bytes ns.val) (bytes m.val)) (bytes s.val) ⦄ := by
  unfold forms.verify_named
  simp only [verifies_iff]
  simp only [Channels.keyOf, bare, Channels.«name», setting, if_true, bytes_length,
    show screened.keyLen = 1952 from rfl]
  step as ⟨n, hn⟩
  have hn : n.val = 1952 := hn
  split
  · rename_i c
    have c : s.val.length < 1952 := by scalar_tac
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    intro _ _ v
    have : ((bytes s.val).take 1952).length = 1952 := (lens _ _ _ _ v).1
    simp at this; omega
  step as ⟨k, hk⟩
  have ek : bytes k.val = (bytes s.val).take 1952 := by simp [hk, hn, List.slice, bytes_take]
  refine spec_bind (name_hash used deterministic k) fun a ha => ?_
  rw [show core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) a () =
    .ok a.to_slice from rfl, bind_tc_ok, slice_eq, bind_tc_ok, to_slice_val]
  have e : a.val = p.val ↔ (screened.hash nameLabel ((bytes s.val).take 1952)).1 = bytes p.val := by
    rw [← ek, ← bytes_inj, ha]; rfl
  split
  · rename_i c
    step as ⟨t, ht⟩
    rw [ek] at ht
    split
    swap
    · rename_i u
      exact (spec_ok _).2 (iff_of_false nofun fun v => u (ht.trans (decide_eq_true v.2.1)))
    rename_i u
    have u : Filled ml65 ((bytes s.val).take 1952) := of_decide_eq_true (ht.symm.trans u)
    step as ⟨y, hy⟩
    step as ⟨f, hf⟩
    step as ⟨r, hr⟩
    refine spec_mono (verify_spec _ _ _ _ _) fun b hb => ?_
    simp only [hb, par, ek, deref_val, hf, hy, empty_val, bytes_nil, hr, hn, bytes_drop, e.1 (by simpa using c), u, true_and]
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun y => absurd (e.2 y) (by simpa using c)

theorem stock_answers (P : Channels.Parts) (me : forms.Stock) (d : Bool) (pk sk : Bytes) (h : IsStock me d pk sk) :
    Answers stock me (identity P d pk sk) fun ns m => (signed sk (frame ns m)).isSome := by
  have lp : pk.length = 1952 := by have := h.expanded.1; rwa [h.set'] at this
  have lv : me.public.val.length = 1952 := by rw [← bytes_length, h.pub, lp]
  have big := usize_big
  refine ⟨?_, ?_, ?_, ?_, fun ns m h1 h2 c => ?_, fun p ns m s h1 h2 => ?_⟩
  · cases d <;> simp [identity, Setting.identity, Channels.«name», setting, cap, lp]
  · cases d <;> simp [identity, Setting.identity, cap]
  · show forms.Stock.Insts.Chain_handshakeStepsIdentity.«name» me ⦃ _ => _ ⦄
    unfold forms.Stock.Insts.Chain_handshakeStepsIdentity.«name»
    rw [h.form]
    cases d
    · simp [vec_clone, identity, Setting.identity, Channels.«name», setting, h.pub]
    · simp only [if_true]
      refine spec_bind (name_hash used deterministic _) fun a ha => ?_
      step*
      simp only [*, to_slice_val, deref_val, h.pub]; rfl
  · show forms.Stock.Insts.Chain_handshakeStepsIdentity.signature_len me ⦃ _ => _ ⦄
    unfold forms.Stock.Insts.Chain_handshakeStepsIdentity.signature_len
    rw [h.form, h.set']
    cases d
    · exact sig_len_spec _
    · simp only [if_true]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have ha : a.val = 1952 := ha
      have hb : b.val = 3309 := hb
      step*
      simp only [*]; rfl
  · show forms.Stock.Insts.Chain_handshakeStepsIdentity.sign me ns m ⦃ _ => _ ⦄
    unfold forms.Stock.Insts.Chain_handshakeStepsIdentity.sign
    obtain ⟨sig, e⟩ := Option.isSome_iff_exists.1 c
    refine spec_bind (sign_checked h ns m h1 h2 e) ?_
    rintro _ ⟨v, rfl, hv, lv'⟩
    simp only [core.option.Option.unwrap, Result.ofOption, bind_tc_ok, h.form, identity, Setting.identity, e, wrap, setting,
      Option.getD_some, cap]
    cases d
    · simp [hv, lv']
    · simp only [if_true]
      step as ⟨o, ho⟩
      · simp only [deref_val]; omega
      simp [wipe_ok, ho, hv, h.pub, lv, lv']
  · show forms.Stock.Insts.Chain_handshakeStepsIdentity.verify me p ns m s ⦃ _ => _ ⦄
    unfold forms.Stock.Insts.Chain_handshakeStepsIdentity.verify
    rw [h.form, h.set']
    cases d
    · simp only [Bool.false_eq_true, if_false]
      unfold cap at h1 h2
      step as ⟨t, ht⟩
      split
      swap
      · rename_i u
        exact (spec_ok _).2 (iff_of_false nofun fun v => u (ht.trans (decide_eq_true ((verifies_iff ..).1 v).2.1)))
      rename_i u
      have u : Filled ml65 (bytes p.val) := of_decide_eq_true (ht.symm.trans u)
      step as ⟨y, hy⟩
      step as ⟨f, hf⟩
      refine spec_mono (verify_spec _ _ _ _ _) fun b hb => ?_
      show _ ↔ Channels.Verifies _ _ _ _
      simp only [hb, par, deref_val, hf, hy, empty_val, bytes_nil, verifies_iff, bytes_length]
      simp [Channels.keyOf, bare, Channels.«name», setting, u]
    · exact named_spec P p ns m s h1 h2

theorem new_spec (seed : Array U8 32#usize) (d : Bool) : forms.Stock.new .MlDsa65 seed d ⦃ r => ∀ me ∈ r, ∃ pk sk,
    keyGen ml65 Fips204.real used (bytes seed.val) = some (pk, sk) ∧ IsStock me d pk sk ⦄ := by
  unfold forms.Stock.new
  step as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  step as ⟨v, hv⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (claim_holds.2.1 .MlDsa65 seed u.slice v.slice) fun ⟨made, pk, sk⟩ w => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (claim_holds.2.2.2.1 .MlDsa65 _).2 fun key hk => ?_
  step
  refine spec_bind (claim_holds.2.2.2.1 .MlDsa65 _).1 fun ex he => ?_
  cases key with
  | none => simp
  | some key =>
    cases ex with
    | none => simp
    | some ex =>
      cases made
      · simp
      · simp only [if_true, spec_ok, Option.mem_def, Option.some.injEq, forall_eq']
        have g := w.2.2 rfl
        exact ⟨_, _, g, rfl, (hk.2 key rfl).1, (he.2 ex rfl).1, by simpa using (hk.2 key rfl).2,
          by simpa using (he.2 ex rfl).2, rfl, _, g⟩

theorem refines_stock : StockRefines :=
  ⟨new_spec, stock_answers, fun _ _ _ _ => PMF.pure_map _ _, hedge_hash⟩
theorem no_easier : NoEasier := fun B => by
  refine (Consensus.euf_eq _ B).trans_le (le_of_le_of_eq ?_ (Consensus.euf_eq _ _).symm)
  refine ENNReal.toReal_mono (Consensus.wins_ne_top _ _) (ENNReal.tsum_le_tsum fun k => ?_)
  exact mul_le_mul_right (Consensus.ex_mono _ fun r => Consensus.ind_mono fun h => ⟨(Bool.and_eq_true_iff.1 h.1).2, h.2⟩) _

end Refine.Handshake
