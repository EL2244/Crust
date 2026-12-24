import Refine.ChainLinks.Proof.Forms
import Refine.Mldsa.Witness
/-! The calls of identity.rs. -/
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake chain_links chain_links.identity

theorem levels : Levels := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by simp [NAME], by simp [SEED]⟩ <;>
    simp only [MlDsa44.Insts.Chain_linksIdentityLevel.SET, MlDsa65.Insts.Chain_linksIdentityLevel.SET,
      MlDsa87.Insts.Chain_linksIdentityLevel.SET, bind_tc_ok] <;>
    first | exact pk_len_spec _ | exact sig_len_spec _

theorem list_cmp (a b : List U8) : core.cmp.listCmp (fun x y => do let c ← core.cmp.OrdU8.cmp x y; ok (some c)) a b =
    ok (some (compare (bytes a) (bytes b))) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      have e : compare (byte x) (byte y) = compare x.val y.val := rfl
      rw [core.cmp.listCmp, ih, bytes_cons, bytes_cons, List.compare_cons_cons, e]
      simp only [liftFun2, bind_tc_ok, core.cmp.impls.OrdU8.cmp]
      cases compare x.val y.val <;> rfl
theorem slice_cmp (a b : Slice U8) : Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 a b = ok (compare (bytes a.val) (bytes b.val)) := by
  rw [Slice.Insts.CoreCmpOrd.cmp, list_cmp, bind_tc_ok]; rfl
theorem arc {T} (a : alloc.sync.Arc T) : alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a = ok a.val := rfl

variable {L : Type} (lv : Level L) {set : params.Set}

theorem key_deref (k : PublicKey L) :
    PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref lv k = ok (alloc.vec.Vec.deref k.1.val.bytes) := by
  simp only [PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref, Std.uncurry, arc, bind_tc_ok]; rfl
theorem signature_deref (s : Signature L) :
    Signature.Insts.CoreOpsDerefDerefSliceU8.deref lv s = ok (alloc.vec.Vec.deref s.1.val.val) := by
  simp only [Signature.Insts.CoreOpsDerefDerefSliceU8.deref, Std.uncurry, arc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok]; rfl
theorem name_deref (n : Name L) : Name.Insts.CoreOpsDerefDerefSliceU8.deref lv n = ok (Array.to_slice n.1) := rfl
theorem named_deref (s : NamedSignature L) :
    NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref lv s = ok (alloc.vec.Vec.deref s.1.val.val) := by
  simp only [NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref, Std.uncurry, arc,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; rfl
def keyOn (L : Type) (v : alloc.vec.Vec U8) : PublicKey L := (⟨⟨v, ⟨none⟩⟩⟩, ())
def signatureOn (L : Type) (v : alloc.vec.Vec U8) : Signature L := (⟨⟨v⟩⟩, ())
def namedOn (L : Type) (v : alloc.vec.Vec U8) : NamedSignature L := (⟨⟨v⟩⟩, ())
@[simp] theorem of_keyOn (v) : ofKey (keyOn L v) = bytes v.val := rfl
@[simp] theorem of_signatureOn (v) : ofSignature (signatureOn L v) = bytes v.val := by simp [ofSignature, signatureOn]
@[simp] theorem of_namedOn (v) : ofNamed (namedOn L v) = bytes v.val := by simp [ofNamed, namedOn]
theorem cached_keyOn (set v) : Cached set (keyOn L v) := fun _ e => by cases e
theorem key_new (v) : PublicKey.new lv v = ok (keyOn L v) := by
  simp only [PublicKey.new, std.sync.once_lock.OnceLock.new, alloc.sync.Arc.new, bind_tc_ok]; rfl
theorem signature_new (v) : Signature.new lv v = ok (signatureOn L v) := by
  simp only [Signature.new, zeroize.Zeroizing.new, alloc.sync.Arc.new, bind_tc_ok]; rfl
theorem named_new (v) : NamedSignature.new lv v = ok (namedOn L v) := by
  simp only [NamedSignature.new, zeroize.Zeroizing.new, alloc.sync.Arc.new, bind_tc_ok]; rfl
theorem key_clone (k : PublicKey L) : PublicKey.Insts.CoreCloneClone.clone lv k = ok k := by
  simp only [PublicKey.Insts.CoreCloneClone.clone, Std.uncurry, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]; rfl
theorem signature_clone (k : Signature L) : Signature.Insts.CoreCloneClone.clone lv k = ok k := by
  simp only [Signature.Insts.CoreCloneClone.clone, Std.uncurry, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]; rfl
theorem named_clone (k : NamedSignature L) : NamedSignature.Insts.CoreCloneClone.clone lv k = ok k := by
  simp only [NamedSignature.Insts.CoreCloneClone.clone, Std.uncurry, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]; rfl
theorem private_clone (k : PrivateKey L) : PrivateKey.Insts.CoreCloneClone.clone lv k = ok k := by
  simp only [PrivateKey.Insts.CoreCloneClone.clone, alloc.sync.Arc.Insts.CoreCloneClone.clone, bind_tc_ok]
theorem private_public (k : PrivateKey L) : PrivateKey.public lv k = ok k.val.public := by
  simp only [PrivateKey.public, arc, bind_tc_ok, key_clone]

theorem values : Values lv := by
  refine ⟨fun v => ?_, fun v => ?_, fun a => (spec_ok _).2 rfl, fun v => ?_, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩,
    ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
  · rw [key_new]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  · simp [signature_new]
  · simp [named_new]
  all_goals simp [PublicKey.Insts.CoreCmpPartialEqPublicKey.eq, PublicKey.Insts.CoreCmpOrd.cmp,
    PublicKey.Insts.CoreCmpPartialOrdPublicKey.partial_cmp, Signature.Insts.CoreCmpPartialEqSignature.eq,
    Signature.Insts.CoreCmpOrd.cmp, Signature.Insts.CoreCmpPartialOrdSignature.partial_cmp,
    Name.Insts.CoreCmpPartialEqName.eq, Name.Insts.CoreCmpOrd.cmp, Name.Insts.CoreCmpPartialOrdName.partial_cmp,
    NamedSignature.Insts.CoreCmpPartialEqNamedSignature.eq, NamedSignature.Insts.CoreCmpOrd.cmp,
    NamedSignature.Insts.CoreCmpPartialOrdNamedSignature.partial_cmp, key_deref, signature_deref, name_deref, named_deref,
    key_clone, signature_clone, named_clone, Name.Insts.CoreCloneClone.clone,
    slice_eq, slice_cmp, ofKey, ofSignature, ofName, ofNamed, bytes_inj]

theorem name_of (k : Slice U8) : Name.of lv k ⦃ n => ofName n = nameOf (bytes k.val) ⦄ := by
  unfold Name.of
  exact spec_bind (name_spec k) fun a ha => (spec_ok _).2 ha
theorem key_name (k : PublicKey L) : PublicKey.name lv k ⦃ n => ofName n = nameOf (ofKey k) ⦄ := by
  unfold PublicKey.name
  rw [key_deref, bind_tc_ok]
  simpa [ofKey] using name_of lv (alloc.vec.Vec.deref k.1.val.bytes)

variable {lv} (h : IsLevel lv set)
include h

theorem expanded_eq (k : PublicKey L) (c : Cached set k) :
    PublicKey.expanded lv k = forms.expand set (alloc.vec.Vec.deref k.1.val.bytes) := by
  obtain ⟨r, e⟩ : ∃ r, forms.expand set (alloc.vec.Vec.deref k.1.val.bytes) = ok r := by
    rw [expand_forms]
    split
    exacts [(spec_imp_exists (public_expand_spec set _)).imp fun _ x => x.1, ⟨_, rfl⟩]
  have same (o : Option verify.PublicKey) : core.option.Option.as_deref (core.ops.deref.DerefBoxInst _) o = ok o := by
    cases o <;> simp [core.option.Option.as_deref, core.ops.deref.DerefBoxInst, alloc.boxed.Box.deref]
  have call : PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey.call lv k () = ok r := by
    obtain ⟨a, u⟩ := k
    simp only [PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey.call, Std.uncurry, arc,
      bind_tc_ok, h.set_eq] at e ⊢
    cases r <;> simp [e, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  have once : PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey.call_once lv k () = ok r := by
    simp only [PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey.call_once,
      PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey.call_mut, call, bind_tc_ok,
      Std.uncurry_apply_pair]
  have get : std.sync.once_lock.OnceLock.get_or_init
      (PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey lv) k.1.val.expanded k = ok r := by
    unfold std.sync.once_lock.OnceLock.get_or_init
    cases held : k.1.val.expanded.held with
    | some x => exact (c x held).symm.trans e
    | none => exact once
  rw [e]
  obtain ⟨a, u⟩ := k
  simp only [PublicKey.expanded, Std.uncurry, arc, bind_tc_ok, same] at get ⊢
  rw [get, bind_tc_ok]

theorem expanded_spec (k : PublicKey L) (c : Cached set k) : PublicKey.expanded lv k ⦃ r => match r with
    | some key => key.set = set ∧ IsPublic key (ofKey k) ∧ Filled (par set) (ofKey k)
    | none => ∀ ns m s, ¬ Valid set (ofKey k) ns m s ⦄ := by
  rw [expanded_eq h k c, expand_forms, deref_val]
  split
  swap
  · exact (spec_ok _).2 fun _ _ _ v => ‹¬_› v.1
  rename_i u
  refine spec_mono (public_expand_spec set _) fun r ⟨h1, h2⟩ => ?_
  cases r with
  | some key => simpa [ofKey, u] using h2 key rfl
  | none =>
    intro ns m s v
    have := h1.2 ⟨by simpa [ofKey] using v.needs.1, by simpa [ofKey] using v.needs.2.2⟩
    simp at this

theorem key_passes (k : PublicKey L) (c : Cached set k) (ns m : Slice U8) (h1 : Short ns) (h2 : Short m) (s : Signature L) :
    PublicKey.passes lv k ns m s ⦃ r => r = true ↔ Valid set (ofKey k) (bytes ns.val) (bytes m.val) (ofSignature s) ⦄ := by
  unfold PublicKey.passes
  refine spec_bind (expanded_spec h k c) fun o ho => ?_
  cases o with
  | none => simpa [core.option.Option.is_some_and] using ho _ _ _
  | some key =>
    obtain ⟨rfl, hk, u⟩ := ho
    simp only [core.option.Option.is_some_and, Std.uncurry, signature_deref, bind_tc_ok,
      PublicKey.passes.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyBool.call_once]
    simpa only [deref_val, ofSignature] using verify_forms key hk u ns m (alloc.vec.Vec.deref s.1.val.val) h1 h2

theorem name_passes (n : Name L) (ns m : Slice U8) (h1 : Short ns) (h2 : Short m) (s : NamedSignature L) :
    Name.passes lv n ns m s ⦃ r => r = true ↔ ValidNamed set (ofName n) (bytes ns.val) (bytes m.val) (ofNamed s) ⦄ := by
  unfold Name.passes
  simp only [name_deref, named_deref, h.set_eq, bind_tc_ok]
  simpa only [to_slice_val, deref_val, ofName, ofNamed] using
    named_forms set n.1.to_slice ns m (alloc.vec.Vec.deref s.1.val.val) h1 h2

theorem signer_spec (s : NamedSignature L) (ns m : Slice U8) (h1 : Short ns) (h2 : Short m)
    (l : (par set).pkLen ≤ (ofNamed s).length) : NamedSignature.signer lv s ns m ⦃ r =>
      ∀ x, r.map ofName = some x ↔ ValidNamed set x (bytes ns.val) (bytes m.val) (ofNamed s) ⦄ := by
  unfold NamedSignature.signer
  rw [named_deref, bind_tc_ok]
  refine spec_bind h.key fun n hn => ?_
  have l : n.val ≤ (alloc.vec.Vec.deref s.1.val.val).val.length := by simpa [ofNamed, hn] using l
  step as ⟨k, hk⟩
  have ek : bytes k.val = (ofNamed s).take (par set).pkLen := by simp [hk, hn, List.slice, bytes_take, ofNamed]
  refine spec_bind (name_of lv k) fun a ha => ?_
  refine spec_bind (name_passes h a ns m h1 h2 s) fun b hb => ?_
  rw [ek] at ha
  simp only [core.bool.Bool.then_some, spec_ok]
  intro x
  cases b
  · simp only [Bool.false_eq_true, if_false, Option.map_none, reduceCtorEq, false_iff] at hb ⊢
    exact fun v => hb (ha ▸ v.1 ▸ v)
  · simp only [if_true, Option.map_some, Option.some.injEq, true_iff] at hb ⊢
    exact ⟨fun e => e ▸ hb, fun v => ha.trans v.1⟩

theorem signer_short (s : NamedSignature L) (ns m : Slice U8) (l : ¬ (par set).pkLen ≤ (ofNamed s).length) :
    NamedSignature.signer lv s ns m = fail .panic := by
  obtain ⟨n, e, hn⟩ := spec_imp_exists h.key
  have l : ¬ n.val ≤ s.1.val.val.val.length := by simpa [ofNamed, hn] using l
  unfold NamedSignature.signer
  rw [named_deref]
  simp [e, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, l]

omit h in
theorem all_pass_spec (v : Slice Bool) : all_pass v ⦃ r => r = true ↔ v.val ≠ [] ∧ ∀ b ∈ v.val, b = true ⦄ := by
  unfold all_pass all_pass_loop
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  refine spec_mono (all_loop _ (fun j => v.val[j]! = true) 0#usize v.len _ (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' x _ hj e
    simp only [all_pass_loop.body, e]
    step*
    have : j.val < v.val.length := by simpa using hj
    simp [*, and_comm]
  · intro it it' x e
    simp [all_pass_loop.body, e]
  · rw [hr]
    simp only [Slice.length, List.length_eq_zero_iff, decide_eq_true_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not,
      ne_eq, and_congr_right_iff]
    intro _
    constructor
    · intro a b hb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      simpa [hj] using a j (by simp) (by simpa using hj)
    · intro a j _ hj
      have hj : j < v.val.length := by simpa using hj
      simpa [hj] using a _ (List.getElem_mem hj)

theorem checks : Checks lv set :=
  ⟨fun ns m h1 h2 => ⟨fun k s c => key_passes h k c ns m h1 h2 s, fun n s => name_passes h n ns m h1 h2 s,
    fun s => by split <;> rename_i l; exacts [signer_spec h s ns m h1 h2 l, signer_short h s ns m l]⟩, all_pass_spec⟩

theorem checked_spec {pk sk} (me : PrivateKey L) (hm : Holds set me pk sk) (mark : Bool) (ns m : Slice U8) (h1 : Short ns)
    (h2 : Short m) : PrivateKey.checked lv me mark ns m ⦃ r =>
      (r.1.map (bytes ·.val), r.2) = underMark mark (released set pk sk (bytes ns.val) (bytes m.val)) ⦄ := by
  unfold PrivateKey.checked underMark
  cases mark
  swap
  · simp
  simp only [Bool.false_eq_true, if_false, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (expanded_spec h _ hm.cached) fun o ho => ?_
  rw [hm.pub] at ho
  cases o with
  | none =>
    have : released set pk sk (bytes ns.val) (bytes m.val) = none := by
      simp only [released, Option.filter_eq_none_iff]
      exact fun s _ => by simpa using ho _ _ s
    simp [core.option.Option.and_then, this, core.option.Option.is_none]
  | some key =>
    obtain ⟨rfl, hk, u⟩ := ho
    obtain ⟨r, e, hr⟩ := spec_imp_exists (sign_forms me.val.signing key hm.signing hk u hm.set_eq ns m h1 h2)
    have call : PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8.call lv (me, ns, m) key =
        ok r := by
      simp only [PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8.call, Std.uncurry, arc,
        bind_tc_ok, e]
    have once : ∀ x : PrivateKey.checked.closure L, x = (me, ns, m) →
        PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8.call_once lv x key = ok r := by
      intro x ex
      rw [← ex] at call
      simp only [PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8.call_once,
        PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8.call_mut, call, bind_tc_ok,
        Std.uncurry_apply_pair]
    simp [core.option.Option.and_then, once _ rfl, ← hr, core.option.Option.is_none]

theorem whole_signed {pk sk} (me : PrivateKey L) (hm : Holds set me pk sk) (mark : Bool) (ns m : Slice U8) (h1 : Short ns)
    (h2 : Short m) : PrivateKey.signed lv me mark ns m ⦃ r =>
      (r.1.map ofSignature, r.2) = underMark mark (released set pk sk (bytes ns.val) (bytes m.val)) ⦄ := by
  unfold PrivateKey.signed
  refine spec_bind (checked_spec h me hm mark ns m h1 h2) fun ⟨o, f⟩ ho => ?_
  cases o <;> simp [← ho, signature_new, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

omit h in
theorem underMark_map (f : Bytes → Bytes) (mark : Bool) (o : Option Bytes) :
    underMark mark (o.map f) = ((underMark mark o).1.map f, (underMark mark o).2) := by
  cases mark <;> simp [underMark]

omit h in
theorem sizes (set : params.Set) : (par set).pkLen ≤ 2592 ∧ (par set).sigLen ≤ 4627 := by
  cases set <;> simp only [par] <;> decide +kernel

theorem named_signed {pk sk} (me : NamedKey L) (hm : Holds set me.key pk sk) (mark : Bool) (ns m : Slice U8) (h1 : Short ns)
    (h2 : Short m) : NamedKey.signed lv me mark ns m ⦃ r => (r.1.map ofNamed, r.2) =
      underMark mark ((released set pk sk (bytes ns.val) (bytes m.val)).map (pk ++ ·)) ⦄ := by
  unfold NamedKey.signed
  refine spec_bind (checked_spec h me.key hm mark ns m h1 h2) fun ⟨o, f⟩ ho => ?_
  rw [underMark_map, ← ho]
  cases o with
  | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some v =>
    have out : bytes v.val ∈ released set pk sk (bytes ns.val) (bytes m.val) := by
      cases mark
      · exact (congrArg Prod.fst ho).symm
      · cases congrArg Prod.fst ho
    obtain ⟨l1, l2, -⟩ := released_passes out
    obtain ⟨s1, s2⟩ := sizes set
    have := usize_big
    have lp : me.key.val.public.1.val.bytes.val.length = (par set).pkLen := by rw [← l1, ← hm.pub, ofKey, bytes_length]
    rw [bytes_length] at l2
    obtain ⟨a, ea, ha⟩ := spec_imp_exists h.key
    obtain ⟨b, eb, hb⟩ := spec_imp_exists h.signature
    simp only [Std.uncurry_apply_pair, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, key_deref, named_new, ea, eb]
    step as ⟨c, hc⟩
    step as ⟨x, hx⟩
    · simp only [with_capacity_val, deref_val, List.length_nil]; omega
    step as ⟨y, hy⟩
    · simp only [hx, with_capacity_val, deref_val, List.nil_append]; omega
    step
    simp [hx, hy, ← hm.pub, ofKey, bytes_append]

theorem signs : Signs lv set := fun _ _ mark ns m h1 h2 =>
  ⟨fun me hm => whole_signed h me hm mark ns m h1 h2, fun me hm => named_signed h me hm mark ns m h1 h2,
    fun _ hs => released_passes hs, fun _ e => released_of_made e⟩

theorem new_spec' (seed : Array U8 32#usize) : match keyGen (par set) Fips204.real used (bytes seed.val) with
    | some (pk, sk) => PrivateKey.new lv seed ⦃ me => (Filled (par set) pk → IsPrivate set me (bytes seed.val) pk sk) ∧ pk.length = (par set).pkLen ⦄
    | none => PrivateKey.new lv seed = fail .panic := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists h.key
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (sk_len_spec set)
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 a (by simp))
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b (by simp))
  obtain ⟨⟨made, pk, sk⟩, run, w⟩ := spec_imp_exists (claim_holds.2.1 set seed u.slice v.slice)
  obtain ⟨key, ek, hk⟩ := spec_imp_exists (signing_expand_spec set sk)
  have lens : u.slice.val.length = (par set).pkLen ∧ v.slice.val.length = (par set).skLen :=
    ⟨by simp [show u.slice.val = u.val from rfl, hu.1, ha], by simp [show v.slice.val = v.val from rfl, hv.1, hb]⟩
  unfold PrivateKey.new
  simp only [ea, eb, eu, ev, h.set_eq, lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, run, ek,
    zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, key_new, alloc.sync.Arc.new,
    show ∀ s : Slice U8, alloc.vec.Vec.deref ⟨s⟩ = s from fun _ => Slice.ext _ _ (by simp)]
  cases made
  · have : keyGen (par set) Fips204.real used (bytes seed.val) = none := by
      have := w.1
      simpa [lens] using this
    rw [this]
    cases key <;> simp [core.option.Option.filter, core.option.Option.expect, Result.ofOption,
      PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool.call_once]
  · have g := w.2.2 rfl
    obtain ⟨vk, key', -, e2, hp, -⟩ := Refine.Mldsa.Witness.expands ⟨_, _, run⟩
    obtain rfl : key = some key' := by rw [ek] at e2; simpa using e2
    rw [g]
    simp only [core.option.Option.filter, core.option.Option.expect, Result.ofOption, bind_tc_ok, if_true,
      PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool.call_once]
    refine (spec_ok _).2 ⟨fun u => ⟨⟨(hk.2 _ rfl).1, (hk.2 _ rfl).2, rfl, cached_keyOn _ _⟩, g, rfl, u⟩, ?_⟩
    exact ((Fips204.correct (par set) (par_stock set) Fips204.real used _ _).1 _ g).1

theorem keys_hold : Keys lv set := by
  refine ⟨new_spec' h, fun me => ⟨?_, by simp [private_public], by simp [private_clone], ?_⟩,
    fun me => ⟨(spec_ok _).2 rfl, by simp [NamedKey.Insts.CoreCloneClone.clone, private_clone]⟩,
    fun k => ⟨key_name lv k, fun c => by rw [expanded_eq h k c, expand_forms, deref_val]; rfl⟩⟩
  · simp [PrivateKey.seed, arc, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  unfold NamedKey.Insts.CoreConvertFromPrivateKey.from
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  exact spec_bind (key_name lv _) fun n hn => (spec_ok _).2 ⟨rfl, hn⟩

omit h in
theorem claim : Claim := ⟨levels, fun _ lv _ h => ⟨values lv, keys_hold h, signs h, checks h⟩⟩

end Refine.ChainLinks
