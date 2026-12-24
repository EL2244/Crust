import Refine.ChainLinks.Proof.Identity
/-! Hybrid, as read by hand, answers as the identity of specs/pq-links.md. -/
namespace Refine.ChainLinks
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake chain_links chain_links.identity

theorem short {s : Slice U8} (h : s.val.length ≤ 4 * cap) : Short s := by unfold cap at h; unfold Short; omega

theorem decode_eq {T : Type} {size : Result Usize} {n : ℕ} (h : size ⦃ x => x.val = n ⦄) {make} {on : alloc.vec.Vec U8 → T}
    (e : ∀ v, make v = ok (on v)) (s : Slice U8) :
    decode size make s = ok (if s.val.length = n then some (on ⟨s⟩) else none) := by
  obtain ⟨x, ex, rfl⟩ := spec_imp_exists h
  simp only [decode, ex, bind_tc_ok, e]
  split <;> rfl

/-- With no mark a signer gives what is released. -/
theorem marked_spec {T : Type} {sign : Bool → Result (Option T × Bool)} {read : T → Bytes} {out : Option Bytes}
    (h : sign false ⦃ r => (r.1.map read, r.2) = underMark false out ⦄) :
    ∀ s ∈ out, marked sign false ⦃ x => read x = s ⦄ := by
  intro s hs
  obtain ⟨⟨o, f⟩, e, hr⟩ := spec_imp_exists h
  obtain ⟨x, rfl, hx⟩ : ∃ x, o = some x ∧ read x = s := by
    simpa [underMark, Option.mem_def.1 hs] using congrArg Prod.fst hr
  simp [marked, e, hx]

theorem marked_none {T : Type} {sign : Bool → Result (Option T × Bool)} {read : T → Bytes}
    (h : sign false ⦃ r => (r.1.map read, r.2) = underMark false none ⦄) : marked sign false = fail .panic := by
  obtain ⟨⟨o, f⟩, e, hr⟩ := spec_imp_exists h
  obtain rfl : o = none := by simpa [underMark] using congrArg Prod.fst hr
  simp [marked, e]

variable {L : Type} {lv : Level L} {set : params.Set} (h : IsLevel lv set) {seed pk sk : Bytes}
include h

theorem both_len : (do let a ← lv.KEY; let b ← lv.SIGNATURE; a + b : Result Usize)
    ⦃ x => x.val = (par set).pkLen + (par set).sigLen ⦄ := by
  obtain ⟨s1, s2⟩ := sizes set
  have := usize_big
  refine spec_bind h.key fun a ha => spec_bind h.signature fun b hb => ?_
  step*

theorem whole_verify (me) (p ns m s : Slice U8) (h1 : Short ns) (h2 : Short m) : (whole lv).verify me p ns m s ⦃ r =>
    r = true ↔ Valid set (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) ⦄ := by
  simp only [whole, both, decode_eq h.key (key_new lv), decode_eq h.signature (signature_new lv), bind_tc_ok]
  by_cases c : p.val.length = (par set).pkLen ∧ s.val.length = (par set).sigLen
  · simpa [c.1, c.2] using key_passes h (keyOn L ⟨p⟩) (cached_keyOn _ _) ns m h1 h2 (signatureOn L ⟨s⟩)
  · have no : ¬ Valid set (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) := fun v =>
      c ⟨by simpa using v.needs.1, by simpa using v.needs.2.1⟩
    by_cases c1 : p.val.length = (par set).pkLen <;> by_cases c2 : s.val.length = (par set).sigLen <;> simp_all

theorem named_verify (me) (p ns m s : Slice U8) (h1 : Short ns) (h2 : Short m) : (named lv).verify me p ns m s ⦃ r =>
    r = true ↔ ValidNamed set (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) ⦄ := by
  have dn : ∃ o, decodeName lv p = ok o ∧ (o.isSome ↔ p.val.length = 48) ∧ ∀ n ∈ o, ofName n = bytes p.val := by
    unfold decodeName
    split
    · rename_i c
      exact ⟨some (.from p.val c, ()), bind_tc_ok .., ⟨fun _ => c, fun _ => rfl⟩, fun n e => by
        cases e; exact congrArg bytes (@Array.from_val U8 48#usize p.val c)⟩
    · rename_i c
      exact ⟨none, rfl, by simpa using c, nofun⟩
  obtain ⟨o, eo, so, no⟩ := dn
  simp only [named, both, decode_eq (both_len h) (named_new lv), eo, bind_tc_ok]
  have needs : ValidNamed set (bytes p.val) (bytes ns.val) (bytes m.val) (bytes s.val) →
      p.val.length = 48 ∧ s.val.length = (par set).pkLen + (par set).sigLen := fun v => by
    have a := congrArg List.length v.1
    have b := v.2.needs.1
    have c := v.2.needs.2.1
    simp [nameOf] at a b c
    omega
  cases o with
  | none => simpa using fun v => by simpa using so.2 (needs v).1
  | some n =>
    by_cases c2 : s.val.length = (par set).pkLen + (par set).sigLen
    · rw [if_pos c2]
      simpa [no n rfl] using name_passes h n ns m h1 h2 (namedOn L ⟨s⟩)
    · rw [if_neg c2]
      simpa using fun v => c2 (needs v).2

theorem whole_wraps (me : PrivateKey L) (hm : IsPrivate set me seed pk sk) :
    Handshake.Answers (whole lv) (me, false) (form set false pk sk) (fun ns m => (signature set sk ns m).isSome) ∧
    Handshake.Answers (whole lv) (me, true) (form set false pk sk) (fun _ _ => False) ∧
    lv.KEY ⦃ n => n.val = (form set false pk sk).«name».length ⦄ ∧
    ∀ ns m, (whole lv).sign (me, true) ns m = fail .panic ∧ (Short ns → Short m →
      ¬ (signature set sk (bytes ns.val) (bytes m.val)).isSome → (whole lv).sign (me, false) ns m = fail .panic) := by
  obtain ⟨s1, s2⟩ := sizes set
  have lp := ((Fips204.correct (par set) (par_stock set) Fips204.real used _ _).1 _ hm.made).1
  have own (mark) : (whole lv).«name» (me, mark) ⦃ r => bytes r.val = (form set false pk sk).«name» ⦄ := by
    simpa [whole, shown, private_public, key_deref, form, ofKey] using hm.pub
  have l1 : (form set false pk sk).«name».length ≤ cap := by simp [form, cap]; omega
  have l2 : (form set false pk sk).sigLen ≤ cap := by simp [form, cap]; omega
  have sg := fun ns m h1 h2 => marked_spec (sign := (PrivateKey.signed lv me · ns m)) (whole_signed h me hm.toHolds false ns m h1 h2)
  refine ⟨⟨l1, l2, own _, h.signature, fun ns m h1 h2 c => ?_, fun p ns m s h1 h2 => whole_verify h _ p ns m s (short h1) (short h2)⟩,
    ⟨l1, l2, own _, h.signature, fun _ _ _ _ c => c.elim, fun p ns m s h1 h2 => whole_verify h _ p ns m s (short h1) (short h2)⟩,
    spec_mono h.key fun _ e => e.trans lp.symm, fun ns m => ⟨by simp [whole, shown, marked, PrivateKey.signed, PrivateKey.checked,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual], fun h1 h2 c => ?_⟩⟩
  swap
  · have := whole_signed h me hm.toHolds false ns m h1 h2
    rw [released_of_made hm.made hm.filled, Option.not_isSome_iff_eq_none.1 c] at this
    simp [whole, shown, marked_none (sign := (PrivateKey.signed lv me · ns m)) this]
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 c
  have out := (released_of_made hm.made hm.filled).trans e
  refine spec_bind (sg ns m (short h1) (short h2) s out) fun x hx => ?_
  have := (released_passes out).2.1
  have lx : x.1.val.val.val.length = s.length := by rw [← hx, ofSignature, bytes_length]
  simp only [signature_deref, bind_tc_ok, spec_ok, vec_mk_val, deref_val, form, e, cap]
  exact ⟨hx, by omega⟩

theorem named_wraps (me : NamedKey L) (hm : IsNamed set me seed pk sk) :
    Handshake.Answers (named lv) (me, false) (form set true pk sk) (fun ns m => (signature set sk ns m).isSome) ∧
    Handshake.Answers (named lv) (me, true) (form set true pk sk) (fun _ _ => False) ∧
    NAME.val = (form set true pk sk).«name».length ∧
    ∀ ns m, (named lv).sign (me, true) ns m = fail .panic ∧ (Short ns → Short m →
      ¬ (signature set sk (bytes ns.val) (bytes m.val)).isSome → (named lv).sign (me, false) ns m = fail .panic) := by
  obtain ⟨s1, s2⟩ := sizes set
  have own (mark) : (named lv).«name» (me, mark) ⦃ r => bytes r.val = (form set true pk sk).«name» ⦄ := by
    simpa [named, shown, NamedKey.public, name_deref, form, ofName] using hm.named
  have l1 : (form set true pk sk).«name».length ≤ cap := by simp [form, cap, nameOf]
  have l2 : (form set true pk sk).sigLen ≤ cap := by simp [form, cap]; omega
  have sg := fun ns m h1 h2 => marked_spec (sign := (NamedKey.signed lv me · ns m)) (named_signed h me hm.key.toHolds false ns m h1 h2)
  refine ⟨⟨l1, l2, own _, both_len h, fun ns m h1 h2 c => ?_, fun p ns m s h1 h2 => named_verify h _ p ns m s (short h1) (short h2)⟩,
    ⟨l1, l2, own _, both_len h, fun _ _ _ _ c => c.elim, fun p ns m s h1 h2 => named_verify h _ p ns m s (short h1) (short h2)⟩,
    by simp [NAME, form, nameOf], fun ns m => ⟨by simp [named, shown, marked, NamedKey.signed, PrivateKey.checked,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual], fun h1 h2 c => ?_⟩⟩
  swap
  · have := named_signed h me hm.key.toHolds false ns m h1 h2
    rw [released_of_made hm.key.made hm.key.filled, Option.not_isSome_iff_eq_none.1 c] at this
    simp [named, shown, marked_none (sign := (NamedKey.signed lv me · ns m)) this]
  obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 c
  have out := (released_of_made hm.key.made hm.key.filled).trans e
  refine spec_bind (sg ns m (short h1) (short h2) (pk ++ s) (by simp [out])) fun x hx => ?_
  obtain ⟨a, b, -⟩ := released_passes out
  have lx : x.1.val.val.val.length = (pk ++ s).length := by rw [← hx, ofNamed, bytes_length]
  simp only [named_deref, bind_tc_ok, spec_ok, vec_mk_val, deref_val, form, e, cap]
  exact ⟨hx, by simp at lx; omega⟩

omit h in
theorem wraps_hold : Wraps := fun _ _ _ _ _ _ h => ⟨whole_wraps h, named_wraps h⟩

end Refine.ChainLinks
