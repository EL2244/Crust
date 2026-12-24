import Refine.ChainLinks.Main
import Refine.Mldsa.Witness.Listed
/-! The premises can be met, the calls give both answers, and the keys of published seeds sign. -/
noncomputable section
namespace Refine.ChainLinks.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_links chain_links.identity Refine.Mldsa.Witness

theorem more : Bound.least.Le used := by simp [Bound.Le, Bound.least, used]
theorem slice (x : Bytes) (h : x.length ≤ 10000) : ∃ s : Slice U8, bytes s.val = x ∧ Short s :=
  ⟨.from (unbytes x) (by rw [unbytes_length]; scalar_tac), by simp, by simp [Short]; omega⟩
theorem gives {x : Result Bool} {p : Prop} (h : x ⦃ r => r = true ↔ p ⦄) (b : Bool) (hp : p ↔ b = true) : x = ok b := by
  obtain ⟨r, e, h⟩ := spec_imp_exists h
  rw [e, Bool.eq_iff_iff.2 (h.trans hp)]
theorem positive (set : params.Set) : 0 < (par set).pkLen ∧ 0 < (par set).sigLen := by
  cases set <;> simp only [par] <;> decide +kernel

theorem signer_fills (set : params.Set) : fills (par set) (signCase set).seed = true := by cases set <;> decide +kernel
theorem published (set : params.Set) : ∃ seed pk sk ns m s, seed.length = 32 ∧ ns.length ≤ 32 ∧ m.length ≤ 32 ∧
    keyGen (par set) Fips204.real .least seed = some (pk, sk) ∧ Filled (par set) pk ∧ signature set sk ns m = some s := by
  obtain ⟨pk, sk, s, e, e', -⟩ : (signCase set).Holds (par set) := by
    cases set; exacts [Fips204.Witness.signs_published.1, Fips204.Witness.signs_published.2.1,
      Fips204.Witness.signs_published.2.2.1]
  replace e' := (Fips204.monotone _ _ _ _ _ _ []).2.1 _ _ more _ e'
  beta_reduce at e'
  obtain ⟨n, hn, f⟩ : ∃ n ≤ 31, (signCase set).msg = framed (.replicate n 0) (.replicate (31 - n) 0) := by
    cases set
    · exact ⟨1, by omega, by rw [framed, varint]; decide +kernel⟩
    · exact ⟨15, by omega, by rw [framed, varint]; decide +kernel⟩
    · exact ⟨5, by omega, by rw [framed, varint]; decide +kernel⟩
  refine ⟨_, pk, sk, .replicate n 0, .replicate (31 - n) 0, s, ?_, by simp; omega, by simp; omega, e,
    fills_spec (par_stock set) (signer_fills set) ((Fips204.monotone _ _ _ [] [] [] []).1 _ _ more _ e), ?_⟩
  · cases set <;> simp [signCase, Fips204.Witness.sign44, Fips204.Witness.sign65, Fips204.Witness.sign87,
      Fips204.Witness.hex, integerToBytes]
  · rw [signature, ← f, e']; rfl

variable {L : Type} {lv : Level L} {set : params.Set} (h : IsLevel lv set)
include h

/-- A seed within the bounds of FIPS 204 gives a key in both forms. -/
theorem made {seed pk sk : Bytes} (l : seed.length = 32) (e : keyGen (par set) Fips204.real .least seed = some (pk, sk))
    (u : Filled (par set) pk) : ∃ a me other, bytes a.val = seed ∧ PrivateKey.new lv a = ok me ∧ IsPrivate set me seed pk sk ∧
      NamedKey.Insts.CoreConvertFromPrivateKey.from lv me = ok other ∧ IsNamed set other seed pk sk := by
  replace e := (Fips204.monotone _ _ _ [] [] [] []).1 _ _ more _ e
  beta_reduce at e
  obtain ⟨a, rfl⟩ : ∃ a : Array U8 32#usize, bytes a.val = seed := ⟨.from (unbytes seed) (by simpa using l), by simp⟩
  have c := (refines.2 L lv set h).2.1
  have n := c.1 a
  rw [e] at n
  obtain ⟨me, run, hm, -⟩ := spec_imp_exists n
  replace hm := hm u
  obtain ⟨other, run', k, nm⟩ := spec_imp_exists (c.2.1 me).2.2.2
  exact ⟨a, me, other, rfl, run, hm, run', k ▸ hm, hm.pub ▸ nm⟩

/-- At each level the key of a published seed signs in both forms, both checks pass, the signer is read back, an empty
signature is refused, and under the mark nothing is signed. -/
theorem signs_and_checks : ∃ a me other ns m s t, PrivateKey.new lv a = ok me ∧
    NamedKey.Insts.CoreConvertFromPrivateKey.from lv me = ok other ∧
    PrivateKey.signed lv me false ns m = ok (some s, false) ∧ NamedKey.signed lv other false ns m = ok (some t, false) ∧
    PublicKey.passes lv me.val.public ns m s = ok true ∧ Name.passes lv other.name ns m t = ok true ∧
    (∃ n, NamedSignature.signer lv t ns m = ok (some n) ∧ ofName n = ofName other.name) ∧
    PublicKey.passes lv me.val.public ns m (signatureOn L (alloc.vec.Vec.new U8)) = ok false ∧
    PrivateKey.signed lv me true ns m = ok (none, true) := by
  obtain ⟨seed, pk, sk, x, y, g, l, l1, l2, e, u, eg⟩ := published set
  obtain ⟨a, me, other, -, r1, hm, r2, hn⟩ := made h l e u
  obtain ⟨ns, rfl, s1⟩ := slice x (by omega)
  obtain ⟨m, rfl, s2⟩ := slice y (by omega)
  obtain ⟨-, -, sg, ck, -⟩ := refines.2 L lv set h
  obtain ⟨c1, c2, c3⟩ := ck ns m s1 s2
  obtain ⟨a1, a2, a3, a4⟩ := sg pk sk false ns m s1 s2
  have out := (a4 _ hm.made hm.filled).trans eg
  obtain ⟨lp, ls, vn⟩ := a3 g out
  obtain ⟨⟨o, f⟩, r3, h3⟩ := spec_imp_exists (a1 me hm.toHolds)
  obtain ⟨⟨o', f'⟩, r4, h4⟩ := spec_imp_exists (a2 other hn.key.toHolds)
  obtain ⟨⟨o'', f''⟩, r5, h5⟩ := spec_imp_exists ((sg pk sk true ns m s1 s2).1 me hm.toHolds)
  simp only [out, underMark, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq, Option.map_eq_some_iff, Option.isNone_some,
    Option.map_some, Option.map_eq_none_iff] at h3 h4 h5
  obtain ⟨⟨s, rfl, es⟩, rfl⟩ := h3
  obtain ⟨⟨t, rfl, et⟩, rfl⟩ := h4
  obtain ⟨rfl, rfl⟩ := h5
  have v : Valid set pk (bytes ns.val) (bytes m.val) g := by
    have := vn.2
    rwa [List.take_left' lp, List.drop_left' lp] at this
  have c3 := c3 t
  rw [if_pos (by rw [et]; simp [lp])] at c3
  obtain ⟨r, r6, h6⟩ := spec_imp_exists c3
  obtain ⟨n, rfl, en⟩ := Option.map_eq_some_iff.1 ((h6 _).2 (et ▸ vn))
  refine ⟨a, me, other, ns, m, s, t, r1, r2, r3, r4, gives (c1 _ s hm.cached) _ ?_, gives (c2 _ t) _ ?_,
    ⟨n, r6, en.trans hn.named.symm⟩, gives (c1 _ _ hm.cached) _ ?_, r5⟩
  · simpa [hm.pub, es] using v
  · simpa [hn.named, et] using vn
  · simp only [Bool.false_eq_true, iff_false]
    intro w
    have := w.needs.2.1
    have := (positive set).2
    simp_all

/-- A key whose public half is empty gives no signature and sets the mark, and a cell that is filled meets the premise. -/
theorem fault_and_cell : ∃ (me : PrivateKey L) (k : PublicKey L) (pk sk : Bytes), Holds set me pk sk ∧
    (∀ ns m, Short ns → Short m → PrivateKey.signed lv me false ns m = ok (none, true)) ∧
    Cached set k ∧ ∃ v, k.1.val.expanded.held = some (some v) := by
  obtain ⟨seed, pk, sk, x, y, g, l, -, -, e, u, eg⟩ := published set
  obtain ⟨a, me, -, -, -, hm, -⟩ := made h l e u
  let bad : PrivateKey L := ⟨{ me.val with «public» := keyOn L (alloc.vec.Vec.new U8) }⟩
  have hb : Holds set bad [] sk := ⟨hm.set_eq, hm.signing, rfl, cached_keyOn _ _⟩
  obtain ⟨o, run, ho⟩ := spec_imp_exists (expanded_spec h _ hm.cached)
  rw [expanded_eq h _ hm.cached] at run
  refine ⟨bad, (⟨⟨me.val.public.1.val.bytes, ⟨some o⟩⟩⟩, ()), [], sk, hb, fun ns m s1 s2 => ?_,
    fun v hv => by cases hv; exact run, ?_⟩
  · obtain ⟨⟨o, f⟩, r, hr⟩ := spec_imp_exists (((refines.2 L lv set h).2.2.1 [] sk false ns m s1 s2).1 bad hb)
    have : released set [] sk (bytes ns.val) (bytes m.val) = none := by
      cases x : released set [] sk (bytes ns.val) (bytes m.val) with
      | none => rfl
      | some s => exact absurd (released_passes x).1 (positive set).1.ne
    simp only [this, underMark, Bool.false_eq_true, if_false, Prod.mk.injEq, Option.map_eq_none_iff, Option.isNone_none] at hr
    rw [r, hr.1, hr.2]
  · cases o with
    | some v => exact ⟨v, rfl⟩
    | none =>
      obtain ⟨lp, -, vn⟩ := released_passes ((released_of_made hm.made hm.filled).trans eg)
      have v := vn.2
      rw [List.take_left' lp, List.drop_left' lp, ← hm.pub] at v
      exact absurd v (ho _ _ _)

/-- A sound signature in the digest form is refused under another name. -/
theorem wrong_name :
    ∃ (me : NamedKey L) (pk sk : Bytes) (ns m : Slice U8) (t : NamedSignature L), Holds set me.key pk sk ∧
      NamedKey.signed lv me false ns m = ok (some t, false) ∧ Name.passes lv me.name ns m t = ok false := by
  obtain ⟨seed, pk, sk, x, y, g, l, l1, l2, e, u, eg⟩ := published set
  obtain ⟨a, me, other, -, r1, hm, r2, hn⟩ := made h l e u
  obtain ⟨ns, rfl, s1⟩ := slice x (by omega)
  obtain ⟨m, rfl, s2⟩ := slice y (by omega)
  obtain ⟨-, -, sg, ck, -⟩ := refines.2 L lv set h
  obtain ⟨c1, c2, c3⟩ := ck ns m s1 s2
  obtain ⟨a1, a2, a3, a4⟩ := sg pk sk false ns m s1 s2
  have out := (a4 _ hm.made hm.filled).trans eg
  obtain ⟨lp, ls, vn⟩ := a3 g out
  obtain ⟨n, hne⟩ : ∃ n : Name L, ofName n ≠ nameOf pk := by
    by_cases z : ofName ((Array.repeat 48#usize 0#u8, ()) : Name L) = nameOf pk
    · refine ⟨(Array.repeat 48#usize 1#u8, ()), fun w => ?_⟩
      have := z.trans w.symm
      simp only [ofName, Array.repeat_val, bytes, List.map_replicate] at this
      revert this; decide
    · exact ⟨_, z⟩
  let bad : NamedKey L := ⟨other.key, n⟩
  obtain ⟨⟨o, f⟩, r4, h4⟩ := spec_imp_exists (a2 bad hn.key.toHolds)
  simp only [out, underMark, Bool.false_eq_true, if_false, Prod.mk.injEq, Option.map_eq_some_iff, Option.isNone_some,
    Option.map_some] at h4
  obtain ⟨⟨t, rfl, et⟩, rfl⟩ := h4
  refine ⟨bad, pk, sk, ns, m, t, hn.key.toHolds, r4, gives (c2 _ t) _ ?_⟩
  simp only [Bool.false_eq_true, iff_false]
  intro w
  have := w.1
  rw [et, List.take_left' lp] at this
  exact hne this.symm

end Refine.ChainLinks.Witness
