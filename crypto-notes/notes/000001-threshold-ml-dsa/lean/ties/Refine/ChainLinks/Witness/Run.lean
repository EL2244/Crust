import Refine.ChainLinks.Witness.Kernel
import Refine.Handshake.Witness
/-! One handshake under the crate's own keys, in each form. -/
noncomputable section
namespace Refine.ChainLinks.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common _root_.Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake chain_links chain_links.identity Refine.Handshake.Witness Refine.Chain.Witness.Vectors

abbrev toy := Handshake.Witness.parts

/-- The dialer d opens toward the name of l, each frame is as long as its bound, and both sides end with one key. -/
def LinkUp {T : Type} (inst : steps.Identity T) (d l : T) (ns : Slice U8) : Prop := letI := calls
  ∀ d1 d2, ∃ peer sD first flight hello syn sL synAck ack k k' len most, inst.«name» l = ok peer ∧
    steps.dial_start ns peer.deref d1 = ok (sD, first) ∧ frames.opening inst d first = ok flight ∧ flight.val = [hello, syn] ∧
    steps.listen_start inst l ns hello.deref syn.deref d2 = ok (.Ok (sL, synAck)) ∧
    steps.dial_end inst d sD synAck.deref = ok (.Ok (ack, k)) ∧ steps.listen_end inst l sL ack.deref = ok (.Ok k') ∧
    key k = key k' ∧ inst.signature_len l = ok len ∧ frames.bounds peer.len len = ok (.Ok most) ∧
    hello.val.length = most.hello.val ∧ syn.val.length = most.syn.val ∧ synAck.val.length = most.syn_ack.val ∧
    ack.val.length = most.ack.val

theorem passes {set dg seed pk sk pk' sk' ns m} (e : keyGen (par set) Fips204.real used seed = some (pk, sk))
    (u : Filled (par set) pk) (h : (signature set sk ns m).isSome) : Channels.Passes (form set dg pk sk) (form set dg pk' sk') ns m := by
  obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨lp, ls, vn⟩ := released_passes ((released_of_made e u).trans es)
  have v := vn.2
  rw [List.take_left' lp, List.drop_left' lp] at v
  cases dg <;> simp [Channels.Passes, form, es, lp, ls, vn, v]

theorem links_of {T : Type} {inst : steps.Identity T} {d l : T} {set dg sD pD kD sL pL kL} (ns : Slice U8)
    (hns : ns.val.length ≤ cap) (eD : keyGen (par set) Fips204.real used sD = some (pD, kD))
    (eL : keyGen (par set) Fips204.real used sL = some (pL, kL)) (uD : Filled (par set) pD) (uL : Filled (par set) pL)
    (aD : Handshake.Answers inst d (form set dg pD kD) fun ns m => (signature set kD ns m).isSome)
    (aL : Handshake.Answers inst l (form set dg pL kL) fun ns m => (signature set kL ns m).isSome)
    (gL : (signature set kL (bytes ns.val ++ listenerLabel) (body (form set dg pL kL).«name» (form set dg pD kD).«name»)).isSome)
    (gD : (signature set kD (bytes ns.val ++ dialerLabel) (body (form set dg pL kL).«name» (form set dg pD kD).«name»)).isSome) :
    LinkUp inst d l ns := by
  intro d1 d2
  set D := form set dg pD kD
  set L := form set dg pL kL
  have same : D.«name».length = L.«name».length := by
    have a := ((Fips204.correct (par set) (par_stock set) Fips204.real used _ _).1 _ eD).1
    have b := ((Fips204.correct (par set) (par_stock set) Fips204.real used _ _).1 _ eL).1
    cases dg <;> simp [D, L, form, nameOf, a, b]
  have z (N : Usize) : bytes (zeros N).val = List.replicate N.val 0 := by
    unfold zeros; rw [Array.repeat_val, bytes, List.map_replicate]; rfl
  have pub (s) : (composite toy).pub s = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have ct (e c) : ((composite toy).enc e c).1 = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have bd (s e c) : body L.«name» D.«name» = L.«name» ++ D.«name» ++ (composite toy).pub s ++ ((composite toy).enc e c).1 := by
    rw [pub, ct, body, List.append_assoc _ (List.replicate 1701 0), ← List.replicate_add]
  obtain ⟨a1, -, a3, -⟩ := Handshake.refines calls toy _ inst d _ _ outside aD
  obtain ⟨-, a2, -, a4, -⟩ := Handshake.refines calls toy _ inst l _ _ outside aL
  obtain ⟨f1, f3, -, f5⟩ := ChainLinks.frames
  obtain ⟨peer, r0, hp⟩ := spec_imp_exists aL.own
  have lp : peer.val.length = L.«name».length := by rw [← hp, bytes_length]
  obtain ⟨⟨s1, first⟩, r1, hs, hf⟩ := spec_imp_exists (a1 ns peer.deref d1 hns (by rw [deref_val, lp]; exact aL.nameLen))
  obtain ⟨flight, r1', hf'⟩ := spec_imp_exists ((f1 _ inst d _ _ aD).2 first)
  replace hf := hf'.trans (congrArg (fun x => [D.«name», x]) hf)
  obtain ⟨hello, syn, ef, eh, es⟩ : ∃ a b, flight.val = [a, b] ∧ bytes a.val = D.«name» ∧ bytes b.val = (composite toy).pub _ := by
    obtain ⟨a, b, e⟩ := List.length_eq_two.1 (show flight.val.length = 2 from flight.property)
    exact ⟨a, b, e, by simpa [e] using hf⟩
  simp only [deref_val, hp] at hs es
  obtain ⟨k, synAck, ack, c1, c2, c3⟩ := Channels.honestRun (composite toy) derive D L (bytes ns.val) _
    (coinsOf (blocks (.listen 0 (bytes ns.val) D.«name» ((composite toy).pub _)) d2)) _ same (toy_valid _) (toy_opens _ _)
    (right _ _) (bd _ _ _) (passes eL uL gL) (passes eD uD gD)
  obtain ⟨r, r2, h2⟩ := spec_imp_exists (a2 ns hello.deref syn.deref d2 hns fun b e => by
    simp only [deref_val, eh, es] at e
    cases c1.symm.trans e; exact gL)
  simp only [deref_val, eh, es] at h2
  obtain ⟨⟨s2, sa⟩, rfl, hL, hsa⟩ := same_ok (c1 ▸ h2 :)
  obtain ⟨-, l2, -⟩ := f5 calls toy D derive (bytes ns.val) L.«name» _ [] k synAck outside
  obtain ⟨-, -, l3⟩ := f5 calls toy L derive (bytes ns.val) D.«name» [] _ k ack outside
  obtain ⟨r, r3, h3⟩ := spec_imp_exists (a3 s1 _ _ _ sa.deref hs fun _ _ => by
    have : synAck.take 1701 = List.replicate 1701 0 := by
      unfold listenStart at c1
      split at c1
      · cases c1
      · split at c1
        · cases c1
        rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj c1)).2).2, List.append_assoc, ct, List.take_left' (List.length_replicate ..)]
    simp only at hsa
    rw [deref_val, hsa, this, pub, List.append_assoc _ (List.replicate 1701 0), ← List.replicate_add]
    exact gD)
  rw [deref_val, hsa] at h3
  obtain ⟨⟨ak, kk⟩, rfl, hak, hk⟩ := same_ok (c2 ▸ h3 :)
  obtain ⟨r, r4, h4⟩ := spec_imp_exists (a4 s2 _ _ _ _ ak.deref hL)
  rw [deref_val, hak] at h4
  obtain ⟨k', rfl, hk'⟩ := same_ok (c3 ▸ h4 :)
  obtain ⟨len, r5, hl⟩ := spec_imp_exists aL.len
  obtain ⟨r, r6, hb⟩ := spec_imp_exists (f3 peer.len len (hl ▸ aL.sigLen))
  have small := aL.nameLen
  rw [if_pos (by unfold cap at small; simp; omega)] at hb
  obtain ⟨most, rfl, b1, b2, b3, b4⟩ := hb
  refine ⟨peer, s1, first, flight, hello, syn, s2, sa, ak, kk, k', len, most, r0, r1, r1', ef, r2, r3, r4, hk.trans hk'.symm,
    r5, r6, ?_, ?_, ?_, ?_⟩
  · rw [b1, ← bytes_length, eh, same, ← lp]; simp
  · rw [b2, ← bytes_length, es, pub, List.length_replicate]
  · rw [b3, hl, show L.sigLen = D.sigLen from rfl, ← l2 ⟨_, c2⟩, ← bytes_length]; exact congrArg _ hsa
  · rw [b4, hl, ← l3 ⟨_, c3⟩, ← bytes_length]; exact congrArg _ hak

/-- In each form two keys that PrivateKey::new makes from seeds link up, with stand-ins for ML-KEM and P-521. -/
theorem run : let lv := MlDsa65.Insts.Chain_linksIdentityLevel
    ∃ a b d l d' l' ns ns', PrivateKey.new lv a = ok d ∧ PrivateKey.new lv b = ok l ∧ a ≠ b ∧
      NamedKey.Insts.CoreConvertFromPrivateKey.from lv d = ok d' ∧ NamedKey.Insts.CoreConvertFromPrivateKey.from lv l = ok l' ∧
      LinkUp (whole lv) (d, false) (l, false) ns ∧ LinkUp (named lv) (d', false) (l', false) ns' := by
  have nm : ∀ k, labelled "pq-links/name" k = nameOf k := fun _ => rfl
  have n1 := named_listener
  have n2 := named_dialer
  rw [labelledT_eq (by decide), labelledT_eq (by decide), nm, nm] at n1 n2
  obtain ⟨kL, eL, w1⟩ := answers_spec ((framed_label 24 listenerLabel _ 18 rfl (by decide)).symm ▸ whole_listener)
  obtain ⟨kD, eD, w2⟩ := answers_spec ((framed_label 24 dialerLabel _ 16 rfl (by decide)).symm ▸ whole_dialer)
  obtain ⟨kL', eL', w3⟩ := answers_spec ((framed_label 23 listenerLabel _ 18 rfl (by decide)).symm ▸ n1)
  obtain ⟨kD', eD', w4⟩ := answers_spec ((framed_label 23 dialerLabel _ 16 rfl (by decide)).symm ▸ n2)
  obtain rfl : kL = kL' := (Prod.mk.inj (Option.some.inj (eL.symm.trans eL'))).2
  obtain rfl : kD = kD' := (Prod.mk.inj (Option.some.inj (eD.symm.trans eD'))).2
  have lv := refines.1.2.1
  obtain ⟨a, d, d', ea, r1, h1, r2, h2⟩ := made lv (by simp [seedA0, Fips204.Witness.hex, integerToBytes]) eD fillA0
  obtain ⟨b, l, l', eb, r3, h3, r4, h4⟩ := made lv (by simp [seedA1, Fips204.Witness.hex, integerToBytes]) eL fillA1
  obtain ⟨ns, e1, -⟩ := slice [24] (by simp)
  obtain ⟨ns', e2, -⟩ := slice [23] (by simp)
  have l1 : ns.val.length ≤ cap := by rw [← bytes_length, e1]; decide
  have l2 : ns'.val.length ≤ cap := by rw [← bytes_length, e2]; decide
  refine ⟨a, b, d, l, d', l', ns, ns', r1, r3, fun e => ?_, r2, r4,
    links_of ns l1 h1.made h3.made h1.filled h3.filled ((wraps _ _ _ _ _ _ lv).1 d h1).1 ((wraps _ _ _ _ _ _ lv).1 l h3).1
      (by simpa only [e1, form, Bool.false_eq_true, if_false] using w1) (by simpa only [e1, form, Bool.false_eq_true, if_false] using w2),
    links_of ns' l2 h1.made h3.made h1.filled h3.filled ((wraps _ _ _ _ _ _ lv).2 d' h2).1 ((wraps _ _ _ _ _ _ lv).2 l' h4).1
      (by simpa only [e2, form, if_true] using w3) (by simpa only [e2, form, if_true] using w4)⟩
  rw [e, eb] at ea
  have : seedA1.head? ≠ seedA0.head? := by decide +kernel
  exact this (congrArg _ ea)

end Refine.ChainLinks.Witness
