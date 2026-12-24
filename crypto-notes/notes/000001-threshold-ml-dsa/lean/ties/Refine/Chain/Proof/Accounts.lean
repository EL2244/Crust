import Refine.Chain.Proof.Game
/-! # Accountability on the code -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common chain_core
open _root_.Consensus (Suite Term Cert quorum faults)

theorem of_ok {α : Type} {r : Result α} {x : α} {P : α → Prop} (h : r ⦃ y => P y ⦄) (e : r = .ok x) : P x :=
  (spec_ok x).1 (e ▸ h)

/-- The code reads each signer of a list, and its signature, at one place. -/
theorem place_of {n q : Std.Usize} {l : Slice Std.U8} {c : Cert} (h : Listed n.val q.val (Rust.bytes l.val) c) :
    ∃ who, list.signers n q l = .ok (some who) ∧ ∀ x ∈ c, ∃ j p sig, j.val = x.1 ∧ who.val[p.val]? = some j ∧
      list.signature n l p = .ok sig ∧ Rust.bytes sig.val = x.2 := by
  obtain ⟨r, er, hsome, hwho⟩ := spec_imp_exists (signers_spec n q l)
  obtain ⟨who, rfl⟩ := Option.isSome_iff_exists.1 (hsome.2 ⟨c, h⟩)
  have hw := hwho who rfl c h
  refine ⟨who, er, fun x hx => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  have big := Rust.usize_big
  have hlen : l.val.length = 2 + (n.val + 7) / 8 + 3309 * c.length := by
    rw [← Rust.bytes_length, h.2.2.2.2, encodeList, List.length_append, List.length_append, _root_.Consensus.length_be,
      bitmap, List.length_ofFn, List.length_flatMap, List.map_congr_left fun y hy => (h.2.2.2.1 y hy).2]
    simp [Nat.mul_comm]
  have hl : l.val.length ≤ Usize.max := l.property
  have hv : (⟨BitVec.ofNat _ p⟩ : Std.Usize).val = p := Rust.usize_mk_val p (by omega)
  obtain ⟨sig, e, _, hs⟩ := spec_imp_exists (signature_spec n l ⟨BitVec.ofNat _ p⟩ h.1 (by rw [hv]; omega))
  have hp' : p < who.val.length := by
    have := congrArg List.length hw
    rw [List.length_map, List.length_map] at this
    omega
  refine ⟨who.val[p], _, sig, ?_, by rw [hv, List.getElem?_eq_getElem hp'], e, hs _ c h _ ?_⟩
  · simpa [hp, hp'] using congrArg (·[p]?) hw
  · rw [hv, List.head?_drop, List.getElem?_eq_getElem hp]; rfl

theorem accounts_on_code : Accounts := by
  intro S _ hA K T d s s' body body' l l' n q hF hK hd hs hs' ⟨e, he⟩ en eq eb eb' el el'
  have hn : n.val = T.size := by rw [of_ok (committee_size_spec K) en, hK]
  have h1 : 1 ≤ n.val := by rw [of_ok (committee_size_spec K) en, Reading.size_eq]; exact hF.1
  have hq : q.val = quorum T.size := by rw [of_ok (quorum_spec n h1) eq, hn]
  have hb := of_ok (body_spec s (by omega)) eb
  have hb' := of_ok (body_spec s' (by omega)) eb'
  obtain ⟨c, hc, hp⟩ := ((of_ok (list_check_spec hA K d _ q l hF (body_fits hb hs)) el).2 T _ hK hd
    (by rw [Rust.deref_val, hb])).1 rfl
  obtain ⟨c', hc', hp'⟩ := ((of_ok (list_check_spec hA K d _ q l' hF (body_fits hb' hs')) el').2 T _ hK hd
    (by rw [Rust.deref_val, hb'])).1 rfl
  have acc := _root_.Consensus.accountable S T e _ _ c c' he hp hp' (hq ▸ hc.2.1.ge) (hq ▸ hc'.2.1.ge)
  rw [← hn] at acc hc hc'
  obtain ⟨who, ew, hw⟩ := place_of hc
  obtain ⟨who', ew', hw'⟩ := place_of hc'
  refine ⟨who, who', ew, ew', acc.trans (Finset.card_le_card fun i hi => ?_)⟩
  obtain ⟨hi, g, g', m, m', ev⟩ := Finset.mem_filter.1 hi
  obtain ⟨j, p, sig, v1, w1, e1, r1⟩ := hw _ m
  obtain ⟨j', p', sig', v2, w2, e2, r2⟩ := hw' _ m'
  obtain rfl : j = j' := UScalar.eq_of_val_eq (v1.trans v2.symm)
  obtain ⟨b, eb, _, hb⟩ := spec_imp_exists (evidence_check_spec hA K d j s s' sig sig' hs hs')
  refine Finset.mem_filter.2 ⟨hi, j, p, p', sig, sig', v1, w1, w2, e1, e2, ?_⟩
  rw [eb, (hb T hK hd).2 (by rw [v1, r1, r2]; exact ev)]

end Refine.Chain
