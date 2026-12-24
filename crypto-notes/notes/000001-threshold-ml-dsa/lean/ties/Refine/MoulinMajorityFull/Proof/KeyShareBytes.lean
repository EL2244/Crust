import Refine.MoulinMajorityFull.Proof.KeyShareMath
open Common MoulinMajority MoulinMajority.Approvals
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Shared.Games Moulin.Proof Refine.MoulinMajorityFull.Code
open Moulin.Engine (nth)

attribute [local irreducible] MoulinMajority.pack MoulinMajority.unpack packT Tables.hashed Tables.imageOf
def lengths (n o : ℕ) : List ℕ := [10, 64, 3 + 1568 * n + 96, 1, 32, 4416, 64, o, 16192, 3680, 64 * (n - 1), 64]
theorem lengths_le {n o : ℕ} (hn : n ≤ 128) (ho : o ≤ 64) : ∀ x ∈ lengths n o, x ≤ 2 ^ 18 := by simp [lengths]; omega
theorem lengths_total {n o : ℕ} (hn : n ≤ 128) (ho : o ≤ 64) : Code.total (lengths n o) < 2 ^ 22 :=
  (total_le (by decide) (lengths_le hn ho)).trans_lt (by simp [lengths])
theorem closing_split (p : List Bytes) {c : Bytes} (h : c.length = 64) : let y := encode (p ++ [c])
    67 ≤ y.length ∧ y.take (y.length - 67) = encode p ∧ y.drop (y.length - 64) = c := by
  have e : Code.digits (8 * 64) = 2 := by decide
  have l1 : (one c).length = 67 := by rw [one_length, h, e]
  dsimp only
  rw [encode_snoc, List.length_append, l1]
  refine ⟨by omega, List.take_left' (by omega), ?_⟩
  rw [one, ← List.append_assoc]
  exact List.drop_left' (by rw [List.length_append, leftEncode_length, h, e]; omega)
theorem share_length (v : Vals) : (MoulinMajority.pack [(false, 2944)] v).length = 16192 := by rw [Byte.pack_length]; decide
theorem shareQ_length (v : Vals) : (MoulinMajority.pack [(true, 1280)] v).length = 3680 := by rw [Byte.pack_length]; decide
theorem cut_of_packs {n m : ℕ} {v v' : Vals} (p : MoulinMajority.pack [(false, n)] v = MoulinMajority.pack [(false, n)] v')
    (q : MoulinMajority.pack [(true, m)] v = MoulinMajority.pack [(true, m)] v') : cut (n, m) v = cut (n, m) v' := by
  have p := congrArg (MoulinMajority.unpack [(false, n)]) p
  have q := congrArg (MoulinMajority.unpack [(true, m)]) q
  rw [Byte.unpack_pack, Byte.unpack_pack] at p q
  funext i
  have a := congrArg (fun v : Vals => (v i).1) p
  have b := congrArg (fun v : Vals => (v i).2) q
  simp only [cut, Form.span, span, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, if_true,
    Bool.false_eq_true, if_false] at a b
  exact Prod.ext a b
namespace Saved
variable {X : Tables} {r r' : Saved}
theorem others_length (h : r.Fits) : r.others.length = 64 * (committeeSize r.committee - 1) := by
  have := h.keys
  have := h.party
  simp only [others, List.length_append, List.length_take, List.length_drop]; omega
theorem origin_le (h : r.Fits) : r.origin.length ≤ 64 := by rcases h.origin with e | e <;> simp [e]
theorem parts_lengths (h : r.Fits) {c : Bytes} (hc : c.length = 64) :
    (r.parts X ++ [c]).map List.length = lengths (committeeSize r.committee) r.origin.length := by
  simp only [parts, List.cons_append, List.nil_append, List.map_cons, List.map_nil, version_length, h.called, h.committee.length,
    little_length, List.length_ofFn, packT_length, imageOf_length, share_length, shareQ_length, others_length h, hc, lengths]
theorem short (h : r.Fits) {c : Bytes} (hc : c.length = 64) : ShortParts (r.parts X ++ [c]) := fun p hp =>
  (lengths_le h.committee.most (origin_le h) _ (parts_lengths h hc ▸ List.mem_map_of_mem hp)).trans_lt (by decide)
theorem bytes_length (h : r.Fits) : (r.bytes X).length < 2 ^ 22 := by
  rw [bytes, encode_length, parts_lengths h (hashed_length ..)]
  exact lengths_total h.committee.most (origin_le h)
theorem report_reads (h : r.Fits) : (r.report X).Reads := ⟨hashed_length .., h.called, h.origin⟩
theorem clear_fits (h : r.Fits) : r.clear.Fits := by
  refine ⟨h.called, h.committee, h.party, h.origin, ?_⟩
  have := h.keys
  have := h.party
  simp only [clear, List.length_append, List.length_take, List.length_drop, List.length_replicate]; omega
theorem take_length (h : r.Fits) : (r.keys.take (64 * (r.party - 1))).length = 64 * (r.party - 1) := by
  have := h.keys
  have := h.party
  rw [List.length_take]; omega
theorem clear_clear (h : r.Fits) : r.clear.Clear := by
  refine ⟨?_, by funext i; simp only [clear, cut]; split <;> split <;> rfl⟩
  show ((_ ++ _ ++ _ : Bytes).drop (64 * (r.party - 1))).take 64 = _
  rw [List.append_assoc, List.drop_left' (take_length h), List.take_left' (by simp)]
theorem clear_others (h : r.Fits) : r.clear.others = r.others := by
  have := h.party
  show (_ ++ _ ++ _ : Bytes).take (64 * (r.party - 1)) ++ (_ ++ _ ++ _ : Bytes).drop _ = _
  rw [List.drop_left' (by rw [List.length_append, take_length h, List.length_replicate]; show _ = 64 * r.party; omega),
    List.append_assoc, List.take_left' (take_length h)]; rfl
theorem clear_bytes (h : r.Fits) : r.clear.bytes X = r.bytes X := by
  have : r.clear.parts X = r.parts X := by
    rw [parts, parts, clear_others h,
      Byte.pack_congr [(false, 2944)] r.clear.share r.share (fun i hi => by have : i < 2944 := hi; simp [clear, cut, this])
        (fun i hi => absurd hi (Nat.not_lt_zero _)),
      Byte.pack_congr [(true, 1280)] r.clear.share r.share (fun i hi => absurd hi (Nat.not_lt_zero _))
        (fun i hi => by have : i < 1280 := hi; simp [clear, cut, this])]
    rfl
  rw [bytes, bytes, this]; rfl
theorem clear_pair (h : r.Fits) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≠ r.party) : r.clear.pair j = r.pair j := by
  have := h.keys
  have := h.party
  have := take_length h
  apply List.ext_getElem?
  intro i
  simp only [pair, clear, List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_append, this,
    List.length_replicate]
  split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem keys_eq (h : r.Fits) (c : r.Clear) :
    r.keys = r.others.take (64 * (r.party - 1)) ++ .replicate 64 0 ++ r.others.drop (64 * (r.party - 1)) := by
  have := h.party
  rw [others, List.take_left' (take_length h), List.drop_left' (take_length h), ← c.1, pair, List.append_assoc,
    show 64 * r.party = 64 * (r.party - 1) + 64 by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
theorem parts_inj (h : r.Fits) (h' : r'.Fits) (c : r.Clear) (c' : r'.Clear) (e : r.parts X = r'.parts X) : r = r' := by
  have k := keys_eq h c
  have k' := keys_eq h' c'
  have n := h.party.2.trans h.committee.most
  have n' := h'.party.2.trans h'.committee.most
  simp only [parts, List.cons.injEq, and_true, true_and] at e
  obtain ⟨e1, e2, e3, e4, e5, -, e7, e8, e9, e10⟩ := e
  have e3 : r.party = r'.party := by
    have := congrArg (fun l : Bytes => (l.getD 0 0).val) e3
    simp only [le_one, List.getD_cons_zero, Fin.val_ofNat] at this
    omega
  have es : r.share = r'.share := c.2.symm.trans ((cut_of_packs e8 e9).trans c'.2)
  rw [e10, e3, ← k'] at k
  obtain ⟨_, _, _, _, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _⟩ := r'
  simp only [mk.injEq]
  exact ⟨e1, e2, e3, List.ofFn_injective e4, packT_inj e5, e7, es, k⟩
theorem bytes_inj (h : r.Fits) (h' : r'.Fits) (c : r.Clear) (c' : r'.Clear) (e : r.bytes X = r'.bytes X) : r = r' :=
  parts_inj h h' c c' (List.append_inj' (encode_inj (short h (hashed_length ..)) (short h' (hashed_length ..)) e)
    (List.length_singleton.trans List.length_singleton.symm)).1
end Saved

theorem theOne_eq_some {α : Type} {p : α → Prop} (one : ∀ a b, p a → p b → a = b) {a : α} : theOne p = some a ↔ p a := by
  unfold theOne
  split
  · next h => exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (one _ _ h.choose_spec e)⟩
  · next h => exact iff_of_false (by simp) fun e => h ⟨a, e⟩
theorem theOne_eq_none {α : Type} {p : α → Prop} : theOne p = none ↔ ∀ a, ¬ p a := by simp [theOne]
theorem taskIn_eq_some {y : Bytes} {a : Asked} : taskIn y = some a ↔ a.Fits ∧ encode a.parts = y :=
  theOne_eq_some fun _ _ ha hb => Asked.parts_inj ha.1 hb.1 <| Option.some.inj <|
    (Asked.decode ha.1).symm.trans ((congrArg _ (ha.2.trans hb.2.symm)).trans (Asked.decode hb.1))
theorem taskIn_decode {y : Bytes} {a : Asked} (h : taskIn y = some a) : decodeParts y = some a.parts :=
  (taskIn_eq_some.1 h).2 ▸ Asked.decode (taskIn_eq_some.1 h).1
theorem taskIn_of_decode {y : Bytes} {a : Asked} (fits : a.Fits) (h : decodeParts y = some a.parts) : taskIn y = some a := by
  refine taskIn_eq_some.2 ⟨fits, ?_⟩
  unfold decodeParts at h
  split at h
  · next e => rw [← Option.some.inj h]; exact e.choose_spec
  · cases h
theorem reportIn_eq_some {y : Bytes} {r : Report} : reportIn y = some r ↔ r.Reads ∧ r.write = y :=
  theOne_eq_some fun _ _ ha hb => report_inj ha.1 hb.1 (ha.2.trans hb.2.symm)
theorem reportOn_eq_some {X : Tables} {d y : Bytes} {r : Report} :
    reportOn X d y = some r ↔ r.Reads ∧ r.write = y ∧ r.committee = X.hashed "cohort" [d] := by
  simp only [reportOn, Option.filter_eq_some_iff, reportIn_eq_some, decide_eq_true_eq, and_assoc]
theorem savedIn_eq_some {X : Tables} {called y : Bytes} {r : Saved} :
    savedIn X called y = some r ↔ r.Fits ∧ r.Clear ∧ r.called = called ∧ r.bytes X = y :=
  theOne_eq_some fun _ _ ha hb => Saved.bytes_inj ha.1 hb.1 ha.2.1 hb.2.1 (ha.2.2.2.trans hb.2.2.2.symm)
theorem savedIn_bytes (X : Tables) {r : Saved} (h : r.Fits) : savedIn X r.called (r.bytes X) = some r.clear :=
  savedIn_eq_some.2 ⟨Saved.clear_fits h, Saved.clear_clear h, rfl, Saved.clear_bytes h⟩
theorem savedIn_other (X : Tables) {r : Saved} (h : r.Fits) {called : Bytes} (ne : called ≠ r.called) :
    savedIn X called (r.bytes X) = none := by
  refine theOne_eq_none.2 fun r' ⟨a, b, c, e⟩ => ne ?_
  rw [← c, Saved.bytes_inj a (Saved.clear_fits h) b (Saved.clear_clear h) (e.trans (Saved.clear_bytes h).symm)]; rfl
end Refine.MoulinMajorityFull
