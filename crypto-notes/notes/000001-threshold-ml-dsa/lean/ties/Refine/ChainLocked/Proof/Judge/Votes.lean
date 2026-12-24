import Refine.ChainLocked.Proof.Trips
import Refine.ChainLocked.Proof.Session
import Refine.Freshet.Proof.Card
/-! # The tests of votes, and the vote that the node casts -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Aeneas.Std.WP Common Rust chain_locked Spec Classical
open Refine.Freshet hiding Runs KeysAre
open Refine.Freshet.Spec (Oracles Setting readClaim statement)
open Refine.RangeKeys (Wide sto vto vfrom sidx vext vpush nats_get)
open Refine.RangeKeys.Spec (cut)
open Refine.Chain (dig SignedBy Listed chunk listed_unique)
open Refine.Chain.Coding (listed_shape listed_chunk)
open _root_.Consensus (Suite Committee Digest)
variable {S : Suite} {O : Oracles} {R : Relay} {K : Committee} {d : Digest} {κ : Type} {sign : Bytes → Option Bytes}

theorem signature_spec (x : Slice U8) : judge.signature x ⦃ r => r = if x.val.length = 3309 then some x else none ⦄ := by
  have := sig_val
  unfold judge.signature chain_scheme.keys.Signature.new core.bool.Bool.then_some
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  rw [hb] at hn ⊢
  have : n = chain_core.SIGNATURE ↔ x.val.length = 3309 := ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  simp [this]
theorem unsigned_spec (v : forms.Vote) :
    judge.unsigned v ⦃ r => r.map bytesOf = unsigned (bytesOf v) ∧ ∀ σ ∈ r, σ.val.length = 3309 ⦄ := by
  unfold judge.unsigned unsigned
  step as ⟨k, hk⟩
  simp only [plain_val, ← hk, u8_eq (b := 0#u8) (k := 0) rfl]
  split
  · step as ⟨o, ho⟩
    rw [sig_val] at ho
    rw [← ho]
    rcases o with _ | c
    · simp
    have l : c.val.length = 3309 := by simpa using content_size ho.symm
    simp only [branch_some, bind_tc_ok]
    refine spec_mono (signature_spec _) fun r hr => ?_
    simp [hr, l, bytesOf, ownedOf]
  · simp
theorem as_ref_eq (σ : chain_scheme.keys.Signature) :
    chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref σ = ok σ := rfl
theorem signedBy_lt {body i σ} (h : SignedBy S K d body i σ) : i < K.length := by
  obtain ⟨m, hm, -⟩ := h
  exact (List.getElem?_eq_some_iff.1 hm).1
theorem plain_spec {i : ext.Keys κ} {k} (hk : KeysAre i k S K d sign) (m : Usize) (hm : m.val < 2 ^ 32) (body : Slice U8)
    (hb : Short body.val) (v : forms.Vote) : judge.plain i k m body v ⦃ r =>
      r.map heldOf = plain S K d m.val (bytesOf body) (bytesOf v) ∧ ∀ h ∈ r, HeldGood h ∧ m.val < K.length ⦄ := by
  unfold judge.plain plain
  refine spec_bind (unsigned_spec v) ?_
  rintro (_ | σ) ⟨h1, h2⟩ <;> rw [← h1]
  · simp
  simp only [branch_some, bind_tc_ok, as_ref_eq]
  refine spec_bind (hk.verify m body σ hm hb) fun b e => ?_
  split
  · have := e.1 ‹_›
    simp [this, heldOf, HeldGood, h2 σ rfl, signedBy_lt this]
  · simp [mt e.2 ‹_›]
theorem empty_val : (Std.Array.empty U8).val = [] := by simp [Std.Array.empty]
theorem sign_spec {i : ext.Keys κ} {k} (hk : KeysAre i k S K d sign) (body : Slice U8) (hb : Short body.val) :
    judge.sign i k body ⦃ r => (∀ y ∈ r, HeldGood y.2) ∧
      r.map (fun y => (bytesOf y.1, heldOf y.2)) = (sign (bytesOf body)).map fun σ => (vote 0 σ, .plain σ) ⦄ := by
  unfold judge.sign
  refine spec_bind (hk.sign body hb) ?_
  rintro (_ | σ) ⟨h1, h2⟩ <;> rw [← h1]
  · simp
  simp only [branch_some, bind_tc_ok, as_ref_eq, lift]
  refine spec_bind (of_spec _ σ _ (by simp [h2 σ rfl, empty_val])) fun v hv => ?_
  simp [hv, plain_val, heldOf, HeldGood, h2 σ rfl, bytesOf, empty_val]
theorem lens {s : Setting} (h : s.Ok) : 32 ≤ s.firstLen ∧ 3310 + s.firstLen ≤ 5756 ∧ 1 + s.secondLen ≤ 5756 := by
  have := h.sizes
  have := h.2
  simp only [Setting.firstLen, Setting.secondLen, Setting.rowLen, Setting.shareLen]
  omega

variable [Lock] [X : Ext]
omit [Lock] in
theorem row_test_spec (U : Runs X S O R) {x} (hx : ScopeGood K x) {i : ext.Keys κ} {k} (hk : KeysAre i k S K (dig x.domain) sign)
    (M : Slice U8) (hM : Small M.val) (m : Usize) (hm : m.val < 2 ^ 32) (v : forms.Vote) : judge.Scope.row i x k M m v ⦃ r =>
      r.map heldOf = ((content (bytesOf v) (3309 + (scopeOf K x).s.firstLen)).filter fun y => SignedBy S K (dig x.domain)
        (statement (scopeOf K x).tab (cut y 3309 32) (bytesOf M)) m.val (y.take 3309)).map (fun y => .row (y.take 3309) (y.drop 3309)) ∧
      ∀ h ∈ r, HeldGood h ∧ m.val < K.length ⦄ := by
  have := max_eq U.wide
  have sv := sig_val
  have z := lens hx.1.setting.ok
  unfold Small at hM
  unfold judge.Scope.row
  simp only [arc_eq, bind_tc_ok, session.Session.tab]
  refine spec_bind (first_len_spec hx.1.setting) fun a ha => ?_
  step as ⟨b, hb⟩
  step as ⟨o, ho⟩
  rw [hb, sv, ha] at ho
  rw [show content (bytesOf v) (3309 + (scopeOf K x).s.firstLen) = _ from ho.symm]
  rcases o with _ | c
  · simp
  have l : c.val.length = 3309 + (sessionOf x.session.val).s.firstLen := by simpa using content_size ho.symm
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (vto c _ (by omega)) fun σ ⟨h1, l1⟩ => spec_bind (vfrom c _ (by omega)) fun w ⟨h2, l2⟩ => ?_
  refine spec_bind (sto w 32#usize (by simp; omega)) fun q ⟨h3, l3⟩ => ?_
  refine spec_bind (statement_spec _ q M (by simp at l3; omega)) fun t ⟨h4, l4⟩ => ?_
  refine spec_bind (hk.verify m t.deref σ hm (by simp at l3; simp [Short]; omega)) fun g e => ?_
  have e1 : bytesOf σ = (ownedOf c).take 3309 := by rw [bytesOf, h1, sv, bytes_take]
  have e2 : bytes w.val = (ownedOf c).drop 3309 := by rw [h2, sv, bytes_drop]
  rw [bytesOf, deref_val, h4, h3, bytes_take, e2, e1] at e
  replace e : g = true ↔ SignedBy S K (dig x.domain) (statement (scopeOf K x).tab (cut (ownedOf c) 3309 32) (bytesOf M)) m.val
    ((ownedOf c).take 3309) := e
  split
  · have good := e.1 ‹_›
    refine spec_bind (signature_spec σ) fun y hy => ?_
    rw [hy, if_pos (by omega)]
    simp only [branch_some, bind_tc_ok]
    step as ⟨u, hu⟩
    refine ⟨?_, by simp [HeldGood, l1, sv, signedBy_lt good]⟩
    rw [Option.map_some, Option.map_some, Option.filter, if_pos (by simpa using good), Option.map_some, heldOf, e1,
      show ownedOf u = _ from hu ▸ e2]
  · rw [Option.map_some, Option.filter, if_neg (by simpa using mt e.2 ‹_›)]
    simp
omit [Lock] in
theorem test_spec (U : Runs X S O R) {x} (hx : ScopeGood K x) {i : ext.Keys κ} {k} (hk : KeysAre i k S K (dig x.domain) sign)
    (finalize) (M : Slice U8) (hM : Small M.val) (m : Usize) (hm : m.val < 2 ^ 32) (body : Slice U8) (hb : Short body.val)
    (v : forms.Vote) : judge.Scope.test i x k finalize M m body v ⦃ r =>
      r.map heldOf = (scopeOf K x).test S finalize (bytesOf M) m.val (bytesOf body) (bytesOf v) ∧
        ∀ h ∈ r, HeldGood h ∧ m.val < (scopeOf K x).s.n ⦄ := by
  have en : (scopeOf K x).s.n = K.length := hx.2.symm
  have flat := plain_spec hk m hm body hb v
  unfold judge.Scope.test Scope.test
  rw [en]
  step as ⟨f, hf⟩
  simp only [salted_val, signed_val, ← hf, u8_eq (b := 2#u8) (k := 2) rfl, u8_eq (b := 1#u8) (k := 1) rfl, arc_eq, bind_tc_ok]
  by_cases c1 : f.val = 1
  · cases finalize
    · rw [if_pos c1, if_neg (by simp), if_pos ⟨c1, rfl⟩]; exact row_test_spec U hx hk M hM m hm v
    · rw [if_pos c1, if_pos rfl, if_neg (by omega), if_neg (by simp), if_neg (by omega)]; exact flat
  rw [if_neg c1, if_neg (show ¬ (f.val = 1 ∧ finalize = false) from fun c => c1 c.1)]
  by_cases c2 : f.val = 2
  swap
  · rw [if_neg c2, if_neg (show ¬ (f.val = 2 ∧ _) from fun c => c2 c.1)]; exact flat
  cases finalize
  · rw [if_pos c2, if_neg (by simp), if_neg (by simp)]; exact flat
  rw [if_pos c2, if_pos rfl]
  have lt : m < x.session.val.setting.n ↔ m.val < K.length := by rw [hx.2]; exact ⟨fun _ => by scalar_tac, fun _ => by scalar_tac⟩
  by_cases c : m.val < K.length
  swap
  · rw [if_neg (mt lt.1 c), if_neg (show ¬ (f.val = 2 ∧ true = true ∧ _) from fun y => c y.2.2)]; exact flat
  rw [if_pos (lt.2 c), if_pos ⟨c2, rfl, c⟩]
  refine spec_bind (second_len_spec hx.1.setting) fun a ha => ?_
  step as ⟨o, ho⟩
  rw [ha] at ho
  rw [show content (bytesOf v) (scopeOf K x).s.secondLen = _ from ho.symm]
  cases o <;> simp [heldOf, HeldGood, c]
omit [Lock] in
theorem cast_spec (U : Runs X S O R) {x} (hx : ScopeGood K x) {i : ext.Keys κ} {k} (hk : KeysAre i k S K (dig x.domain) sign)
    (finalize) (M : Slice U8) (hM : Small M.val) (body : Slice U8) (hb : Short body.val) (made : Option (alloc.vec.Vec U8))
    (h : ∀ y ∈ made, y.val.length = if finalize then (scopeOf K x).s.secondLen else (scopeOf K x).s.firstLen) :
    judge.Scope.cast i x k finalize M body made ⦃ r => (∀ y ∈ r, HeldGood y.2) ∧ r.map (fun y => (bytesOf y.1, heldOf y.2)) =
      (scopeOf K x).cast sign finalize (bytesOf M) (bytesOf body) (made.map ownedOf) ⦄ := by
  have := max_eq U.wide
  have z : 32 ≤ (scopeOf K x).s.firstLen ∧ 3310 + (scopeOf K x).s.firstLen ≤ 5756 ∧ 1 + (scopeOf K x).s.secondLen ≤ 5756 :=
    lens hx.1.setting.ok
  unfold Small at hM
  unfold judge.Scope.cast
  rcases made with _ | y
  · exact sign_spec hk body hb
  have l := h y rfl
  cases finalize <;> simp only [Bool.false_eq_true, if_false, if_true, lift, bind_tc_ok, arc_eq, session.Session.tab,
    Option.map_some, Scope.cast, Refine.RangeKeys.znew, Refine.RangeKeys.zref, to_vec_eq] at l ⊢
  · refine spec_bind (vto y 32#usize (by simp; omega)) fun q ⟨h3, l3⟩ => ?_
    refine spec_bind (statement_spec _ q M (by simp at l3; omega)) fun t ⟨h4, l4⟩ => ?_
    refine spec_bind (hk.sign t.deref (by simp at l3; simp [Short]; omega)) ?_
    rw [bytesOf, deref_val, h4, h3, bytes_take]
    rintro (_ | σ) ⟨h1, h2⟩ <;> erw [← h1]
    · simp
    simp only [branch_some, bind_tc_ok, as_ref_eq]
    refine spec_bind (of_spec _ σ _ (by simp [h2 σ rfl]; omega)) fun v hv => ?_
    simp [hv, salted_val, heldOf, HeldGood, h2 σ rfl, bytesOf, ownedOf]
  · refine spec_bind (of_spec _ _ _ (by simp [empty_val]; omega)) fun v hv => ?_
    simp [hv, signed_val, heldOf, HeldGood, bytesOf, ownedOf, empty_val]

end Refine.ChainLocked
