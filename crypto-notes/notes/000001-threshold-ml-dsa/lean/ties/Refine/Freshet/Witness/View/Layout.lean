import Refine.Freshet.Proof.Game.Dealt.Lists
/-! # A holding written from its parts is read back -/
noncomputable section
namespace Refine.Freshet.View
open Common Rust Spec Dealt Classical
open Refine.Nilas (field)
open Refine.RangeKeys.Spec (cut pack zeros packedLen)
variable [Lock]

set_option maxRecDepth 4000 in
/-- The seed, the shares of keys and nonces, and four rows and four columns for each view. -/
structure Parts (s : Setting) where (seed : Bytes) (key nonce : ℕ → Vec s.groups Fq) (row column : ℕ → Fin 4 → List F)
namespace Parts
variable {T : Table} (P : Parts T.s) {me : ℕ}
def record (p : ℕ) : Bytes :=
  encs ((List.finRange 4).flatMap (P.row p)) ++ encs ((List.finRange 4).flatMap (P.column p)) ++ pack (.ofFn (P.nonce p))
def keys : List Fq := (List.range T.terms.count).flatMap fun κ => .ofFn (P.key κ)
def bytes (me : ℕ) : Bytes := holdingHead me T.tab P.seed P.keys ++ (List.range T.terms.views).flatMap P.record
/-- The parts have their lengths. -/
structure Fit : Prop where
  (ok : T.s.Ok) (tab : T.tab.length = 64) (seed : P.seed.length = 32) (row : ∀ p k, (P.row p k).length = T.s.f + 1)
  (column : ∀ p k, (P.column p k).length = T.s.t)
variable {P}
omit [Lock] in
theorem share_length (v : Vec T.s.groups Fq) : (List.ofFn v).length = 256 * T.s.groups := by rw [List.length_ofFn, Nat.mul_comm]
omit [Lock] in
theorem packed_length {v : List Fq} (h : v.length = 256 * T.s.groups) : (pack v).length = T.s.shareLen := by
  rw [Refine.RangeKeys.pack_length, h, packedLen, Setting.shareLen]; omega
theorem keys_length : P.keys.length = 256 * T.s.groups * T.terms.count := by
  rw [keys, flat_length _ _ fun κ _ => share_length _, List.length_range]
theorem record_eq (p : ℕ) : P.record p = encs (P.row p 0 ++ P.row p 1 ++ P.row p 2) ++ encs (P.row p 3) ++
    encs (P.column p 0 ++ P.column p 1 ++ P.column p 2) ++ encs (P.column p 3) ++ pack (.ofFn (P.nonce p)) := by
  have e : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp only [record, e, List.flatMap_cons, List.flatMap_nil, List.append_nil, encs, List.flatMap_append, List.append_assoc]

namespace Fit
variable (h : P.Fit)
include h
theorem record_length (p : ℕ) : (P.record p).length = T.s.recordLen := by
  have := h.ok.sizes.2.2.2.2.1
  simp only [record_eq, List.length_append, encs_length, packed_length (share_length _), h.row, h.column, Setting.recordLen]
  omega
theorem head_length : (holdingHead me T.tab P.seed P.keys).length = 97 + T.s.shareLen * T.terms.count := by
  simp only [holdingHead, List.length_append, le_length, h.tab, h.seed, Refine.RangeKeys.pack_length, keys_length, packedLen,
    Setting.shareLen, Nat.mul_assoc]
  omega
theorem load (hm : me ∈ T.s.parties) : load T (P.bytes me) =
    .ok ⟨me, T.tab, P.bytes me, .replicate T.terms.views (zeros 64), .replicate T.terms.views (zeros 64)⟩ := by
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  have hn := h.ok.2
  have e : (P.bytes me)[0]!.val = me := by
    have : (P.bytes me)[0]! = Fin.ofNat 256 me := by simp [bytes, holdingHead, le]
    rw [this]
    exact Nat.mod_eq_of_lt (by omega)
  have l : (P.bytes me).length = T.recordAt T.terms.views := by
    rw [bytes, List.length_append, h.head_length, flat_length _ _ fun p _ => h.record_length p, List.length_range]; rfl
  have t : cut (P.bytes me) 1 64 = T.tab := cut_of_drop (x := P.bytes me) (a := 0) (b := 1) (u := le 1 me)
    (by simp only [bytes, holdingHead, List.drop_zero, List.append_assoc]; rfl) (le_length ..) h.tab
  rw [Spec.load, if_neg, if_neg (not_not.2 t), e]
  rw [e]
  exact not_or.2 ⟨not_not.2 l, not_or.2 ⟨fun c => (by rw [c] at e; cases e; omega), by omega⟩⟩
theorem drop_record {p : ℕ} (hp : p < T.terms.views) : ∃ z, (P.bytes me).drop (T.recordAt p) = P.record p ++ z := by
  obtain ⟨z, e⟩ := drop_flat P.record (fun p _ => h.record_length p) hp []
  rw [List.append_nil] at e
  exact ⟨z, by rw [Table.recordAt, ← List.drop_drop, bytes, List.drop_left' h.head_length, e]⟩
theorem key_share {κ : ℕ} (hκ : κ < T.terms.count) : shareAt (P.bytes me) (97 + T.s.shareLen * κ) _ = P.key κ := by
  funext j
  have hj : j.val < 256 * T.s.groups := j.isLt.trans_eq (Nat.mul_comm ..)
  have e : (P.bytes me).drop 97 = pack P.keys ++ (List.range T.terms.views).flatMap P.record := by
    rw [bytes, holdingHead, List.append_assoc, List.drop_left' (by simp [h.tab, h.seed])]
  have := Nat.mul_le_mul_left (256 * T.s.groups) (Nat.succ_le_of_lt hκ)
  rw [shareAt, ← List.drop_drop, e, show T.s.shareLen * κ = 23 * (32 * T.s.groups * κ) by unfold Setting.shareLen; ring, field_drop,
    show 8 * (32 * T.s.groups * κ) = 256 * T.s.groups * κ by ring,
    field_pack _ _ (by rw [keys_length]; rw [Nat.mul_succ] at this; omega), keys,
    get_flat _ (fun κ _ => share_length _) hκ hj, getElem!_pos _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
theorem nonce_share {p : ℕ} (hp : p < T.terms.views) :
    shareAt (P.bytes me) (T.recordAt (p + 1) - T.s.shareLen) _ = P.nonce p := by
  funext j
  obtain ⟨z, e⟩ := h.drop_record (me := me) hp
  have := h.ok.sizes.2.2.2.2.1
  rw [shareAt, show T.recordAt (p + 1) - T.s.shareLen = T.recordAt p + 104 * (T.s.n + 1) by
      rw [Table.recordAt, Table.recordAt, Nat.mul_succ, Setting.recordLen]; omega,
    ← List.drop_drop, e, record_eq, List.append_assoc, List.drop_left' (by
      simp only [List.length_append, encs_length, h.column, h.row]; omega),
    field_pack _ _ (by rw [List.length_ofFn]; exact j.isLt), getElem!_pos _ _ (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]
/-- The parts that the two votes read. -/
theorem parts {p : ℕ} (hp : p < T.terms.views) {x : Holding} (hx : x.bytes = P.bytes me) :
    x.parts T p 0 3 = .ok (P.row p 0 ++ P.row p 1 ++ P.row p 2, P.column p 0 ++ P.column p 1 ++ P.column p 2) ∧
      x.parts T p 3 1 = .ok (P.row p 3, P.column p 3) := by
  obtain ⟨z, e⟩ := h.drop_record (me := me) hp
  rw [record_eq] at e
  have r (u w : Bytes) (v : List F) {b n : ℕ} (e' : (P.bytes me).drop (T.recordAt p) = u ++ encs v ++ w)
      (hb : u.length = b) (hn : v.length = n) : readElems (P.bytes me) (T.recordAt p + b) n = .ok v :=
    readElems_ok.2 ⟨hn, (cut_of_drop e' hb (by rw [encs_length, hn])).symm⟩
  have hl : T.s.rowLen = 26 * (T.s.f + 1) := rfl
  simp only [Holding.parts, hx, Nat.add_assoc (T.recordAt p)]
  rw [r [] _ _ (b := T.s.rowLen * 0) (by simp only [e, List.append_assoc, List.nil_append]; rfl) rfl
      (by simp only [List.length_append, h.row]; omega),
    r (encs _ ++ encs _) _ _ (b := T.s.rowLen * 4 + 26 * T.s.t * 0) (by simp only [e, List.append_assoc]; rfl)
      (by simp only [List.length_append, encs_length, h.row]; omega) (by simp only [List.length_append, h.column]; omega),
    r (encs _) _ _ (b := T.s.rowLen * 3) (n := (T.s.f + 1) * 1) (by simp only [e, List.append_assoc]; rfl)
      (by simp only [List.length_append, encs_length, h.row]; omega) (by rw [h.row]; omega),
    r (encs _ ++ encs _ ++ encs _) _ _ (b := T.s.rowLen * 4 + 26 * T.s.t * 3) (n := T.s.t * 1)
      (by simp only [e, List.append_assoc]; rfl) (by simp only [List.length_append, encs_length, h.row, h.column]; omega)
      (by rw [h.column]; omega)]
  simp only [List.append_assoc]
  exact ⟨rfl, rfl⟩
end Fit
end Parts

end Refine.Freshet.View
