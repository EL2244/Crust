import Refine.Freshet.Proof.Game.Dealt.Laid
/-! # Where the parts of a dealt holding lie -/
noncomputable section
namespace Refine.Freshet.Dealt
open Common Rust Spec Code Classical Function _root_.Freshet
open Refine.RangeKeys.Spec (cut pack zeros packedLen)

theorem ofFn_bytesG (O : Oracles) (lab : String) (x : Bytes) (n : ℕ) : List.ofFn (fix n (bytesG O lab x n)) = bytesG O lab x n :=
  ofFn_fix _ _ List.length_ofFn
variable [Lock] {Y : Code.Setting} {m : Views.State Y.St} {T : Table} {i : Party Y} {o : Offsets Y}
theorem encs_append (u v : List F) : encs (u ++ v) = encs u ++ encs v := List.flatMap_append
theorem coeffs_length (r : F → F) : (coeffs Y r).length = Y.s.f + 1 := List.length_ofFn
theorem share_length (v : Share Y) : (List.ofFn v).length = 256 * Y.s.groups := by
  rw [List.length_ofFn, Nat.mul_comm]; rfl
theorem packed_length (v : Share Y) : (pack (.ofFn v)).length = Y.s.shareLen := by
  rw [Refine.RangeKeys.pack_length, share_length, packedLen, Spec.Setting.shareLen]; omega
/-- The shares of the keys, one after the other. -/
def keyList (m : Views.State Y.St) (i : Party Y) (o : Offsets Y) : List Fq :=
  (List.range Y.count).flatMap fun κ => .ofFn (keyShare m i o κ)
theorem keyList_length : (keyList m i o).length = 256 * Y.s.groups * Y.count := by
  rw [keyList, flat_length _ _ fun κ _ => share_length _, List.length_range]
/-- The rows and the columns of party i. -/
def rowAt (Φ : Fin 4 → F → F → F) (o : Offsets Y) (p : ℕ) (i : Party Y) (k : Fin 4) : List F :=
  coeffs Y (Φ k (Y.St.x i) + Locks.evalRow (o.row p k))
def columnAt (T : Table) (Φ : Fin 4 → F → F → F) (i : Party Y) (k : Fin 4) : List F := T.base.map fun b : ℕ => Φ k b (Y.St.x i)
theorem record_eq {p : ℕ} {Φ} (hΦ : (m.locks p).getD 0 = Φ) : record m i o T p =
    encs (rowAt Φ o p i 0 ++ rowAt Φ o p i 1 ++ rowAt Φ o p i 2) ++ encs (rowAt Φ o p i 3) ++
      encs (columnAt T Φ i 0 ++ columnAt T Φ i 1 ++ columnAt T Φ i 2) ++ encs (columnAt T Φ i 3) ++
      pack (.ofFn (nonceShare m i o T.bytes p)) := by
  have e : List.finRange 4 = [0, 1, 2, 3] := by decide
  simp only [record, hΦ, e, List.flatMap_cons, List.flatMap_nil, List.append_nil, encs_append, List.append_assoc, rowAt, columnAt]
end Refine.Freshet.Dealt

namespace Refine.Freshet.Code.Laid
open Common Rust Spec Dealt Classical Function _root_.Freshet
open Refine.Nilas (field)
open Refine.RangeKeys.Spec (cut pack zeros packedLen)
variable [Lock] {Y : Setting} {a : Rho × Mat} {m : Views.State Y.St} {T : Table} {i : Party Y} {o : Offsets Y} (h : Laid a m T)
include h
theorem count : T.terms.count = Y.count := by
  have e := h.table.1.2.2.1
  rw [h.s, h.terms] at e
  rw [h.terms]
  exact Except.ok.inj (e.symm.trans h.ok.2.2.2.2)
theorem views : T.terms.views = Y.views := by rw [h.terms]; rfl
theorem span : T.terms.span = Y.S.cap := by rw [h.terms]; rfl
theorem base_length : T.base.length = Y.s.t := h.s ▸ h.table.2.2.1
theorem column_length (Φ : Fin 4 → F → F → F) (k : Fin 4) : (columnAt T Φ i k).length = Y.s.t := by
  rw [columnAt, List.length_map, h.base_length]
theorem record_length (p : ℕ) : (record m i o T p).length = Y.s.recordLen := by
  have := h.ok.1.sizes.2.2.2.2.1
  simp only [record_eq rfl, List.length_append, encs_length, packed_length, h.column_length, rowAt, coeffs_length,
    Spec.Setting.recordLen]
  omega
theorem recordAt (p : ℕ) : T.recordAt p = 97 + Y.s.shareLen * Y.count + Y.s.recordLen * p := by
  rw [Table.recordAt, h.s, h.count]
theorem head_length : (holdingHead (i + 1) T.tab (.ofFn (Y.seed i)) (keyList m i o)).length = 97 + Y.s.shareLen * Y.count := by
  simp only [holdingHead, List.length_append, le_length, h.tab, List.length_ofFn, Refine.RangeKeys.pack_length, keyList_length,
    packedLen, Spec.Setting.shareLen, Nat.mul_assoc]
  omega
theorem dealt_length : (dealt m i o T).length = T.recordAt Y.views := by
  rw [h.recordAt, ← h.head_length (i := i) (o := o), dealt, List.length_append,
    flat_length _ _ fun p _ => h.record_length p, List.length_range]
  rfl
theorem drop_record {p : ℕ} (hp : p < Y.views) : ∃ z, (dealt m i o T).drop (T.recordAt p) = record m i o T p ++ z := by
  obtain ⟨z, e⟩ := drop_flat (record m i o T) (fun p _ => h.record_length p) hp []
  rw [List.append_nil] at e
  exact ⟨z, by rw [h.recordAt, ← List.drop_drop, dealt, ← keyList, List.drop_left' h.head_length, e]⟩
theorem tab_eq : cut (dealt m i o T) 1 64 = T.tab :=
  cut_of_drop (x := dealt m i o T) (a := 0) (b := 1) (u := le 1 (i + 1)) (by simp only [dealt, holdingHead, List.drop_zero, List.append_assoc]; rfl)
    (le_length ..) h.tab
theorem seed_eq : cut (dealt m i o T) 65 32 = .ofFn (Y.seed i) :=
  cut_of_drop (x := dealt m i o T) (a := 0) (b := 65) (u := le 1 (i + 1) ++ T.tab)
    (by simp only [dealt, holdingHead, List.drop_zero, List.append_assoc]; rfl)
    (by rw [List.length_append, le_length, h.tab]) List.length_ofFn
theorem key_share {κ : ℕ} (hκ : κ < Y.count) (j : Fin (Y.St.Gp * 256)) :
    (field 23 ((dealt m i o T).drop (97 + Y.s.shareLen * κ)) j : Fq) = keyShare m i o κ j := by
  have hj : j.val < 256 * Y.s.groups := (share_length (0 : Share Y)) ▸ List.length_ofFn.symm ▸ j.isLt
  have e : (dealt m i o T).drop 97 = pack (keyList m i o) ++ (List.range Y.views).flatMap (record m i o T) := by
    rw [dealt, holdingHead, List.append_assoc, List.drop_left' (by simp [h.tab])]; rfl
  have := Nat.mul_le_mul_left (256 * Y.s.groups) (Nat.succ_le_of_lt hκ)
  rw [← List.drop_drop, e, show Y.s.shareLen * κ = 23 * (32 * Y.s.groups * κ) by unfold Spec.Setting.shareLen; ring, field_drop,
    show 8 * (32 * Y.s.groups * κ) = 256 * Y.s.groups * κ by ring,
    field_pack _ _ (by rw [keyList_length]; rw [Nat.mul_succ] at this; omega), keyList,
    get_flat _ (fun κ _ => share_length _) hκ hj, getElem!_pos _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
theorem nonce_share {p : ℕ} (hp : p < Y.views) (j : Fin (Y.St.Gp * 256)) :
    (field 23 ((dealt m i o T).drop (T.recordAt (p + 1) - Y.s.shareLen)) j : Fq) = nonceShare m i o T.bytes p j := by
  obtain ⟨z, e⟩ := h.drop_record (i := i) (o := o) hp
  have := h.ok.1.sizes.2.2.2.2.1
  rw [show T.recordAt (p + 1) - Y.s.shareLen = T.recordAt p + 104 * (Y.s.n + 1) by
      rw [h.recordAt, h.recordAt, Nat.mul_succ, Spec.Setting.recordLen]; omega,
    ← List.drop_drop, e, record_eq rfl, List.append_assoc, List.drop_left' (by
      simp only [List.length_append, encs_length, h.column_length, rowAt, coeffs_length]; omega),
    field_pack _ _ (by rw [List.length_ofFn]; exact j.isLt), getElem!_pos _ _ (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]
/-- The parts that the two votes read. -/
theorem parts {p : ℕ} (hp : p < Y.views) {Φ} (hΦ : m.locks p = some Φ) {x : Holding} (hx : x.bytes = dealt m i o T) :
    x.parts T p 0 3 = .ok (rowAt Φ o p i 0 ++ rowAt Φ o p i 1 ++ rowAt Φ o p i 2,
        columnAt T Φ i 0 ++ columnAt T Φ i 1 ++ columnAt T Φ i 2) ∧
      x.parts T p 3 1 = .ok (rowAt Φ o p i 3, columnAt T Φ i 3) := by
  obtain ⟨z, e⟩ := h.drop_record (i := i) (o := o) hp
  rw [record_eq (Φ := Φ) (by rw [hΦ]; rfl)] at e
  have hr (k : Fin 4) : (rowAt Φ o p i k).length = Y.s.f + 1 := coeffs_length _
  have hc := h.column_length (i := i) Φ
  have l1 : (rowAt Φ o p i 0 ++ rowAt Φ o p i 1 ++ rowAt Φ o p i 2).length = (Y.s.f + 1) * 3 := by
    simp only [List.length_append, hr]; omega
  have l2 : (columnAt T Φ i 0 ++ columnAt T Φ i 1 ++ columnAt T Φ i 2).length = Y.s.t * 3 := by
    simp only [List.length_append, hc]; omega
  have l3 := hr 3
  have l4 := hc 3
  generalize rowAt Φ o p i 0 ++ rowAt Φ o p i 1 ++ rowAt Φ o p i 2 = R at e l1 ⊢
  generalize columnAt T Φ i 0 ++ columnAt T Φ i 1 ++ columnAt T Φ i 2 = C at e l2 ⊢
  generalize rowAt Φ o p i 3 = R' at e l3 ⊢
  generalize columnAt T Φ i 3 = C' at e l4 ⊢
  generalize pack _ = S at e
  have r (u w : Bytes) (v : List F) {b n : ℕ} (e' : encs R ++ encs R' ++ encs C ++ encs C' ++ S ++ z = u ++ encs v ++ w)
      (hb : u.length = b) (hn : v.length = n) : readElems (dealt m i o T) (T.recordAt p + b) n = .ok v :=
    readElems_ok.2 ⟨hn, (cut_of_drop (e.trans e') hb (by rw [encs_length, hn])).symm⟩
  have hl : Y.s.rowLen = 26 * (Y.s.f + 1) := rfl
  simp only [Holding.parts, hx, h.s, Nat.add_assoc (T.recordAt p)]
  rw [r [] (encs R' ++ encs C ++ encs C' ++ S ++ z) R (b := Y.s.rowLen * 0)
      (by simp only [List.append_assoc, List.nil_append]) rfl l1,
    r (encs R ++ encs R') (encs C' ++ S ++ z) C (b := Y.s.rowLen * 4 + 26 * Y.s.t * 0) (by simp only [List.append_assoc])
      (by simp only [List.length_append, encs_length]; omega) l2,
    r (encs R) (encs C ++ encs C' ++ S ++ z) R' (b := Y.s.rowLen * 3) (n := (Y.s.f + 1) * 1)
      (by simp only [List.append_assoc]) (by rw [encs_length]; omega) (by omega),
    r (encs R ++ encs R' ++ encs C) (S ++ z) C' (b := Y.s.rowLen * 4 + 26 * Y.s.t * 3) (n := Y.s.t * 1)
      (by simp only [List.append_assoc]) (by simp only [List.length_append, encs_length]; omega) (by omega)]
  exact ⟨rfl, rfl⟩

end Refine.Freshet.Code.Laid
