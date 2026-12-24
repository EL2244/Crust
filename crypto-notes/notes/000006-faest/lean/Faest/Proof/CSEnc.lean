import Faest.Proof.CSDefs
/-! The encryption constraints vanish exactly on the honest trace (byte level). -/
namespace Faest
namespace Enc

theorem tab_length {α : Type} (n : Nat) (f : Nat → α) : (tab n f).length = n := by simp [tab]

theorem tab_getD {α : Type} {n i : Nat} (f : Nat → α) (d : α) (h : i < n) : (tab n f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [tab] using h)]; simp [tab]

theorem tab_succ {α : Type} (n : Nat) (f : Nat → α) : tab (n + 1) f = tab n f ++ [f n] := by
  simp [tab, List.range_succ]

theorem tab_eq {α : Type} {n : Nat} {f : Nat → α} {l : List α} (d : α) (hl : l.length = n)
    (h : ∀ i, i < n → f i = l.getD i d) : tab n f = l := by
  apply List.ext_getElem (by simp [tab, hl])
  intro i h1 h2
  have := h i (hl ▸ h2)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
  simpa [tab] using this

theorem byte_surj (a : B8) : ∃ i, i < 256 ∧ a = byte i :=
  ⟨a.val.toNat, a.val.isLt, by cases a; simp [byte]⟩

def sqm (a t : B8) : B8 := t * t * a
def inv8 (a : B8) : B8 :=
  let t := sqm a (sqm a (sqm a (sqm a (sqm a (sqm a a))))); t * t

theorem pow254 (a : B8) : a ^ 254 = inv8 a := by simp only [inv8, sqm]; grind

theorem check1 : (List.range 256).all
    (fun i => decide (inv8 (inv8 (byte i)) = byte i)) = true := by decide +kernel
theorem check2 : (List.range 256).all (fun i => decide (invAffine (sboxAffine (byte i)) = byte i) &&
    decide (sboxAffine (invAffine (byte i)) = byte i)) = true := by decide +kernel

theorem inv8_inv8 (a : B8) : inv8 (inv8 a) = a := by
  obtain ⟨i, hi, rfl⟩ := byte_surj a
  simpa using List.all_eq_true.1 check1 i (List.mem_range.2 hi)

theorem aff_inv (a : B8) : invAffine (sboxAffine a) = a ∧ sboxAffine (invAffine a) = a := by
  obtain ⟨i, hi, rfl⟩ := byte_surj a
  simpa using List.all_eq_true.1 check2 i (List.mem_range.2 hi)

end Enc
open Enc

theorem invSbox_sbox (a : B8) : invSbox (sbox a) = a := by
  rw [invSbox, sbox_affine, (aff_inv _).1, pow254, pow254, inv8_inv8]

theorem sbox_invSbox (a : B8) : sbox (invSbox a) = a := by
  rw [invSbox, sbox_affine, pow254, pow254, inv8_inv8, (aff_inv _).2]

theorem invShiftRowsB_length (N : Nat) (s : List B8) : (invShiftRowsB N s).length = 4 * N :=
  tab_length _ _
theorem mixColumns_length (N : Nat) (s : List B8) : (mixColumns N s).length = 4 * N := tab_length _ _
theorem subShift_length (N : Nat) (s : List B8) : (subShift N s).length = 4 * N := tab_length _ _
theorem addBytes_length (a b : List B8) : (addBytes a b).length = min a.length b.length := by
  simp [addBytes]
theorem roundKey_length {α : Type} {N m j : Nat} {k : List α} (hk : k.length = 4 * N * m) (hj : j < m) :
    (roundKey N k j).length = 4 * N := by
  have : 4 * N * (j + 1) ≤ 4 * N * m := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_succ] at this
  simp only [roundKey, List.length_take, List.length_drop, hk]; omega

theorem shiftRows_invShiftRowsB {N : Nat} (hN : N = 4 ∨ N = 6 ∨ N = 8) {s : List B8}
    (hs : s.length = 4 * N) : shiftRows 0 N (invShiftRowsB N s) = s := by
  apply tab_eq 0 hs
  intro i hi
  unfold invShiftRowsB
  rw [tab_getD]
  · congr 1
    rcases hN with rfl | rfl | rfl <;> revert i <;> decide
  · rcases hN with rfl | rfl | rfl <;> omega

theorem invShiftRowsB_shiftRows {N : Nat} (hN : N = 4 ∨ N = 6 ∨ N = 8) {s : List B8}
    (hs : s.length = 4 * N) : invShiftRowsB N (shiftRows 0 N s) = s := by
  apply tab_eq 0 hs
  intro i hi
  unfold shiftRows
  rw [tab_getD]
  · congr 1
    rcases hN with rfl | rfl | rfl <;> revert i <;> decide
  · rcases hN with rfl | rfl | rfl <;> omega

theorem addBytes_zero_iff {a b : List B8} (h : a.length = b.length) :
    (∀ c ∈ addBytes a b, c = 0) ↔ a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [addBytes]
    | cons _ _ => simp at h
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b =>
      have := ih (b := b) (by simpa using h)
      simp only [addBytes, List.zipWith_cons_cons, List.forall_mem_cons, List.cons.injEq,
        GF.add_eq_zero_iff] at this ⊢
      rw [this]

theorem addBytes_cancel {a b : List B8} (h : a.length = b.length) : addBytes (addBytes a b) b = a := by
  induction a generalizing b with
  | nil => simp [addBytes]
  | cons x a ih => cases b with
    | nil => simp at h
    | cons y b =>
      have := ih (b := b) (by simpa using h)
      simp only [addBytes, List.zipWith_cons_cons] at this ⊢
      rw [this, GF.add_assoc, GF.add_self, GF.add_zero]

theorem flatten_tab_length {α : Type} {B : Nat} (m : Nat) {f : Nat → List α}
    (h : ∀ r, r < m → (f r).length = B) : (tab m f).flatten.length = B * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tab_succ, List.flatten_append, List.length_append, ih fun r hr => h r (by omega)]
    simp [h m (by omega), Nat.mul_succ]

theorem flatten_tab_block {α : Type} {B : Nat} (m : Nat) {f : Nat → List α}
    (h : ∀ r, r < m → (f r).length = B) {j : Nat} (hj : j < m) :
    ((tab m f).flatten.drop (B * j)).take B = f j := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hl := flatten_tab_length m (f := f) fun r hr => h r (by omega)
    rw [tab_succ, List.flatten_append]
    by_cases e : j = m
    · subst e
      rw [List.drop_left' hl]
      simp [List.take_of_length_le (Nat.le_of_eq (h j hj))]
    · have hj' : j < m := by omega
      have : B * (j + 1) ≤ B * m := Nat.mul_le_mul_left _ hj'
      rw [Nat.mul_succ] at this
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
      exact ih (fun r hr => h r (by omega)) hj'

theorem flatten_tab_blocks {α : Type} {B : Nat} (m : Nat) (w : List α) :
    (tab m fun j => (w.drop (B * j)).take B).flatten = w.take (B * m) := by
  induction m with
  | zero => simp [tab]
  | succ m ih => rw [tab_succ, List.flatten_append, ih, Nat.mul_succ, List.take_add]; simp

theorem tab_congr {α : Type} {n : Nat} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    tab n f = tab n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem eq_flatten_tab_iff {α : Type} {B m : Nat} {f : Nat → List α} {w : List α}
    (h : ∀ r, r < m → (f r).length = B) (hw : w.length = B * m) :
    w = (tab m f).flatten ↔ ∀ j, j < m → (w.drop (B * j)).take B = f j := by
  constructor
  · rintro rfl j hj; exact flatten_tab_block m h hj
  · intro e
    rw [← tab_congr e, flatten_tab_blocks, List.take_of_length_le (Nat.le_of_eq hw)]

theorem forall_mem_flatten_tab {α : Type} {P : α → Prop} {m : Nat} {f : Nat → List α} :
    (∀ c ∈ (tab m f).flatten, P c) ↔ ∀ r, r < m → ∀ c ∈ f r, P c := by
  simp only [tab, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · intro h r hr c hc; exact h c ⟨_, ⟨r, hr, rfl⟩, hc⟩
  · rintro h c ⟨_, ⟨r, hr, rfl⟩, hc⟩; exact h r hr c hc

theorem invStep_iff {N : Nat} (hN : N = 4 ∨ N = 6 ∨ N = 8) {m x : List B8} (hm : m.length = 4 * N)
    (hx : x.length = 4 * N) : (invShiftRowsB N m).map invSbox = x ↔ m = subShift N x := by
  constructor
  · rintro rfl
    simp only [subShift, List.map_map, Function.comp_def, sbox_invSbox, List.map_id']
    rw [shiftRows_invShiftRowsB hN hm]
  · rintro rfl
    rw [subShift, invShiftRowsB_shiftRows hN (by simpa using hx)]
    simp only [List.map_map, Function.comp_def, invSbox_sbox, List.map_id']

theorem encrypt_length {N R : Nat} {k : List B8} (inp : List B8) (hk : k.length = 4 * N * (R + 1)) :
    (encrypt N R k inp).length = 4 * N := by
  rw [encrypt, addBytes_length, subShift_length, roundKey_length hk (by omega), Nat.min_self]

namespace OWF
variable {p : OWF} {inp out w k : List B8}

theorem trace_length (p : OWF) (k inp : List B8) :
    (p.trace k inp).length = 4 * p.Nst * (p.R / 2 - 1) :=
  flatten_tab_length _ fun _ _ => subShift_length _ _

theorem encMidB_length (h : p.EncLen inp out w k) {r : Nat} (hr : r < p.R / 2) :
    (p.encMidB out w k r).length = 4 * p.Nst := by
  unfold encMidB
  split
  · rw [addBytes_length, h.out, roundKey_length h.k (by omega), Nat.min_self]
  · exact roundKey_length h.w (by omega)

theorem fwd_length (h : p.EncLen inp out w k) (s : List B8) {r : Nat} (hr : r < p.R / 2) :
    (addBytes (mixColumns p.Nst s) (roundKey p.Nst k (2 * r + 1))).length = 4 * p.Nst := by
  rw [addBytes_length, mixColumns_length, roundKey_length h.k (by omega), Nat.min_self]

theorem encCstrB_length (h : p.EncLen inp out w k) :
    (p.encCstrB inp out w k).length = 4 * p.Nst * (p.R / 2) :=
  flatten_tab_length _ fun r hr => by
    rw [addBytes_length, fwd_length h _ hr, List.length_map, invShiftRowsB_length, Nat.min_self]

theorem encCstrB_zero_iff (h : p.EncLen inp out w k) :
    (∀ c ∈ p.encCstrB inp out w k, c = 0) ↔ ∀ r, r < p.R / 2 → p.encMidB out w k r =
      subShift p.Nst (addBytes (mixColumns p.Nst (subShift p.Nst (p.encStateB inp out w k r)))
        (roundKey p.Nst k (2 * r + 1))) := by
  unfold encCstrB
  rw [forall_mem_flatten_tab]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [addBytes_zero_iff (by rw [fwd_length h _ hr, List.length_map, invShiftRowsB_length]),
    invStep_iff h.nst (encMidB_length h hr) (fwd_length h _ hr)]

theorem encStateB_eq {r : Nat} (H : ∀ j, j < r →
    p.encMidB out w k j = subShift p.Nst (roundState p.Nst k inp (2 * j + 1))) :
    p.encStateB inp out w k r = roundState p.Nst k inp (2 * r) := by
  cases r with
  | zero => rfl
  | succ r => rw [encStateB, H r (by omega)]; rfl

theorem encCstrB_zero_iff' (h : p.EncLen inp out w k) :
    (∀ c ∈ p.encCstrB inp out w k, c = 0) ↔ ∀ r, r < p.R / 2 →
      p.encMidB out w k r = subShift p.Nst (roundState p.Nst k inp (2 * r + 1)) := by
  rw [encCstrB_zero_iff h]
  constructor
  · intro H r
    induction r using Nat.strongRecOn with
    | _ r ih =>
      intro hr
      rw [H r hr, encStateB_eq fun j hj => ih j hj (by omega)]; rfl
  · intro H r hr
    rw [H r hr, encStateB_eq fun j hj => H j (by omega)]; rfl

theorem enc_iff (h : p.EncLen inp out w k) :
    (∀ c ∈ p.encCstrB inp out w k, c = 0) ↔
      (w = p.trace k inp ∧ out = encrypt p.Nst p.R k inp) := by
  have hR := h.r
  have hlast : 2 * (p.R / 2 - 1) + 1 = p.R - 1 := by omega
  have hk : (roundKey p.Nst k p.R).length = 4 * p.Nst := roundKey_length h.k (by omega)
  rw [encCstrB_zero_iff' h, trace, eq_flatten_tab_iff (fun _ _ => subShift_length _ _) h.w]
  constructor
  · intro H
    refine ⟨fun j hj => ?_, ?_⟩
    · have := H j (by omega)
      rwa [encMidB, ite_eq_right (by omega)] at this
    · have := H (p.R / 2 - 1) (by omega)
      rw [encMidB, ite_eq_left rfl, hlast] at this
      rw [encrypt, ← this, addBytes_cancel (by rw [h.out, hk])]
  · rintro ⟨H, ho⟩ r hr
    unfold encMidB
    split
    · next e => rw [ho, e, hlast, encrypt, addBytes_cancel (by rw [subShift_length, hk])]
    · exact H r (by omega)

end OWF
end Faest
