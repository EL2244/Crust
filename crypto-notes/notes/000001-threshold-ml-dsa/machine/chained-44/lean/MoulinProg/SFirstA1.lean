import MoulinProg.SKeyed
import MoulinProg.SSealA
import Kem.Spec
/-! The pair key, and rows of a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
open Seal
namespace First

theorem rows (a : Vec) (o m n : Nat) : (slice a o (m * n)).toList = (List.range n).flatMap fun k => (slice a (o + m * k) m).toList := by
  induction n with
  | zero => simp [toList_slice]
  | succ n ih => rw [Nat.mul_succ, toList_slice_add, ih, flatMap_range_succ]
theorem slice_y {a : Vec} {o : Nat} (b : Bnd a 256) (h : o + 64 ≤ a.size) : (slice a o 64).toList = bytesOf (yAt a.toList o) :=
  Pf.bytesOf_fin b h
theorem rows_y {a : Vec} {o n : Nat} (b : Bnd a 256) (h : o + 64 * n ≤ a.size) :
    (slice a o (64 * n)).toList = flatY (tab n fun k => yAt a.toList (o + 64 * k)) := by
  rw [rows, flatY, tab, List.flatMap_map]
  refine Basics.flatMap_congr fun k hk => slice_y b ?_
  have := List.mem_range.1 hk
  omega
theorem rows_cut (a : Vec) (o m n : Nat) : (slice a o (m * n)).toList = (tab n fun k => cut a.toList (o + m * k) m).flatten := by
  rw [rows, tab, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun k _ => toList_slice
theorem same_y {a b : Vec} {y z : Y} (ha : a.toList = bytesOf y) (hb : b.toList = bytesOf z) : a = b ↔ z = y := by
  rw [← Array.toList_inj, ha, hb]
  exact ⟨fun e => (E2E.PF.bytesOf_inj e).symm, fun e => by rw [e]⟩
theorem key32_bytes {b : Bytes} (h : b.length = 32) (hb : IsBytes b) : bytesOf (key32 b) = b := by
  apply List.ext_getElem (by simp [bytesOf, h])
  intro i h1 h2
  simp only [bytesOf, key32, List.getElem_map, List.getElem_finRange, Fin.val_ofNat, Fin.val_cast]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  exact Nat.mod_eq_of_lt (hb _ (List.getElem_mem h2))
theorem le64 {d : Nat} (h : d < 2 ^ 64) : Moulin.le 64 d = Moulin.le 8 d ++ List.replicate 56 0 := by
  have e : Moulin.le 64 d = Moulin.le 8 d ++ (List.range 56).map fun i => d / 256 ^ (8 + i) % 256 := by
    rw [Moulin.le, Moulin.le, tab, tab, show 64 = 8 + 56 from rfl, List.range_add, List.map_append, List.map_map]; rfl
  rw [e]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp, fun x hx => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (by
    rw [show 2 ^ 64 = 256 ^ 8 by decide]; exact Nat.pow_le_pow_right (by decide) (by omega)))]
def cxBytes' (cx : Nat ⊕ Y) : Bytes := cx.elim (fun d => 0 :: Moulin.le 64 d) (1 :: bytesOf ·)
theorem pairkey_run {o : Ops} (T : Tied O o) (i j : Place) (c : Nat ⊕ Y) (k a b cx lo hi : Vec) (x1 x2 : Nat) (e1 : x1 = i.val) (e2 : x2 = j.val)
    (hk : k.size = 64) (ha : a.size = 32) (ba : Bnd a 256) (hb : b.size = 32) (bb : Bnd b 256) (hc : cx.size = 65) (ec : cx.toList = cxBytes' c)
    (wc : ∀ d, c = .inl d → d < 2 ^ 64) (hl : lo.size = 1088) (bl : Bnd lo 256) (hh : hi.size = 1088) (bh : Bnd hi 256) :
    j_pairkey.Does O [x1, x2] [k, a, b, cx, lo, hi] fun _ out => (out 0).toList = pairKey o a.toList b.toList i j c lo.toList hi.toList ∧
      Bnd (out 0) 256 := by
  have h1 := i.isLt
  have h2 := j.isLt
  vc_start
  vc
  have ek : k.toList = (o.ro (.key a.toList (.pair i j c lo.toList hi.toList))).take 64 := by
    rw [xof_k, ← Tied.take T (c := .key a.toList (.pair i j c lo.toList hi.toList)) ⟨octs_of ha ba, wc, octs_of hl bl, octs_of hh bh⟩ rfl
      (by decide), slice3 (by simp), slice2 (by simp), ec]
    congr 1
    simp [rd_wr, input, encKeyed, le2, e1, e2, cxBytes']
  have eu : u.toList = (o.ro (.key b.toList (.pair j i c lo.toList hi.toList))).take 64 := by
    rw [xof_u, ← Tied.take T (c := .key b.toList (.pair j i c lo.toList hi.toList)) ⟨octs_of hb bb, wc, octs_of hl bl, octs_of hh bh⟩ rfl
      (by decide), slice3 (by simp), slice2 (by simp), ec]
    congr 1
    simp [rd_wr, input, encKeyed, le2, e1, e2, cxBytes']
  have ekm := toList_eq_map (a := k) (n := 64) (by omega)
  vc_for Fill k k₀ (fun t => rd k₀ t ^^^ rd u t) t
  · exact Fill.start
  · have b1 := bnd_k t
    have b2 := bnd_u t
    have b3 := inv.here
    have b4 := xor_lt b1 b2
    vc
    exact inv.wr (by omega) (by rw [b3])
  · vc
    refine ⟨?_, inv.bnd bnd_k fun t _ => xor_lt (bnd_k t) (bnd_u t)⟩
    rw [(inv.is (by omega)).toList, pairKey, ← ek, ← eu, xorB, toList_eq_map (n := 64) (a := u) (by omega),
      ekm, List.zipWith_map, List.zipWith_self]
theorem band {p q : Prop} {_ : Decidable p} {_ : Decidable q} {_ : Decidable (p ∧ q)} : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem pk_slice (a : Vec) (j : Place) : pkAt a j = (slice a (1312 + 64 * j.val) 64).toList := toList_slice.symm
theorem pk_same {a y : Vec} {j : Place} (ha : a.size = 67872) (hy : y.size = 64) : pkAt (splice a (1312 + 64 * j.val) y) j = y.toList := by
  have := j.isLt
  rw [pk_slice, slice_splice_same hy (by omega)]
theorem pk_other {a y : Vec} {j k : Place} (hy : y.size = 64) (ne : k ≠ j) : pkAt (splice a (1312 + 64 * j.val) y) k = pkAt a k := by
  have : k.val ≠ j.val := fun e => ne (Fin.ext e)
  rw [pk_slice, pk_slice, slice_splice_out (by omega)]
theorem next_at {α β : Type} {l : List α} {j : α} {cts : List (α × β)} (h : l ++ [j] <+: cts.map (·.1)) (nd : (cts.map (·.1)).Nodup) :
    (∃ z, cts[l.length]? = some z ∧ z.1 = j) ∧ j ∉ l ∧ l.length < cts.length ∧ ∀ (n : Nat) z, cts[n]? = some z → n < l.length → z.1 ∈ l := by
  obtain ⟨r, hr⟩ := h
  have get : ∀ n : Nat, (cts[n]?).map (·.1) = (l ++ [j] ++ r)[n]? := fun n => by rw [hr, List.getElem?_map]
  have ln : l.length < cts.length := by have := congrArg List.length hr; simp at this; omega
  refine ⟨⟨cts[l.length], List.getElem?_eq_getElem ln, ?_⟩, fun m => ?_, ln, fun n z e hn => ?_⟩
  · have := get l.length
    rw [List.getElem?_eq_getElem ln] at this
    simpa using this
  · rw [← hr, List.append_assoc] at nd
    exact (List.nodup_append.1 nd).2.2 j m j (by simp) rfl
  · have := get n
    rw [e, List.append_assoc, List.getElem?_append_left hn] at this
    exact List.mem_of_getElem? this.symm
end First
end Threshold.JPf
