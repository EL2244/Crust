import MoulinProg.HearA
import MoulinProg.HearCode
import MoulinProg.OLateA
import MoulinProg.SSealA
/-! The values that claims name. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {s key : Vec} {st : Claim}

open Rd Seal
theorem lo_hi {a b : Place} {x y : Nat} (e : x = a.val ∧ y = b.val) : (if x < y then x else y) = (lo a b).val ∧ (if x < y then y else x) = (hi a b).val := by
  obtain ⟨rfl, rfl⟩ := e
  unfold lo hi
  by_cases c : a < b
  · rw [if_pos c, if_pos c, if_pos (show a.val < b.val from c), if_pos (show a.val < b.val from c)]; exact ⟨rfl, rfl⟩
  · rw [if_neg c, if_neg c, if_neg (show ¬ a.val < b.val from c), if_neg (show ¬ a.val < b.val from c)]; exact ⟨rfl, rfl⟩
theorem runhash_at (T : Tied O o) {v rid : Vec} {g : Y} {i j : Place} {a b : Nat} (e : a = i.val ∧ b = j.val) (hv : v.size = 192)
    (hk : key.size = 64 ∧ Bnd key 256) (hr : rid.toList = bytesOf g) :
    j_runhash.Does O [a, b] [v, key, rid] fun _ out => (out 0).size = 192 ∧ Bnd (out 0) 256 ∧
      (out 0).toList = (Spec.runHash o key.toList g i j).take 192 ∧ (slice (out 0) 0 64).toList = (Spec.runHash o key.toList g i j).take 64 := by
  have ba : a < 256 := e.1 ▸ i.isLt
  have bb : b < 256 := e.2 ▸ j.isLt
  have q := lo_hi e
  have q1 : (if a < b then a else b) < 256 := by split <;> omega
  have q2 : (if a < b then b else a) < 256 := by split <;> omega
  have sk := hk.1
  have sr := Seal.size_y hr
  vc_start
  vc
  have ey : y.toList = derive o key.toList (.run g (lo i j) (hi i j)) := by
    rw [xof_y, derive, show (KCall.run (K := K) g (lo i j) (hi i j)).len = 64 from rfl,
      ← Tied.take T (c := .key key.toList (.run g (lo i j) (hi i j))) (octs_of sk hk.2) rfl (by decide), slice3 (by simp), slice2 (by simp), hr]
    congr 1
    simp [rd_wr, input, encKeyed, le2, q.1, q.2]
  have w : Wf (.key y.toList (.rkHash g (lo i j) (hi i j))) := octs_of sz_y bnd_y
  have ev : v.toList = stream O .cshake (input (.key y.toList (.rkHash g (lo i j) (hi i j))) 0) 192 := by
    rw [xof_v, slice3 (by simp), slice2 (by simp), hr]
    congr 1
    simp [rd_wr, input, encKeyed, le2, q.1, q.2]
  rw [Spec.runHash, ← ey, ← Tied.take T w rfl (by decide), ← Tied.take T w rfl (by decide), toList_slice_zero, ev, take_stream (by decide)]
  exact ⟨sz_v, bnd_v, rfl, rfl⟩
theorem runhash_spec (T : Tied O o) {v r : Vec} {y : Y} {a b : Place} (hv : v.size = 192) (hk : key.size = 64 ∧ Bnd key 256) (hr : r.toList = bytesOf y) :
    j_runhash.Does O [a.val, b.val] [v, key, r] fun _ out => (out 0).size = 192 ∧ Bnd (out 0) 256 ∧
      (out 0).toList = (Spec.runHash o key.toList y a b).take 192 ∧ (slice (out 0) 0 64).toList = (Spec.runHash o key.toList y a b).take 64 :=
  runhash_at O T ⟨rfl, rfl⟩ hv hk hr
theorem slice_y {x : Nat} {y : Y} (h : Has s x (bytesOf y)) : (slice s x 64).toList = bytesOf y := by have := h.slice; rwa [hear_y] at this
theorem front_put {v u : Vec} {b : Bytes} {n : Nat} (hv : v.size = 192 ∧ Bnd v 256) (hu : u.size = n ∧ Bnd u 256) (hn : n ≤ 192) (e : u.toList = b) :
    (splice v 0 u).size = 192 ∧ Bnd (splice v 0 u) 256 ∧ (splice v 0 u).toList = b ++ v.toList.drop n := by
  refine ⟨size_splice.trans hv.1, hv.2.splice hu.2, ?_⟩
  rw [toList_splice (by omega), e, hu.1, List.take_zero, List.nil_append, Nat.zero_add]
/-- The places of a claim on a term. -/
theorem term_laid {nm y : Y} {i j : Place} {fp tau : Bytes} {p n : Nat} {x : FP} (h : Reads s ⟨nm, i, j, fp, .term y p n x, tau⟩) :
    s.size = 248 ∧ rd s 196 = p ∧ rd s 197 = n ∧ (slice s 198 5).toList = encZ [x] ∧ (slice s 203 45).toList = tau := by
  obtain ⟨-, -, -, -, -, -, -, b, c, z⟩ := h.laid
  have t : Octs 45 tau := h.1.2.1
  have k : (encP [x]).length = 5 := by rw [encP_one, length_le]
  have l : (p :: n :: encP [x]).length = 7 := by rw [List.length_cons, List.length_cons, k]
  dsimp only [tyRest] at b c z
  rw [l] at c z
  rw [has_cons, has_cons] at b
  have e1 := b.2.2.slice
  have e2 := c.slice
  rw [k, ← encZ_P] at e1
  rw [t.1] at e2 z
  exact ⟨z, b.1.2, b.2.1.2, e1, e2⟩
theorem hear_tab {l : List FP} {n : Nat} (h : l.length = n) : tab n (l.getD · 0) = l := List.ext_getElem (by simp [tab, h]) fun z h1 h2 => by
  simp [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem value_run (T : Tied O o) {v : Vec} (hv : v.size = 192 ∧ Bnd v 256) (hk : key.size = 64 ∧ Bnd key 256) (bs : Bnd s 256) (g : Reads s st)
    (f : st.Form) : j_value.Does O [] [v, key, s] fun _ out => (out 0).size = 192 ∧ Bnd (out 0) 256 ∧
      (out 0).toList = valueOf o key.toList st ++ v.toList.drop st.tau.length := by
  have fpr : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  obtain ⟨-, -, ei, ej, -, a, ey, b, -, z⟩ := g.laid
  have sz := g.facts.2.2.1
  have sv := hv.1
  have sk := hk.1
  replace ey := slice_y ey
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  cases ty <;> dsimp only [tyNo, tyY, tyRest, valueOf] at ei ej a ey b z ⊢
  case view y w =>
    have q : Octs 64 tau := g.1.2
    vc_start
    vc
    any_goals omega
    vc_call (vtag_run O T y j i w (Lang.zeros 64) key (slice s 132 64) _ _ _ ej ei (has_one.1 b).2 size_zeros sk hk.2 ey)
    vc
    rw [q.1]
    refine front_put hv ⟨by assumption, by assumption⟩ (by decide) ?_
    rw [← h_j_vtag.1, ← Tied.take T (c := .key t.toList (.thash y j i)) (octs_of sz_t h_j_vtag.2) rfl (by decide), xof_v', slice3 (by simp), slice2 (by simp), ey]
    refine congrArg (stream O .cshake · 64) ?_
    simp [rd_wr, input, encKeyed, le2, ei, ej]
  case echo y n u =>
    have q : Octs 32 tau := g.1.2.1
    have e := b.slice
    rw [show (encTn n ++ encV u).length = s.size - 228 by have := q.1; omega] at e
    clear z
    vc_start
    vc
    any_goals omega
    rw [q.1]
    refine front_put hv ⟨by assumption, by assumption⟩ (by decide) ?_
    rw [← Tied.take T (c := .key key.toList (.echo n j i y u)) ⟨octs_of sk hk.2, g.1.2.2⟩ rfl (by decide), xof_v', slice3 (by simp), slice2 (by simp), ey, e]
    refine congrArg (stream O .cshake · 32) ?_
    simp [rd_wr, input, encKeyed, le2, ei, ej]
  case run y =>
    have q : Octs 192 tau := g.1.2
    have d : v.toList.drop tau.length = [] := List.drop_eq_nil_of_le (by rw [length_toList', q.1]; omega)
    rw [d, List.append_nil]
    vc_start
    vc
    any_goals omega
    vc_call (runhash_at O T ⟨ei, ej⟩ sv hk ey)
    vc
    exact ⟨h_j_runhash.1, h_j_runhash.2.1, h_j_runhash.2.2.1⟩
  case term y p n u =>
    have q : Octs 45 tau := g.1.2.1
    obtain ⟨-, rfl, rfl, e, -⟩ := term_laid g
    vc_start
    vc
    any_goals omega
    vc_call (unpack_spec O Md.P (l := [u]) (n := 1) (a := Lang.zeros 1) size_zeros (show (slice s 198 5).size = _ by rw [size_slice (by omega), lenZ_P]; rfl)
      (Nat.le_refl _) (by rw [e]; exact List.prefix_refl _) (by decide))
    vc_call (term_at O T (y := u) (r := Lang.zeros 10) ⟨h_j_unpack.get (i := 0) (by decide), ei, ej⟩ size_zeros hk ey f.1 f.2.1)
    vc_call (pack_spec O Md.P h_j_term (show (slice v 0 45).size = _ by rw [size_slice (by omega), lenZ_P]; rfl) (by decide))
    vc
    rw [q.1]
    refine front_put hv ⟨by assumption, Pf.bnd_of_bytes h_j_pack (encZ_bytes _)⟩ (by decide) ?_
    rw [h_j_pack, hear_tab (term_len ..), encZ_P]
theorem value_spec (T : Tied O o) {v : Vec} (hv : v.size = 192 ∧ Bnd v 256) (hk : key.size = 64 ∧ Bnd key 256) (bs : Bnd s 256) (h : Reads s st)
    (f : st.Form) : j_value.Does O [] [v, key, s] fun _ out => (out 0).size = 192 ∧ Bnd (out 0) 256 ∧
      (out 0).toList = valueOf o key.toList st ++ v.toList.drop st.tau.length ∧
      (slice (out 0) 0 st.tau.length = slice s (s.size - st.tau.length) st.tau.length ↔ Agrees o key.toList st) :=
  (value_run O T hv hk bs h f).mono fun _ _ e => ⟨e.1, e.2.1, e.2.2, by
    have g := h.value (o := o) f key.toList
    rw [← Array.toList_inj, h.facts.2.2.2.2, toList_slice_zero, e.2.2, List.take_left' g.1, g.2]⟩
theorem printed_spec (T : Tied O o) (hk : key.size = 64 ∧ Bnd key 256) (bs : Bnd s 256) (h : Reads s st) :
    j_printed.Does O [] [key, s] fun r _ => r = bit (Printed o key.toList st) := by
  have l := h.laid
  have sz := h.facts.2.2.1
  have sk := hk.1
  have e := l.fp.slice
  rw [h.1.1.1] at e
  vc_start
  vc_call (runhash_at O T (v := Lang.zeros 192) ⟨l.i, l.j⟩ size_zeros hk (slice_y l.name))
  have bv := h_j_runhash.2.1
  vc
  rw [h_same]
  exact bit_congr (by rw [← Array.toList_inj, e, h_j_runhash.2.2.2]; exact eq_comm)
theorem ticketed_spec (T : Tied O o) {tk : Vec} (hk : key.size = 64 ∧ Bnd key 256) (bs : Bnd s 256) (h : Reads s st) (f : st.Form)
    (ht : tk.size = 32 * bit (rd s 131 = 3) ∧ Bnd tk 256) :
    j_ticketed.Does O [] [key, s, tk] fun r _ => r = bit (Ticketed o key.toList st tk.toList) := by
  have fpr : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  obtain ⟨-, -, ei, ej, -, a, ey, -, -, -⟩ := h.laid
  have sz := h.facts.2.2.1
  have sk := hk.1
  obtain ⟨st', bt⟩ := ht
  replace ey := slice_y ey
  obtain ⟨nm, i, j, fp, ty, tau⟩ := st
  cases ty <;> dsimp only [tyNo, tyY] at ei ej a ey
  case term y0 p n u =>
    obtain ⟨z8, rfl, rfl, e, e'⟩ := term_laid h
    have g := ten_spec.1 (show readTen tau ≠ [] from f.2.2)
    replace e' := e'.trans (g.2.symm.trans (encZ_P _).symm)
    rw [bit_pos a, Nat.mul_one] at st'
    vc_start
    vc_split
    any_goals omega
    vc_call (unpack_spec O Md.P (l := [u]) (n := 1) (a := Lang.zeros 1) size_zeros
      (show (slice s 198 5).size = _ by rw [size_slice (by omega), lenZ_P]; rfl) (Nat.le_refl _) (by rw [e]; exact List.prefix_refl _) (by decide))
    vc_call (unpack_spec O Md.P (l := readTen tau) (n := 10) (by first | exact size_zeros | exact size_slice (by simp))
      (show (slice s 203 45).size = _ by rw [size_slice (by omega), lenZ_P]; rfl) (Nat.le_of_eq g.1.symm) (by rw [e']; exact List.prefix_refl _) (by decide))
    have iy : IsV (splice (splice (Lang.zeros 11) 0 y'_0) 1 y') 11 ((u :: readTen tau).getD · 0) := ⟨by simp, fun z hz => by
      match z, hz with
      | 0, _ => rw [rd_splice_out (by omega), rd_splice_in (by omega) (by omega) (by simp)]; exact h_j_unpack_0.get (i := 0) (by decide)
      | z + 1, hz => rw [rd_splice_in (by omega) (by omega) (by simp; omega)]; exact h_j_unpack.get (i := z) (by omega)⟩
    vc_call (ticket_at O T (t := Lang.zeros 32) ⟨ei, ej⟩ size_zeros hk ey ⟨by rw [List.length_cons, g.1], iy⟩ ⟨bs _, bs _⟩)
    have b2 : Bnd t 256 := Pf.bnd_of_bytes h_j_ticket (take_bytes _ _)
    vc
    rw [h_same]
    refine bit_congr ?_
    first | rw [slice_all (by omega)] | skip
    rw [← Array.toList_inj, h_j_ticket]; exact eq_comm
  all_goals
    rw [bit_neg (by omega), Nat.mul_zero] at st'
    have b0 : Bnd #[] 256 := Bnd.of_lt (by decide) fun _ c => absurd c (Nat.not_lt_zero _)
    vc_start
    vc_split
    any_goals omega
    vc
    rw [h_same]
    exact bit_congr ⟨fun _ => trivial, fun _ => (Array.eq_empty_of_size_eq_zero (by first | exact size_zeros | exact Nat.le_zero.1 size_slice_le | rfl)).trans
      (Array.eq_empty_of_size_eq_zero st').symm⟩
end Threshold.JPf
