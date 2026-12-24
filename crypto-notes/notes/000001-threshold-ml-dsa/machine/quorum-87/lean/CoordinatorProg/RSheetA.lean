import CoordinatorProg.RBase
import MoulinProg.OOpen
import MoulinProg.SAdm
import Honest.BRead
/-! What a sheet says of its bytes. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem sh_rows {f : Nat → Bytes} {c y : Nat} (hf : ∀ t, (f t).length = c) (hy : y ≤ a.size) :
    ∀ N, Has a y ((List.range N).flatMap f) ↔ ∀ t, t < N → Has a (y + c * t) (f t)
  | 0 => ⟨fun _ => nofun, fun _ => has_none hy⟩
  | N + 1 => by
    rw [flatMap_range_succ, has_append, sh_rows hf hy N, len_rows, forall_lt_succ']
where len_rows {N : Nat} : ((List.range N).flatMap f).length = c * N := by rw [JPf.length_flat fun t _ => hf t, List.length_range]
theorem sh_word {y v : Nat} (ba : Bnd a 256) (hv : v < 8380417) (hy : y + 4 ≤ a.size) : Has a y (le 4 v) ↔ Num.le a.toList y 4 = v := by
  rw [← le_slice_zero (n := 4) (Nat.le_refl _)]
  refine ⟨fun g => ?_, fun g => Has.of_slice' hy ?_⟩
  · have := g.slice
    rw [JPf.length_le] at this
    exact (num_le_of this (by omega)).2.2
  · have l : (slice a y 4).toList.length = 4 := size_slice hy
    rw [← g, le_num (fun _ m => ba.slice.mem m) (by omega), List.take_of_length_le (by omega)]
/-- The rows of commitments. -/
noncomputable def rowsOf (s : Sheet) : Bytes := (List.range s.n).flatMap fun j => (tab 2048 fun m => le 4 (s.w j m).val).flatten
theorem sh_len (j : Nat) : (tab 2048 fun m => le 4 (s.w j m).val).flatten.length = 8192 := by
  rw [tab, ← List.flatMap_def, JPf.length_flat fun t _ => JPf.length_le 4 _, List.length_range]
theorem sh_w (bb : Bnd b 256) (hy : 2732 + 8192 * s.n ≤ b.size) : Has b 2732 (rowsOf s) ↔ ∀ j, j < s.n → Wd 4 b (2732 + 8192 * j) 2048 (s.w j) := by
  rw [rowsOf, sh_rows sh_len (by omega)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [tab, ← List.flatMap_def, sh_rows (fun _ => JPf.length_le 4 _) (by omega), Wd, and_iff_right (by omega)]
  exact forall_congr' fun t => forall_congr' fun ht => sh_word bb (valQ_lt _) (by omega)
/-- The places of the parts of a sheet. -/
structure Parts (s : Sheet) (a b : Vec) : Prop where
  n : 1 ≤ s.n ∧ s.n ≤ 3 ∧ s.I.length = s.n + 1 ∧ a.size = 34 + 2 * s.n ∧ b.size = 2732 + 8192 * s.n + s.S.length
  ms : (slice a 0 32).toList = s.ms
  I : (slice a 32 (2 * s.n + 2)).toList = s.I.flatMap (le 2) ∧ codesOf (slice a 32 (2 * s.n + 2)).toList = s.I ∧ Shape s.I ∧ phNo s.I < 24
  pk : (slice b 0 2592).toList = s.k.pk
  head : rd b 2600 = s.T ∧ rd b 2601 = 192 + s.f ∧ 1 ≤ s.f ∧ 2 * s.f < s.S.length ∧ rd b 2602 ≤ 128 ∧ s.S.length ≤ 128 ∧
    s.need = max (max s.T (2 * s.f + 1)) ((s.S.length + rd b 2603 + 1) / 2)
  ys : (slice b 2604 64).toList = bytesOf s.rid ∧ (slice b 2668 64).toList = bytesOf s.th
  w : ∀ j, j < s.n → Wd 4 b (2732 + 8192 * j) 2048 (s.w j)
  S : (slice b (2732 + 8192 * s.n) s.S.length).toList = s.S.map (·.val) ∧ s.S.Pairwise (· < ·) ∧ ∀ i ∈ s.S, i.val < rd b 2602
theorem sh_whole {t : Bytes} (e : a.toList = t) : Has a 0 t := Has.of_slice' (n := a.size) (by omega) (by rw [slice_all rfl, e])
theorem sh_sorted (m : Nat) : ∀ (l : List Place) (x : Nat), l.Pairwise (· < ·) → (∀ j ∈ l, x ≤ j.val ∧ j.val < m) → l.length ≤ m - x
  | [], _, _, _ => Nat.zero_le _
  | c :: l, x, h, hm => by
    have a := hm c List.mem_cons_self
    have := sh_sorted m l (c.val + 1) h.of_cons fun j hj => ⟨List.rel_of_pairwise_cons h hj, (hm j (List.mem_cons_of_mem _ hj)).2⟩
    rw [List.length_cons]; omega
theorem sh_small {I : List Nat} (g : Shape I) : ∀ c ∈ I, c < 2 ^ 16 := fun c hc => by
  obtain ⟨-, l, -, -, g2, g3, -⟩ := g
  replace g2 : I.getLastD 0 < 1056 := sub_lt.1 g2
  have ne : I ≠ [] := fun e => by rw [e] at l; exact absurd l (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, Option.getD_some] at g2
  rw [← List.dropLast_concat_getLast ne, List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | hc
  · have := g3 c hc; omega
  · omega
theorem parts_of {M y : Bytes} (R : Reads s a.toList M b.toList y) (bb : Bnd b 256) : Parts s a b := by
  obtain ⟨r1, r2, r3, r4, -⟩ := R.req
  obtain ⟨num, N, c, p1, p2, p3, p4, p5, p6, p7, p8⟩ := R.pub
  have n : s.n = s.I.length - 1 := by rw [Sheet.n, nonces, List.length_map, List.length_dropLast]
  have l := shape_len r3
  have lI : (s.I.flatMap (le 2)).length = 2 * s.n + 2 := by rw [JPf.length_flat fun t _ => JPf.length_le 2 _]; omega
  have lp := (keyBytes_bytes s.k).2.2
  have ly : ∀ y : Y, (bytesOf y).length = 64 := fun _ => by simp [bytesOf]
  have lr : (rowsOf s).length = 8192 * s.n := sh_rows.len_rows sh_len
  have sa := size_of_toList r2
  have sb := size_of_toList p8
  have ha := sh_whole r2
  have hb := sh_whole p8
  rw [← rowsOf] at sb hb
  simp only [has_append, List.length_append, List.length_map, r1, lI, lp, p1, ly, lr, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd] at sa sb ha hb
  obtain ⟨⟨⟨⟨b1, -, b2⟩, b3, b4⟩, b5⟩, b6⟩ := hb
  have eI := lI ▸ ha.2.slice
  have e2 : rd b 2602 = N := b2.get (k := 2) (by simp)
  have e3 : rd b 2603 = c := b2.get (k := 3) (by simp)
  have w := sh_sorted N s.S 0 p5 fun j m => ⟨Nat.zero_le _, p6 j m⟩
  exact ⟨by omega, r1 ▸ ha.1.slice, ⟨eI, by rw [eI]; exact (Hon.codesOf_enc (sh_small r3)).1, r3, r4⟩, lp ▸ b1.slice,
    ⟨b2.get (k := 0) (by simp), b2.get (k := 1) (by simp), p2, p3, by omega, by omega, e3 ▸ p7⟩, ⟨by simpa only [ly] using b3.slice, by simpa only [ly] using b4.slice⟩,
    (sh_w bb (by omega)).1 b5, by simpa only [List.length_map] using b6.slice, p5, e2 ▸ p6⟩
theorem reads_of (M : Bytes) {n w : Nat} (ba : Bnd a 256) (bb : Bnd b 256) (sa : a.size = 34 + 2 * n) (sb : b.size = 2732 + 8192 * n + w)
    (c1 : Shape (codesOf (slice a 32 (2 * n + 2)).toList) ∧ phNo (codesOf (slice a 32 (2 * n + 2)).toList) < 24)
    (c2 : 192 < rd b 2601 ∧ 2 * rd b 2601 < 384 + w ∧ rd b 2602 ≤ 128) (c3 : (slice b (2732 + 8192 * n) w).toList.Pairwise (· < ·))
    (c4 : ∀ y ∈ (slice b (2732 + 8192 * n) w).toList, y < rd b 2602) (c5 : ∀ t, t < 2048 * n → Num.le b.toList (2732 + 4 * t) 4 < 8380417)
    {z : List Fq} (c6 : z.length = 5376) (hM : M ≠ []) : ∃ s, Reads s a.toList M b.toList (encQ z) := by
  have cl := codes_le (b := (slice a 32 (2 * n + 2)).toList) (fun _ m => ba.slice.mem m) (by rw [length_toList', size_slice (by omega)]; omega)
  rw [show (slice a 32 (2 * n + 2)).toList.length = 2 * n + 2 from size_slice (by omega)] at cl
  have lw : (slice b (2732 + 8192 * n) w).toList.length = w := size_slice (by omega)
  have eS : ((slice b (2732 + 8192 * n) w).toList.map (Fin.ofNat 256)).map (·.val) = (slice b (2732 + 8192 * n) w).toList := by
    rw [List.map_map]; exact (List.map_congr_left fun y m => Nat.mod_eq_of_lt (bb.slice.mem m)).trans (List.map_id' _)
  let s : Sheet := ⟨Orc.keyFrom (slice b 0 2592).toList, rd b 2600, rd b 2601 - 192, max (max (rd b 2600) (2 * (rd b 2601 - 192) + 1)) ((w + rd b 2603 + 1) / 2),
    (slice b (2732 + 8192 * n) w).toList.map (Fin.ofNat 256), yAt b.toList 2604, yAt b.toList 2668, (slice a 0 32).toList,
    codesOf (slice a 32 (2 * n + 2)).toList, M, fun j m => nat (Num.le b.toList (2732 + 8192 * j + 4 * m) 4), fun j m => z.getD (1792 * j + m) 0⟩
  have en : s.n = n := by rw [Sheet.n, nonces, List.length_map, List.length_dropLast, cl.2.1]; omega
  have ew : s.S.length = w := by rw [List.length_map, lw]
  have ef : s.f = rd b 2601 - 192 := rfl
  have l8 : (slice b 2592 8).toList.length = 8 := by rw [length_toList', size_slice (by omega)]
  have kp : s.k.pk = (slice b 0 2592).toList := AsmValid.keyFrom_self (fun _ m => bb.slice.mem m) (size_slice (by omega))
  refine ⟨s, ⟨size_slice (by omega), by rw [cl.1]; exact toList_split (by omega), c1.1, c1.2, rfl, hM⟩, ⟨(slice b 2592 8).toList, rd b 2602, rd b 2603,
    l8, by omega, by omega, c2.2.2, ?_, fun i m => c4 _ (eS ▸ List.mem_map_of_mem m),
    by rw [ew], ?_⟩, ?_⟩
  · rw [← eS, List.pairwise_map] at c3; exact c3
  · have hw := ((sh_w (s := s) bb (by omega)).2 fun j hj => ⟨by omega, fun t ht => (val_nat (by
      have := c5 (2048 * j + t) (by omega); rwa [show 2732 + 4 * (2048 * j + t) = 2732 + 8192 * j + 4 * t by omega] at this)).symm⟩).slice
    rw [show (rowsOf s).length = 8192 * n from en ▸ sh_rows.len_rows sh_len] at hw
    have h4 : [s.T, 192 + s.f, rd b 2602, rd b 2603] = (slice b 2600 4).toList := by
      rw [toList_slice_map (by omega), show 192 + s.f = rd b 2601 by omega]; rfl
    rw [← rowsOf, ← hw, eS, kp, h4, show bytesOf s.rid = _ from (Pf.bytesOf_fin bb (by omega)).symm,
      show bytesOf s.th = _ from (Pf.bytesOf_fin bb (by omega)).symm, ← toList_slice_add (o := 2592), ← toList_slice_add (o := 2604),
      ← toList_slice_add (o := 0), ← toList_slice_add (o := 0), ← toList_slice_add (o := 0) (n := 2732)]
    exact toList_split (by omega)
  · refine congrArg encQ (List.ext_getElem (by rw [c6, length_tab]) fun t h1 h2 => ?_)
    simp only [tab, List.getElem_map, List.getElem_range, s, Nat.div_add_mod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
end Threshold.RPf
