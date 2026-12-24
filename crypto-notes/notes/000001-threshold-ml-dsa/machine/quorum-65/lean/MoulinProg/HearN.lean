import MoulinProg.STag
import MoulinProg.SAdm
import MoulinProg.HearCode
/-! Notes of a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {cm : Cmt} {d : Nat} {pm : Place} {fx : File} {ks msg : Vec}

/-- The parties below k among n, other than pm. -/
def fel (n pm k : Nat) : List Place := ((List.range k).filter fun l => l < n ∧ l ≠ pm).map (Fin.ofNat 256)
theorem fel_succ (n pm k : Nat) : fel n pm (k + 1) = fel n pm k ++ if k < n ∧ k ≠ pm then [Fin.ofNat 256 k] else [] := by
  rw [fel, List.range_succ, List.filter_append, List.map_append, ← fel]
  by_cases c : k < n ∧ k ≠ pm
  · rw [if_pos c, List.filter_cons_of_pos (by simpa using c)]; rfl
  · rw [if_neg c, List.filter_cons_of_neg (by simpa using c)]; rfl
theorem fel_len (n pm k : Nat) : (fel n pm k).length + (if pm < min k n then 1 else 0) = min k n := by
  induction k with
  | zero => simp [fel]
  | succ k ih =>
    rw [fel_succ, List.length_append]
    by_cases c : k < n ∧ k ≠ pm
    · rw [if_pos c, List.length_singleton]; split at ih <;> split <;> omega
    · rw [if_neg c, List.length_nil]; split at ih <;> split <;> omega
theorem mem_fellows (hN : cm.N ≤ 128) {j : Place} : j ∈ fellows cm pm ↔ j.val < cm.N ∧ j ≠ pm := by
  simp only [fellows, Cmt.parties, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  exact and_congr_left fun _ => ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨⟨j.val, by omega⟩, h, rfl⟩⟩
theorem fellows_eq (cm : Cmt) (pm : Place) : fellows cm pm = fel cm.N pm.val 128 := by
  have r : List.range 128 = (List.finRange 128).map (·.val) := by decide +kernel
  rw [fellows, fel, r, Cmt.parties, List.filter_map, List.filter_map, List.filter_filter, List.map_map]
  have e : ∀ a : Fin 128, (Fin.ofNat 256 a.val : Place) = oldId a := fun a => Fin.ext (Nat.mod_eq_of_lt (by have := a.isLt; omega))
  rw [show (Fin.ofNat 256 ∘ fun a : Fin 128 => a.val) = oldId from funext e]
  congr 1
  refine List.filter_congr fun a _ => ?_
  have : oldId a = pm ↔ a.val = pm.val := Fin.ext_iff
  simp only [Function.comp, ne_eq, this, Bool.decide_and, Bool.and_comm]
/-- The stored share as the procedures read it. -/
structure FileView (cm : Cmt) (d : Nat) (pm : Place) (fx : File) (ks msg : Vec) : Prop where
  n : cm.N ≤ 128 ∧ pm.val < cm.N ∧ cm.f ≤ 63 ∧ d < 2 ^ 64
  k : ks.size = 8192 ∧ Bnd ks 256
  pk : ∀ l : Place, l.val < cm.N → l ≠ pm → (slice ks (64 * l.val) 64).toList = fx.pk l
  m : msg.size = 6637 ∧ Bnd msg 256
  at' : (slice msg 0 64).toList = bytesOf fx.name ∧ (slice msg 6624 8).toList = Moulin.le 8 d ∧ rd msg 6636 = pm.val
theorem y_size {a : Vec} {y : Y} (h : a.toList = bytesOf y) : a.size = 64 := by rw [size_of_toList h, E2E.PF.bytesOf_length]
theorem cx_spec (T : Tied O o) (h : FileView cm d pm fx ks msg) {cx dg : Vec} (y : Y) (hc : cx.size = 64) (hy : dg.toList = bytesOf y) :
    j_cx.Does O [] [cx, msg, dg] fun _ out => (out 0).toList = bytesOf (pubH o (.ctx d fx.name y)) := by
  have sm := h.m.1
  vc_start
  vc
  rw [xof_cx, pubH, ← Tied.y (c := .pub (.ctx d fx.name y)) T h.n.2.2.2 rfl]
  refine congrArg (fun b => stream O .cshake b 64) ?_
  rw [show (wr (wr (zeros 4) 0 71) 3 1).toList = [71, 0, 0, 1] by decide +kernel, h.at'.1, h.at'.2.1, hy]
  simp only [input, encPub, List.append_assoc, List.cons_append, List.nil_append, show Moulin.le 2 0 = [0, 0] from rfl]
theorem cxof_spec (T : Tied O o) (h : FileView cm d pm fx ks msg) {cx s : Vec} (st : Claim) (hc : cx.size = 64) (hs : s.toList = encClaim st) (w : ClaimOk st) :
    j_cxof.Does O [] [cx, msg, s] fun _ out => (out 0).toList = bytesOf (pubH o (.ctx d fx.name (pubH o (.claim st)))) := by
  have sm := h.m.1
  vc_start
  vc
  have e : dg.toList = bytesOf (pubH o (.claim st)) := by
    rw [xof_dg, pubH, ← Tied.y (c := .pub (.claim st)) T w rfl]
    congr 1
    rw [show (wr (zeros 3) 0 71).toList = [71, 0, 0] by decide +kernel, hs]
    rfl
  vc_call (cx_spec O T h _ hc e)
  vc
  exact h_j_cx
theorem note_spec (T : Tied O o) {t key cx : Vec} (y : Y) (a b who : Place) {a' b' w' : Nat} (e : a' = a.val ∧ b' = b.val ∧ w' = who.val) (ht : t.size = 32)
    (hk : key.size = 64 ∧ Bnd key 256) (hy : cx.toList = bytesOf y) :
    j_note.Does O [a', b', w'] [t, key, cx] fun _ out => (out 0).toList = noteOf o key.toList y a b who ∧ Bnd (out 0) 256 := by
  obtain ⟨rfl, rfl, rfl⟩ := e
  have bw := who.isLt
  have sk := hk.1
  have sc := y_size hy
  have e1 : (slice (wr (zeros 6) 0 14) 0 1).toList = encTn .acc := by decide +kernel
  have e2 : (slice (wr (wr (zeros 6) 0 14) 1 who.val) 1 5).toList = body ⟨[nat who.val], []⟩ := by
    have v : (nat who.val : FP).val = who.val := Nat.mod_eq_of_lt (show who.val < 16291530649 by omega)
    show _ = Moulin.le 5 (nat who.val : FP).val ++ []
    rw [v, List.append_nil, toList_slice_map (by simp), Moulin.le, tab]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.1 hi
    by_cases c : i = 0
    · subst c; rw [rd_wr_same (by simp)]; omega
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_zeros, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bw (Nat.le_self_pow c 256))]
  vc_start
  vc_step 2
  vc_call (j_tag_at O T y .acc a b ⟨[nat who.val], []⟩ (np := 1) (nq := 0) ⟨rfl, rfl, rfl, rfl⟩ ht hk hy ⟨e1, trivial⟩
    ⟨e2, show 1 < 2 ^ 32 by decide, show 0 < 2 ^ 32 by decide⟩)
  vc
  exact ⟨h_j_tag, Pf.bnd_of_bytes h_j_tag (take_bytes _ _)⟩
theorem ofNat_lt {l : Nat} (h : l < 128) : l = (Fin.ofNat 256 l : Place).val := (Nat.mod_eq_of_lt (by omega)).symm
theorem FileView.key (h : FileView cm d pm fx ks msg) {l : Nat} (c : l < cm.N ∧ l ≠ pm.val) : (slice ks (64 * l) 64).toList = fx.pk (Fin.ofNat 256 l) := by
  have n := h.n.1
  have e := ofNat_lt (l := l) (by omega)
  have := h.pk (Fin.ofNat 256 l) (by omega) fun z => c.2 (by rw [← z]; exact e)
  rwa [← e] at this
theorem hear_snoc {z t : Vec} {b : Bytes} {y : Nat} (h : Has z 0 b) (e : y = b.length) (s : y + t.size ≤ z.size) : Has (splice z y t) 0 (b ++ t.toList) :=
  has_append.2 ⟨h.keep size_splice fun _ _ hm => rd_splice_out (by omega), by rw [Nat.zero_add, ← e]; exact Has.splice s⟩
theorem notes_spec (T : Tied O o) (h : FileView cm d pm fx ks msg) {out cx : Vec} (y : Y) {ok : Nat} (ho : out.size = 32 * (cm.N - 1)) (hy : cx.toList = bytesOf y)
    (h1 : ok = 1) : j_notes.Shows O [ok, cm.N, pm.val] [out, ks, cx] fun _ r ms =>
      ms = [.reveal (r 0).toList] ∧ (r 0).toList = ((fellows cm pm).map fun l => noteOf o (fx.pk l) y pm l pm).flatten := by
  subst h1
  obtain ⟨n1, n2, -⟩ := h.n
  have sk := h.k.1
  have bk := h.k.2
  have sc := y_size hy
  vc_start
  vc
  vc_for c = (fel cm.N pm.val l).length ∧ (((fel cm.N pm.val l).map fun l => noteOf o (fx.pk l) y pm l pm).flatten).length = 32 * c ∧
    Has z 0 ((fel cm.N pm.val l).map fun l => noteOf o (fx.pk l) y pm l pm).flatten
  · exact ⟨rfl, rfl, ⟨Nat.zero_le _, rfl⟩⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have fl := fel_len cm.N pm.val l
    rw [← i1] at fl
    vc_split
    · have c7 : c < 127 := by split at fl <;> omega
      vc_call (note_spec O T y pm (Fin.ofNat 256 l) pm ⟨rfl, ofNat_lt hi_l, rfl⟩ (size_slice (a := z) (o := 32 * c) (by omega))
        ⟨size_slice (a := ks) (o := 64 * l) (by omega), bk.slice⟩ hy)
      vc
      rw [fel_succ, if_pos hc_0, List.map_append, List.flatten_append, List.length_append, List.length_append, i2, ← i1]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton]
      rw [← h.key hc_0, ← h_j_note.1, length_toList', sz_z']
      exact ⟨by omega, by omega, hear_snoc i3 i2.symm (by omega)⟩
    · vc
      rw [fel_succ, if_neg hc, List.append_nil]
      exact ⟨i1, i2, i3⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have fl := fel_len cm.N pm.val 128
    rw [← i1, if_pos (by omega)] at fl
    have ec : out.size = 32 * c := by omega
    have s := i3.slice
    rw [i2] at s
    vc_for z = z₀
    · rfl
    · vc
      simp only [if_true, wr_rd]; exact inv
    subst inv
    vc
    rw [splice_all ec (size_slice (by omega)), fellows_eq, s]
    exact ⟨rfl, rfl⟩
/-- The weight of the valid slots: 128 for that of i, 1 for each other. -/
def wt (i : Place) (l : List (Place × Bool)) : Nat := (l.map fun z => if z.2 = true then (if z.1 = i then 128 else 1) else 0).sum
theorem wt_facts (i : Place) (l : List (Place × Bool)) : ((i, true) ∈ l → 128 ≤ wt i l) ∧
    ((i, true) ∉ l → wt i l = (l.filter fun z => z.1 ≠ i ∧ z.2 = true).length) := by
  induction l with
  | nil => exact ⟨nofun, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨j, b⟩ := a
    have e : wt i ((j, b) :: l) = (if b = true then (if j = i then 128 else 1) else 0) + wt i l := rfl
    rw [e, List.mem_cons, List.filter_cons]
    by_cases c : j = i <;> cases b <;> simp [c, Ne.symm, eq_comm (a := i)] at ih ⊢ <;> grind
theorem wt_iff {f : Nat} (hf : f ≤ 63) (i : Place) (l : List (Place × Bool)) : f < wt i l ↔ Vouched f i l := by
  have w := wt_facts i l
  by_cases c : (i, true) ∈ l
  · exact iff_of_true (by have := w.1 c; omega) (.inl c)
  · rw [w.2 c]; exact ⟨.inr, fun z => z.resolve_left c⟩
theorem vouched_spec (T : Tied O o) (h : FileView cm d pm fx ks msg) {cx s : Vec} (y : Y) (who : Place) {w' : Nat} (sl : Place → Bytes) (ew : w' = who.val)
    (hy : cx.toList = bytesOf y) (hs : s.size = 32 * cm.N ∧ Bnd s 256) (es : ∀ l : Place, l.val < cm.N → (slice s (32 * l.val) 32).toList = sl l) :
    j_vouched.Does O [cm.N, cm.f, pm.val, w'] [ks, cx, s] fun r _ =>
      r = bit (Vouched cm.f who ((fellows cm pm).map fun l => (l, decide (sl l = noteOf o (fx.pk l) y l pm who)))) := by
  subst ew
  obtain ⟨n1, n2, n3, -⟩ := h.n
  have sk := h.k.1
  have bk := h.k.2
  have sc := y_size hy
  have ss := hs.1
  have bs := hs.2
  vc_start
  vc
  vc_for c ≤ 128 * l ∧ c = wt who ((fel cm.N pm.val l).map fun l => (l, decide (sl l = noteOf o (fx.pk l) y l pm who)))
  · exact ⟨Nat.le_refl _, rfl⟩
  · obtain ⟨i1, i2⟩ := inv
    vc_split
    · have el := ofNat_lt hi_l
      have hl := hc
      vc_call (note_spec O T y (Fin.ofNat 256 l) pm who ⟨el, rfl, rfl⟩ sz_t ⟨size_slice (a := ks) (o := 64 * l) (by omega), bk.slice⟩ hy)
      have bt := h_j_note.2
      have q : t = slice s (32 * l) 32 ↔ sl (Fin.ofNat 256 l) = noteOf o (fx.pk (Fin.ofNat 256 l)) y (Fin.ofNat 256 l) pm who := by
        have := es (Fin.ofNat 256 l) (by omega)
        rw [← el] at this
        rw [← Array.toList_inj, this, h_j_note.1, h.key hl]; exact eq_comm
      have q' : Fin.ofNat 256 l = who ↔ l = who.val := by rw [Fin.ext_iff, ← el]
      have v : bit (t = slice s (32 * l) 32) * 2 ^ (if l = who.val then 7 else 0) =
          if t = slice s (32 * l) 32 then (if l = who.val then 128 else 1) else 0 := by unfold bit; split <;> split <;> rfl
      have v' : bit (t = slice s (32 * l) 32) * 2 ^ (if l = who.val then 7 else 0) ≤ 128 := by rw [v]; split <;> (try split) <;> omega
      have v2 : (if l = who.val then 7 else 0) < 64 := by split <;> omega
      vc_call (same.spec O t (slice s (32 * l) 32) (by rw [size_slice (by omega)]; exact sz_t) bt bs.slice)
      rw [← h_same] at v v'
      vc
      rw [fel_succ, if_pos hl, List.map_append, wt, List.map_append, List.sum_append, ← wt, ← i2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, decide_eq_true_eq, ← q, q', ← v]
      omega
    · vc
      rw [fel_succ, if_neg hc, List.append_nil]
      exact ⟨by omega, i2⟩
  · vc
    rw [fellows_eq]
    simp only [← wt_iff n3, ← inv.2]
end Threshold.JPf
