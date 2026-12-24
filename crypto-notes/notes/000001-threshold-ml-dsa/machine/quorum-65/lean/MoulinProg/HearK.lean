import MoulinProg.HearN
import MoulinProg.HearC
/-! The kinds row, witness and held. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {cm : Cmt} {d : Nat} {pm : Place} {fx : File} {ks msg out : Vec}

/-- The reveals ms and the reply of l bytes in out follow the answer a. -/
def Heard (a : RAns K) (out : Vec) (l : Nat) (ms : Events) : Prop :=
  (∃ rv : List (List Nat), ms = rv.map .reveal ∧ rv <+: shown .hear a) ∧ l ≤ 12192 ∧ (slice out 0 l).toList = outOf a
theorem heard_quiet (out : Vec) : Heard .quiet out 0 [] := ⟨⟨[], rfl, List.nil_prefix⟩, by decide, by rw [slice_zero]; rfl⟩
theorem heard_no (out : Vec) {y : Nat} (h : ¬ y = 1) (b : y ≤ 1) : Heard .quiet out 0 [.reveal [y]] := by
  obtain rfl : y = 0 := by omega
  exact ⟨⟨[[0]], rfl, List.prefix_refl _⟩, by decide, by rw [slice_zero]; rfl⟩
theorem one_byte {b : Nat} (ho : out.size = 12192) : (slice (wr out 0 b) 0 1).toList = [b] := by
  rw [toList_slice_map (by rw [size_wr]; omega)]
  show [rd (wr out 0 b) 0] = _
  rw [rd_wr_same (by omega)]
theorem heard_bit {b : Nat} {z : List Bytes} (ho : out.size = 12192) (hz : z.flatten = []) : Heard (.said ([b] :: z)) (wr out 0 b) 1 [.reveal [b]] :=
  ⟨⟨[[b]], rfl, z, rfl⟩, by decide, by rw [one_byte ho]; show _ = [b] ++ z.flatten; rw [hz]; rfl⟩
theorem hear_runhash (T : Tied O o) {v key r : Vec} (y : Y) (a b : Place) {a' b' : Nat} (e : a' = a.val ∧ b' = b.val) (hv : v.size = 192)
    (hk : key.size = 64 ∧ Bnd key 256) (hr : r.toList = bytesOf y) : j_runhash.Does O [a', b'] [v, key, r] fun _ out => (out 0).size = 192 ∧ Bnd (out 0) 256 ∧
      (out 0).toList = (Spec.runHash o key.toList y a b).take 192 ∧ (slice (out 0) 0 64).toList = (Spec.runHash o key.toList y a b).take 64 := by
  obtain ⟨rfl, rfl⟩ := e
  exact runhash_spec O T hv hk hr
theorem rowed_spec (T : Tied O o) (g : FileView cm d pm fx ks msg) (ho : out.size = 12192) :
    j_rowed.Shows O [cm.N, pm.val] [out, ks, msg] fun l r ms => Heard (disputeCall o cm d pm fx .row) (r 0) l ms := by
  obtain ⟨n1, n2, -⟩ := g.n
  have sk := g.k.1
  have bk := g.k.2
  have sm := g.m.1
  obtain ⟨F, hF⟩ : ∃ F : Place → Bytes, F = fun q => (Spec.runHash o (fx.pk q) fx.name pm q).take 64 := ⟨_, rfl⟩
  vc_start
  vc
  vc_for c = (fel cm.N pm.val l).length ∧ ((fel cm.N pm.val l).map F).flatten.length = 64 * c ∧ Has z 0 ((fel cm.N pm.val l).map F).flatten
  · exact ⟨rfl, rfl, ⟨Nat.zero_le _, rfl⟩⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have fl := fel_len cm.N pm.val l
    rw [← i1] at fl
    vc_split
    · have c7 : c < 127 := by split at fl <;> omega
      have hl := hc
      vc_call (hear_runhash O T fx.name pm (Fin.ofNat 256 l) ⟨rfl, ofNat_lt hi_l⟩ sz_v ⟨size_slice (a := ks) (o := 64 * l) (by omega), bk.slice⟩ g.at'.1)
      have e : (slice v 0 64).toList = F (Fin.ofNat 256 l) := by rw [h_j_runhash.2.2.2, hF, g.key hl]
      have sv : (slice v 0 64).size = 64 := size_slice (by omega)
      vc
      rw [fel_succ, if_pos hl, List.map_append, List.flatten_append, List.length_append, List.length_append, i2, ← i1]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_singleton]
      rw [← e, length_toList', sv]
      exact ⟨by omega, by omega, hear_snoc i3 i2.symm (by omega)⟩
    · vc
      rw [fel_succ, if_neg hc, List.append_nil]
      exact ⟨i1, i2, i3⟩
  obtain ⟨i1, i2, i3⟩ := inv
  have fl := fel_len cm.N pm.val 128
  rw [← i1, if_pos (by omega)] at fl
  have s := i3.slice
  rw [i2, ← fellows_eq] at s
  have sz : (slice z 0 (64 * c)).size = 64 * c := size_slice (by omega)
  have c7 : c ≤ 127 := by omega
  have s1 : slice (splice out 0 (slice z 0 (64 * c))) 0 (64 * c) = slice z 0 (64 * c) := slice_splice_same sz (by omega)
  have s2 : (slice msg 6636 1).toList = [pm.val] := by rw [toList_slice_map (by omega), ← g.at'.2.2]; rfl
  vc_step 4
  have e : dg.toList = bytesOf (pubH o (.rowd fx.name pm ((fellows cm pm).map F))) := by
    have w : Wf (.pub (.rowd fx.name pm ((fellows cm pm).map F))) := fun b hb => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
      rw [hF]; exact ⟨length_take' _ _, take_bytes _ _⟩
    rw [xof_dg, pubH, ← Tied.y T w rfl]
    refine congrArg (fun b => stream O .cshake b 64) ?_
    try rw [s1]
    rw [show (wr (wr (zeros 4) 0 71) 3 2).toList = [71, 0, 0, 2] by decide +kernel, g.at'.1, s2, s]
    simp only [input, encPub, List.append_assoc, List.cons_append, List.nil_append, show Moulin.le 2 0 = [0, 0] from rfl]
  vc_call (cx_spec O T g _ size_zeros e)
  vc_call (notes_spec O T g _ (by rw [size_slice (by first | omega | (rw [size_splice]; omega))]; omega) h_j_cx rfl)
  obtain ⟨rfl, q⟩ := h_j_notes
  vc
  subst hF
  refine ⟨⟨[_, _], by rw [s, q]; rfl, List.prefix_refl _⟩, by omega, ?_⟩
  rw [show 96 * c = 64 * c + 32 * c by omega, toList_slice_add, slice_splice_out (by omega), s1, Nat.zero_add,
    slice_splice_same sz_out' (by rw [size_splice]; omega), s, q]
  simp only [disputeCall, outOf, List.flatten_cons, List.flatten_nil, List.append_nil]
theorem held_spec (T : Tied O o) (g : FileView cm d pm fx ks msg) (ho : out.size = 12192) {rr : Vec} (pa : Place) (dy : Y) (sl : Place → Bytes)
    (hr : rr.size = 65 + 32 * cm.N ∧ Bnd rr 256) (e0 : rd rr 0 = pa.val) (ey : (slice rr 1 64).toList = bytesOf dy)
    (es : ∀ q : Place, q.val < cm.N → (slice (slice rr 65 (32 * cm.N)) (32 * q.val) 32).toList = sl q) :
    j_held.Shows O [cm.N, cm.f, pm.val] [out, ks, msg, rr] fun l r ms => Heard (disputeCall o cm d pm fx (.held pa dy sl)) (r 0) l ms := by
  obtain ⟨n1, n2, -⟩ := g.n
  have sk := g.k.1
  have sm := g.m.1
  have sr := hr.1
  have br := hr.2
  have mem : pa ∈ fellows cm pm ↔ rd rr 0 < cm.N ∧ rd rr 0 ≠ pm.val := by rw [mem_fellows n1, e0, ne_eq, ne_eq, Fin.ext_iff]
  vc_start
  vc_step 1
  vc_split
  · have hl := mem.2 hc
    vc_call (cx_spec O T g dy size_zeros ey)
    vc_call (vouched_spec O T g _ pa sl e0 h_j_cx ⟨size_slice (by omega), br.slice⟩ es)
    have ba : a ≤ 1 := h_j_vouched ▸ bit_le
    vc
    have e : disputeCall o cm d pm fx (.held pa dy sl) = .said [[a]] := by
      rw [h_j_vouched]; simp only [disputeCall]; rw [if_pos hl]; unfold bit; split <;> simp [*]
    rw [e]; subst_vars
    exact heard_bit ho rfl
  · vc
    rw [show disputeCall o cm d pm fx (.held pa dy sl) = .quiet from if_neg fun z => hc (mem.1 z)]
    subst_vars
    exact heard_quiet _
theorem witness_spec (T : Tied O o) (g : FileView cm d pm fx ks msg) (ho : out.size = 12192) {rr : Vec} (pa pb : Place) (dy : Y) (tb : Bytes)
    (hr : rr.size = 98 ∧ Bnd rr 256) (e0 : rd rr 0 = pa.val ∧ rd rr 1 = pb.val) (ey : (slice rr 2 64).toList = bytesOf dy) (et : (slice rr 66 32).toList = tb) :
    j_witness.Shows O [cm.N, pm.val] [out, ks, msg, rr] fun l r ms => Heard (disputeCall o cm d pm fx (.witness pa pb dy tb)) (r 0) l ms := by
  obtain ⟨n1, n2, -⟩ := g.n
  have sk := g.k.1
  have bk := g.k.2
  have sm := g.m.1
  have sr := hr.1
  have br := hr.2
  have mem : (pa ∈ fellows cm pm ∧ pa ≠ pb ∧ (pb = pm ∨ pb ∈ fellows cm pm)) ↔ ((pa.val < cm.N ∧ pb.val < cm.N) ∧ pa.val ≠ pm.val) ∧ pa.val ≠ pb.val := by
    simp only [mem_fellows n1, ne_eq, Fin.ext_iff]; omega
  have s32 : (slice rr 66 32).size = 32 := size_slice (by omega)
  vc_start
  vc_step 3
  obtain rfl : i = pa.val := hi.trans e0.1
  obtain rfl : j = pb.val := hj.trans e0.2
  vc_split
  · have hl := hc
    have ka := g.pk pa hl.1.1.1 fun z => hl.1.2 (congrArg Fin.val z)
    have kk : ∀ q : Place, q.val < cm.N → (slice ks (64 * q.val) 64).size = 64 ∧ Bnd (slice ks (64 * q.val) 64) 256 := fun q _ => ⟨size_slice (by omega), bk.slice⟩
    have E : disputeCall o cm d pm fx (.witness pa pb dy tb) = if tb = noteOf o (fx.pk pa) (pubH o (.ctx d fx.name dy)) pa pm pa then
        .said [[1], ((if pb = pm then [] else [pb]).map fun q => noteOf o (fx.pk q) (pubH o (.ctx d fx.name dy)) pm q pa).flatten] else .said [[0]] :=
      if_neg (not_not_intro (mem.2 hl))
    have q : ∀ t : Vec, t.toList = noteOf o (slice ks (64 * pa.val) 64).toList (pubH o (.ctx d fx.name dy)) pa pm pa →
        (t = slice rr 66 32 ↔ tb = noteOf o (fx.pk pa) (pubH o (.ctx d fx.name dy)) pa pm pa) := fun t z => by
      rw [← Array.toList_inj, et, z, ka]; exact eq_comm
    rw [E]
    vc_call (cx_spec O T g dy size_zeros ey)
    vc_call (note_spec O T _ pa pm pa ⟨rfl, rfl, rfl⟩ size_zeros (kk pa hl.1.1.1) h_j_cx)
    have q1 := q _ h_j_note.1
    vc_call (same.spec O t (slice rr 66 32) (sz_t.trans s32.symm) h_j_note.2 br.slice)
    have bs := h_same ▸ (bit_le : bit (t = slice rr 66 32) ≤ 1)
    vc_step 3
    vc_split
    · have y1 : t = slice rr 66 32 := bit_eq_one.1 (by have := hc.1; omega)
      have ne : pb ≠ pm := fun z => hc.2 (congrArg Fin.val z)
      have w1 := q1.1 y1
      have hy1 := hc.1
      rw [if_pos w1, if_neg ne]
      vc_call (note_spec O T _ pa pm pa ⟨rfl, rfl, rfl⟩ sz_t (kk pa hl.1.1.1) h_j_cx)
      have y2 := (q _ h_j_note.1).2 w1
      vc_call (same.spec O t (slice rr 66 32) (sz_t.trans s32.symm) h_j_note.2 br.slice)
      obtain rfl : c = 1 := h_same.trans (bit_pos y2)
      vc_call (note_spec O T _ pm pb pa ⟨rfl, rfl, rfl⟩ sz_t (kk pb hl.1.1.2) h_j_cx)
      obtain ⟨z1, z2⟩ := h_j_note
      rw [g.pk pb hl.1.1.2 ne] at z1
      vc_for t = t₀
      · rfl
      · vc
        simp only [if_true, wr_rd]; exact inv
      subst inv
      vc
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← z1]
      subst hy1
      refine ⟨⟨[[1], _], rfl, List.prefix_refl _⟩, by decide, ?_⟩
      rw [show 33 = 1 + 32 from rfl, toList_slice_add, slice_splice_out (by omega), one_byte ho, slice_splice_same sz_t (by rw [size_wr]; omega)]
      simp [outOf]
    · vc
      by_cases w1 : t = slice rr 66 32
      · have ne : pb = pm := Fin.ext (Classical.byContradiction fun z => hc ⟨by have := bit_pos w1; omega, z⟩)
        rw [if_pos (q1.1 w1), if_pos ne]
        rw [bit_pos w1] at h_same
        subst_vars
        exact heard_bit ho rfl
      · rw [if_neg fun z => w1 (q1.2 z)]
        rw [bit_neg w1] at h_same
        subst_vars
        exact heard_bit ho rfl
  · vc
    rw [show disputeCall o cm d pm fx (.witness pa pb dy tb) = .quiet from if_pos fun z => hc (mem.1 z)]
    subst_vars
    exact heard_quiet _
end Threshold.JPf
