import MoulinProg.CPB
/-! The vectors after the first fold. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem we_one {sx : Vec} {o N k : Nat} {f : Nat → FP} (h : W8 sx o N f) (hk : k + 12 ≤ N) : WE sx (o + 8 * k) 1 fun _ => eltAt XP f k :=
  (we_at h (n := 1) hk).congr fun j hj => by rw [show j = 0 by omega]; rfl
theorem WE.ico {a b : Vec} {o n lo hi : Nat} {f} (h : WE a o n f) (k : But (Ico lo hi) a b) (e : o + 96 * n ≤ lo ∨ hi ≤ o) : WE b o n f :=
  h.but k fun z h1 h2 c => by unfold Ico at c; omega
theorem WE.ico2 {a b : Vec} {o n lo hi lo' hi' : Nat} {f} (h : WE a o n f) (k : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b)
    (e : o + 96 * n ≤ lo ∨ hi ≤ o) (e' : o + 96 * n ≤ lo' ∨ hi' ≤ o) : WE b o n f :=
  h.but k fun z h1 h2 c => by unfold Ico at c; omega
theorem WE.ext0 {a : Vec} {o o' m : Nat} {e : EP} {g} (h : WE a o 1 fun _ => e) (h' : WE a o' m g) (eo : o' = o + 96) : WE a o (m + 1) (ext0 e g) := by
  subst eo
  rw [Nat.add_comm m 1]
  exact (h.congr fun j hj => by rw [show j = 0 by omega]; rfl).join (h'.congr fun j _ => by rw [JPf.ext0, if_neg (by omega), Nat.add_sub_cancel_left])
theorem RowsE.put {a b : Vec} {n f} (h : IsEs b n f) (ha : 12 * n ≤ a.size) : RowsE (splice a 0 b) n f :=
  ⟨by rw [size_splice]; exact ha, fun z hz => by
    have := h.1
    rw [rd_splice_in (by omega) (by omega) (by omega)]; exact h.2 z hz⟩
theorem But.ico {a b : Vec} {lo hi x : Nat} (h : But (Ico lo hi) a b) (e : x ≤ lo) : But (x ≤ ·) a b := h.mono fun z hz => Nat.le_trans e hz.1
theorem But.in {a b : Vec} {lo hi x y : Nat} (h : But (Ico lo hi) a b) (e : x ≤ lo ∧ hi ≤ y) : But (Ico x y) a b :=
  h.mono fun z hz => by unfold Ico at *; omega
theorem But.in2 {a b : Vec} {lo hi lo' hi' x y : Nat} (h : But (fun z => Ico lo hi z ∨ Ico lo' hi' z) a b) (e : x ≤ lo ∧ hi ≤ y ∧ x ≤ lo' ∧ hi' ≤ y) :
    But (Ico x y) a b := h.mono fun z hz => by unfold Ico at *; omega
theorem zeroWE {a c : Vec} (ba : Bnd a 256) (o n : Nat) (h : o + 96 * n ≤ a.size) (x l : Nat) (e : x = o) (el : l = 96 * n) (hc : x + l ≤ c.size) :
    Code.bzero.Does O [] [slice c x l] fun _ out => But (Ico o (o + 96 * n)) a (splice a x (out 0)) ∧ WE (splice a x (out 0)) o n fun _ => 0 := by
  subst e el
  refine (Code.bzero.spec O _).mono fun _ _ e => ?_
  rw [e, size_slice hc]
  have b := But.splice (o := x) (s := zeros (96 * n)) ba (Bnd.zeros (by decide)) (by rw [size_zeros]; exact h)
  rw [size_zeros] at b
  refine ⟨b, Wd.congr (p := Fields.P) (Wd.zeros (fun k h1 h2 => ?_) (by rw [size_splice]; omega)) fun z _ =>
    (XP.coord_zero _ (by rw [dimP]; omega)).symm⟩
  rw [rd_splice_in h1 (by rw [size_zeros]; omega) (by omega), rd_zeros]
theorem WE.pad {a : Vec} {o o' m : Nat} {f g : Nat → EP} (h : WE a o 330 f) (h' : WE a o' (m - 330) fun _ => 0) (e : o' = o + 96 * 330) (hm : 330 ≤ m)
    (k : ∀ p, p < m → g p = if p < 330 then f p else 0) : WE a o m g := by
  subst e
  rw [show m = 330 + (m - 330) by omega]
  exact (h.congr fun p hp => by rw [k p (by omega), if_pos hp]).join (h'.congr fun p hp => by rw [k _ (by omega), if_neg (by omega)])
theorem f1_true (m : Nat) (X : Nat → EP) (ε : EP) (e : Nat) : (lsum (List.range 972) fun j => lag (fun j => XP.emb (ptF j)) (List.range 972) j ε * X (m * j + e)) =
    (trueFold m).f1 X ε e := by
  rw [Packed.Fold.f1, interp, funext (e1_true m)]; rfl
theorem evalF {D : RowD} {sx tl l gam q : Vec} {γ ε : EP} {ox oy m : Nat} (H : RowOk D sx tl q) (hm : D.m = m) (hγ : IsE XP gam γ)
    (hl : IsEs l 972 fun k => scE * lag (fun j => XP.emb (ptF j)) (List.range 972) k ε) (ho : ox + 96 * m ≤ oy ∧ oy + 96 * m ≤ sx.size) :
    j_eval1.Does O [ox, oy] [sx, tl, l, gam, q] fun _ out => But (fun n => Ico ox (ox + 96 * m) n ∨ Ico oy (oy + 96 * m) n) sx (out 0) ∧
      WE (out 0) ox m ((trueFold m).f1 (D.x γ) ε) ∧ WE (out 0) oy m ((trueFold m).f1 D.y ε) := by
  subst hm
  exact (eval1_spec O H hγ hl.1 hl.rows ho).mono fun _ _ h => ⟨h.1, h.2.1.congr fun p _ => f1_true .., h.2.2.congr fun p _ => f1_true ..⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {a b : Nat → FP} {u : Nat → Fq}
  (C : Cx R i ep es mx hd px sx d f cs a b u)
/-- The vectors and the claim after the first fold. -/
def Vecs (R : Par) (i : Place) (f : OffP) (a b : Nat → FP) (cs : List Common) (sx : Vec) : Prop :=
  let L := R.lay cs; let x := XP.emb (ptP i); let A := Par.upE a; let B := Par.upE b; let lg := L.P.log A B
  let m := R.task.M2; let v := vAt f.oc m
  WE sx v (m + 1) (ext0 (L.P.x0.fn A x) (L.Φ.f1 (Packed.ent1 (lg.first L.γ L.ς) x) L.γ1)) ∧
  WE sx (v + 96 * (m + 1)) (m + 1) (ext0 (L.P.y0.fn A x) (L.Φ.f1 (Packed.ent2 (lg.first L.γ L.ς) x) L.γ1)) ∧
  (i ∈ R.S → WE sx (v + 192 * (m + 1)) (m + 1) (ext0 (L.P.x0'.fn B x) (L.Φ.f1 (Packed.ent1 (lg.second L.γ) x) L.γ1)) ∧
    WE sx (v + 288 * (m + 1)) (m + 1) (ext0 (L.P.y0'.fn B x) (L.Φ.f1 (Packed.ent2 (lg.second L.γ) x) L.γ1)) ∧
    WE sx (v + 384 * (m + 1)) 1 fun _ => L.Φ.z1 L.γ (lg.target L.γ L.ς x) (fun j => (L.P.h1 j).fn B x + L.s1 j) L.γ1)
include C
set_option maxRecDepth 4000 in
theorem p3_spec {gam sg y : Vec} (hγ : IsE XP gam (R.lay cs).γ) (hς : IsE XP sg (R.lay cs).ς) (hz : (R.lay cs).ς ≠ 0) (hy : IsE XP y (R.lay cs).γ1)
    (h1 : i ∈ R.S → WE sx (f.oc + 96) (2 * R.task.M1 - 2) fun j => ((R.lay cs).P.h1 (j + 1)).fn (Par.upE b) (XP.emb (ptP i)) + (R.lay cs).s1 (j + 1)) :
    j_p3.Does O [] [sx, hd, gam, sg, y, d] fun _ out => But (Ico f.oc (word hd 288)) sx (out 0) ∧ Vecs R i f a b cs (out 0) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d', d0, d1, -, d12, -, d14, d15, d20, -, -, d23, -⟩ := C.offs
  obtain ⟨-, k2, -⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  obtain ⟨i1, i2, i3, i4, -⟩ := elts_eq C.hp C.H.ok cs a b (XP.emb (ptP i))
  have bh := C.H.bnd
  have bs := C.H.bsx
  have sg1 : gam.size = 12 := hγ.1
  have sg2 : sg.size = 12 := hς.1
  have sg3 : y.size = 12 := hy.1
  unfold Vecs
  dsimp only
  rw [i1, i2, i3, i4, n20, C.rows.1, C.rows.2, lay_fold]
  clear i1 i2 i3 i4 n20 n22 n23 n24 n16 n13 d14
  vc_start
  vc_step 3
  have em : R.task.M2 = m := by omega
  have ev : f.oc + 96 * (2 * R.task.M1 + 2 * R.task.M2 + 2) = v := by omega
  rw [ev]
  vc_call rowp_spec O C.hp C.H.ok C.H.toParams cs C.hd' C.G bs n10 rfl size_zeros hγ hς hz
  vc_call pts_spec O size_zeros
  vc_call lagr_spec O (n := 972) (full := 0) (by rw [size_zeros]) (.inl ⟨rfl, rfl⟩) h_j_pts hy
  have L := h_j_lagr
  have em1 : (rowP R i cs a).m = R.task.M2 := by rw [rowP]
  have em2 : (rowQ R cs b).m = 330 := by rw [rowQ]
  vc_call evalF O h_j_rowp em1 hγ L (ox := v + 96) (oy := v + 96 * (m + 2)) (by omega)
  obtain ⟨b1, x1, y1⟩ := h_j_eval1
  have C1 := C.but b1 fun n hn => by unfold Ico at hn; omega
  have z1 := b1.size
  vc_call does2 O (cmove_spec O b1.bnd (by omega) (to := v) (we_one C1.G.a (k := R.task.n0 - 36) (by omega)) (by omega))
  obtain ⟨b2, x2⟩ := h_j_cmove
  have C2 := C1.but b2 fun n hn => by unfold Ico at hn; omega
  have z2 := b2.size
  vc_call does2 O (cmove_spec O b2.bnd (by omega) (to := v + 96 * (R.task.M2 + 1)) (we_one C2.G.a (k := R.task.n0 - 24) (by omega)) (by omega))
  obtain ⟨b3, y2⟩ := h_j_cmove
  have C3 := C2.but b3 fun n hn => by unfold Ico at hn; omega
  have z3 := b3.size
  have X1 := ((x2.ico b3 (by omega)).ext0 ((x1.ico b2 (by omega)).ico b3 (by omega)) rfl)
  have Y1 := (y2.ext0 ((y1.ico b2 (by omega)).ico b3 (by omega)) (by omega))
  have B3 : But (Ico v (word hd 288)) _ _ := ((b1.in2 (by omega)).trans (b2.in (by omega))).trans (b3.in (by omega))
  vc_split
  · have hi := k2.1 hc
    vc_call rowq_spec O C.hp C.H.ok C.H.toParams cs C.hd' C3.G b3.bnd (by omega) hi rfl sz_tl
    vc_call evalF O h_j_rowq.1 em2 hγ L (ox := v + 96 * (2 * m + 3)) (oy := v + 96 * (3 * m + 4)) (by omega)
    obtain ⟨b4, x4, y4⟩ := h_j_eval1
    have z40 := b4.size
    vc_call zeroWE O b4.bnd (v + 96 * (2 * m + 333)) (R.task.M2 - 330) (by omega)
    obtain ⟨ba, wa⟩ := h_bzero
    have za := ba.size
    vc_call zeroWE O ba.bnd (v + 96 * (3 * m + 334)) (R.task.M2 - 330) (by omega)
    obtain ⟨bb, wb⟩ := h_bzero
    have F := second_f1 C.hp C.H.ok i cs a b (R.lay cs).γ1
    simp only [lay_fold] at F
    have x4 := ((x4.ico ba (by omega)).ico bb (by omega)).pad (wa.ico bb (by omega)) (by omega) n2 fun p hp => (F p hp).1
    have y4 := ((y4.ico ba (by omega)).ico bb (by omega)).pad wb (by omega) n2 fun p hp => (F p hp).2
    have b4 : But (Ico (v + 96 * (2 * m + 3)) (v + 96 * (4 * m + 4))) _ _ := ((b4.in2 (by omega)).trans (ba.in (by omega))).trans (bb.in (by omega))
    clear F wa wb
    have C4 := C3.but b4 fun n hn => by unfold Ico at hn; omega
    have z4 := b4.size
    vc_call does2 O (cmove_spec O b4.bnd (by omega) (to := v + 192 * (R.task.M2 + 1))
      (we_one (C4.G.b hi) (k := Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 2)) (by omega)) (by omega))
    obtain ⟨b5, x5⟩ := h_j_cmove
    have C5 := C4.but b5 fun n hn => by unfold Ico at hn; omega
    have z5 := b5.size
    vc_call does2 O (cmove_spec O b5.bnd (by omega) (to := v + 288 * (R.task.M2 + 1))
      (we_one (C5.G.b hi) (k := Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 3)) (by omega)) (by omega))
    obtain ⟨b6, y6⟩ := h_j_cmove
    have C6 := C5.but b6 fun n hn => by unfold Ico at hn; omega
    have z6 := b6.size
    have B6 : But (Ico v (word hd 288)) _ _ := ((B3.trans (b4.in (by omega))).trans (b5.in (by omega))).trans (b6.in (by omega))
    vc_call target_spec O C.hp C.H.ok C.H.toParams cs C.hd' C6.G b6.bnd (by omega) hi size_zeros hγ hς
    vc_call does2 O (claim1_spec O b6.bnd (by omega) (m := R.task.M2) (oh := f.oc) (oz := v + 384 * (R.task.M2 + 1))
      (v := fun j => ((R.lay cs).P.h1 j).fn (Par.upE b) (XP.emb (ptP i)) + (R.lay cs).s1 j) h_j_target hγ hy h_j_pts
      ((show 2 * R.task.M1 - 2 = 1942 by omega) ▸ (h1 hi).ico B6 (by omega)) (by omega))
    obtain ⟨b7, -, z7⟩ := h_j_claim1
    vc
    refine ⟨(B6.in (by omega)).trans (b7.in2 (by omega)), (((X1.ico b4 ?_).ico b5 ?_).ico b6 ?_).ico2 b7 ?_ ?_,
      (((Y1.ico b4 ?_).ico b5 ?_).ico b6 ?_).ico2 b7 ?_ ?_, fun _ => ⟨?_, ?_, z7⟩⟩ <;> try omega
    · exact ((x5.ico b6 (by omega)).ext0 ((x4.ico b5 (by omega)).ico b6 (by omega)) (by omega)).ico2 b7 (by omega) (by omega)
    · exact (y6.ext0 ((y4.ico b5 (by omega)).ico b6 (by omega)) (by omega)).ico2 b7 (by omega) (by omega)
  · vc
    exact ⟨B3.in (by omega), X1, Y1, fun hi => absurd (k2.2 hi) hc⟩
end
end Threshold.JPf
