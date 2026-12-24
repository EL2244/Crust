import MoulinProg.CPA
import MoulinProg.CFold1
import MoulinProg.CFold2
/-! The setting of the packed check, and rounds 13 and 15. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem doesAs {p : Lang.Proc} {xs as P} (h : p.Does O xs as P) (ys : List Nat) (e : ys = xs) : p.Does O ys as P := e ▸ h
theorem does1 {p : Lang.Proc} {a as P} (h : p.Does O [a] as P) (x : Nat) (e : x = a) : p.Does O [x] as P := e ▸ h
theorem does2 {p : Lang.Proc} {a b as P} (h : p.Does O [a, b] as P) (x y : Nat) (e : x = a) (e' : y = b) : p.Does O [x, y] as P := e ▸ e' ▸ h
theorem does3 {p : Lang.Proc} {a b c as P} (h : p.Does O [a, b, c] as P) (x y z : Nat) (e : x = a) (e' : y = b) (e'' : z = c) :
    p.Does O [x, y, z] as P := e ▸ e' ▸ e'' ▸ h
theorem does42 {p : Lang.Proc} {a b c d as P} (h : p.Does O [a, b, c, d] as P) (x y : Nat) (e : x = a) (e' : y = b) :
    p.Does O [x, y, c, d] as P := e ▸ e' ▸ h
theorem does4 {p : Lang.Proc} {a b c d as P} (h : p.Does O [a, b, c, d] as P) (x y z w : Nat) (e : x = a) (e' : y = b) (e'' : z = c) (e''' : w = d) :
    p.Does O [x, y, z, w] as P := e ▸ e' ▸ e'' ▸ e''' ▸ h
theorem we_at {sx : Vec} {o N k n : Nat} {f : Nat → FP} (h : W8 sx o N f) (hk : k + 12 * n ≤ N) :
    WE sx (o + 8 * k) n fun j => eltAt XP f (k + 12 * j) :=
  (WE.of_w8 (u := fun i => f (k + i)) (Wd.sub (w8_iff.1 h) hk)).congr fun j _ => by
    unfold eltAt; congr 1; funext z; rw [Nat.add_assoc]
theorem WE.but {a b : Vec} {o n : Nat} {f p} (h : WE a o n f) (k : But p a b) (e : ∀ z, o ≤ z → z < o + 96 * n → ¬ p z) : WE b o n f :=
  h.keep k.size fun z h1 h2 => k.same z (e z h1 h2)
theorem WE.at {a : Vec} {o o' n : Nat} {f} (h : WE a o n f) (e : o' = o) : WE a o' n f := e ▸ h
theorem lay_fold (R : Par) (cs : List Common) : (R.lay cs).Φ = trueFold R.task.M2 := by rw [Par.lay]
theorem e1_true (m j : Nat) : (trueFold m).e1 j = XP.emb (ptF j) := by rw [trueFold, ptF]
theorem in1_true (m : Nat) (v) (x p : EP) : Packed.Prog.in1 (trueFold m) v x p = ip1 m (Packed.ent1 v p) (Packed.ent2 v p) x := by
  rw [Packed.Prog.in1, ip1]; rfl

/-- All that the steps read. -/
structure Cx (R : Par) (i : Place) (ep es mx : Nat) (hd px sx d : Vec) (f : OffP) (cs : List Common) (a b : Nat → FP) (u : Nat → Fq) : Prop where
  hp : R.pk
  H : Hdr R i ep es mx hd px sx
  hd' : f.In R.task d
  G : LogP R i f cs a b u hd px sx
theorem LogP.but {R i f cs a b u hd px px' sx sx'} (h : LogP R i f cs a b u hd px sx) (hs : sx'.size = sx.size)
    (e : ∀ n, 8192 ≤ n → n < f.oc → rd sx' n = rd sx n) : LogP R i f cs a b u hd px' sx' := by
  have lo := h.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := lo
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h.high
  have k8 : ∀ {o n g}, W8 sx o n g → 8192 ≤ o → o + 8 * n ≤ f.oc → W8 sx' o n g := fun w h1 h2 =>
    Wd.keep (w8_iff.1 w) hs fun z z1 z2 => e z (by omega) (by omega)
  exact ⟨k8 h.a l0 g0, k8 h.x l3 g3, k8 h.y l4 g4, k8 h.lin l5 g5, k8 h.mix l6 g6, fun hi => k8 (h.b hi) l1 g1,
    fun hi => Wd.keep (w4_iff.1 (h.q hi)) hs fun z z1 z2 => e z (by omega) (by omega), fun hi => k8 (h.x' hi) l7 g7, fun hi => k8 (h.y' hi) l8 g8,
    fun hi => k8 (h.up hi) l9 g9, fun hi => k8 (h.nc hi) l10 g10, fun hi => k8 (h.td hi) l11 g11, h.low, h.high, h.room⟩
section
variable {R : Par} {i : Place} {ep es mx : Nat} {hd px sx d : Vec} {f : OffP} {cs : List Common} {a b : Nat → FP} {u : Nat → Fq}
theorem Cx.but (C : Cx R i ep es mx hd px sx d f cs a b u) {sx' p} (k : But p sx sx') (e : ∀ n, p n → n < 8192 ∨ f.oc ≤ n) :
    Cx R i ep es mx hd px sx' d f cs a b u :=
  ⟨C.hp, { C.H with eng := by rw [k.size]; exact C.H.eng, bsx := k.bnd }, C.hd',
    C.G.but k.size fun n h1 h2 => k.same n fun c => by have := e n c; omega⟩
theorem Cx.kind (C : Cx R i ep es mx hd px sx d f cs a b u) : R.kind ≠ .reshare := by rw [C.hp.1]; nofun
theorem Cx.offs (C : Cx R i ep es mx hd px sx d f cs a b u) : d.size = 26 ∧ rd d 0 = f.a ∧ rd d 1 = f.b ∧ rd d 2 = f.q ∧ rd d 12 = f.oc ∧ rd d 13 = f.pc ∧
    rd d 14 = 0 ∧ rd d 15 = R.task.M2 ∧ rd d 20 = R.task.n0 ∧ rd d 21 = Packed.Lay.nS R.task ∧ rd d 22 = Packed.Lay.nW R.task ∧
    rd d 23 = Packed.Lay.oE R.task ∧ rd d 24 = R.task.Kc := by
  have h := C.hd'
  unfold OffP.In at h
  refine ⟨size_of_toList h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [rd_of_toList h] <;> rfl
set_option maxRecDepth 4000 in
theorem Cx.nums (C : Cx R i ep es mx hd px sx d f cs a b u) : R.task.M1 = 972 ∧ 330 ≤ R.task.M2 ∧ True ∧ True ∧ True ∧
    1 ≤ R.task.M2 ∧ R.task.M2 ≤ 6655 ∧ f.oc + 96 * (2 * R.task.M1 + 6 * R.task.M2 + 8) ≤ word hd 288 ∧ word hd 288 + mx + 420000 ≤ sx.size ∧
    sx.size < 2 ^ 40 ∧ 8192 ≤ f.a ∧ 8192 ≤ f.b ∧ 8192 ≤ f.q ∧ f.a + 8 * (Packed.Lay.nS R.task + 12) ≤ f.oc ∧ f.b + 8 * (Packed.Lay.nW R.task + 12) ≤ f.oc ∧
    f.q + 4 * (3840 * R.task.Kc + 64) ≤ f.oc ∧ Packed.Lay.oE R.task + 12 * (2 * R.task.M1 + 4 + 2 * R.task.M2) ≤ Packed.Lay.nW R.task ∧
    R.task.n0 - 12 ≤ Packed.Lay.nS R.task ∧ 36 ≤ R.task.n0 ∧ vAt f.oc R.task.M2 = f.oc + 96 * (2 * R.task.M1 + 2 * R.task.M2 + 2) ∧
    hd.size = 608 ∧ rd hd 7 + rd hd 8 = R.places.length ∧ rd hd 3 = R.f ∧ R.f ≤ 63 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, s1, s2, s3, s4, s5, -, s7, -⟩ := sizesP C.hp C.H.ok
  obtain ⟨-, -, -, -, -, -, e1, e2, e3⟩ := elts_eq C.hp C.H.ok cs a b 0
  have lo := C.G.low
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at lo
  obtain ⟨g0, g1, g2, -⟩ := C.G.high
  have r := C.G.room.1
  have en := C.H.eng
  have oe : 8192 ≤ outEnd R := by unfold outEnd extAt kitAt; split <;> omega
  have pa := C.H.par
  have fl := C.H.ok.f_le
  unfold chkSec at r
  unfold Index.Task.n2 at g2
  rw [vAt, Par.places, List.length_append]
  refine ⟨s1, s7, trivial, trivial, trivial, s4, s5, by omega, en.2.2.1, en.2.2.2, lo.1, lo.2.1, lo.2.2.1, g0, g1, by omega, e1, by omega, by omega, by omega,
    C.H.size, by omega, pa.2.2.1, fl⟩
theorem Cx.sub (C : Cx R i ep es mx hd px sx d f cs a b u) (h : i ∈ R.D) : i ∈ R.S := by
  rw [Par.D, if_neg C.kind] at h; exact List.mem_of_mem_take h
theorem wtD_spec (C : Cx R i ep es mx hd px sx d f cs a b u) :
    j_wt.Does O [2 * rd hd 3 + 1, Fields.P] [hd] fun r _ => r = (sc Fields.P * R.wt ptP i).val := by
  rw [C.H.par.2.2.1]
  obtain ⟨-, -, e1, e2, e3, e4, e5⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  have l := C.H.ok.S_len
  have := wt_spec O Md.P C.H.toParams (n := 2 * R.f + 1) (by rw [Par.places, List.length_append]; omega) (by omega) e4
    (distinct_pt Md.P (e4.sublist (List.take_sublist ..)) (.inl fun j hj => e5 j (List.mem_of_mem_take hj)))
  rw [e1] at this
  exact this
theorem Cx.sum (C : Cx R i ep es mx hd px sx d f cs a b u) {o : Ops} (T : Tied O o) {res ks : Vec} {rid : Y} {s : Strm} {key : E2E.Vec}
    (hk : Keys o R i rid s key hd ks) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) {n r : Nat} {F : Nat → EP} (h9 : rd hd 9 + 1 = r)
    (hf : WE sx f.oc n F) (hn : n ≤ 2 * R.task.M1 + 2 * R.task.M2) (hmx : chkMsg R.task.M2 ≤ mx) (h8 : r < 256 := by decide) :
    j_sum.Does O [f.oc, 12 * n, R.places.length] [sx, res, hd, ks] fun _ out => But (f.oc ≤ ·) sx (out 0) ∧
      But (fun z => Ico f.oc (f.oc + 96 * n) z ∨ word hd 288 ≤ z) sx (out 0) ∧
      Wrote { sum := ⟨addPad s.p (.show r) R.places i ((List.range n).flatMap fun j => coords XP (F j)), []⟩ } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, -⟩ := C.nums
  rw [chkMsg] at hmx
  refine (sum_spec O C.H hr h0 T hk (g := R.places.length) h9 (Nat.le_refl _) (fun j hj hne => ?_) hf (by omega) ⟨by unfold lenP; omega, by omega⟩ h8).mono ?_
  · rw [List.take_length] at hj
    rw [partners, if_pos (.inr C.hp)]
    exact List.mem_filter.2 ⟨hj, by simpa using hne⟩
  · intro _ out ⟨h1, h2⟩
    rw [List.take_length, ← flat_coords] at h2
    exact ⟨h1.mono fun z hz => by unfold Ico at hz; omega, h1.mono fun z hz => by unfold Ico at *; omega, h2⟩
theorem Cx.rows (C : Cx R i ep es mx hd px sx d f cs a b u) :
    Packed.ent1 (((R.lay cs).P.log (Par.upE a) (Par.upE b)).first (R.lay cs).γ (R.lay cs).ς) (XP.emb (ptP i)) = (rowP R i cs a).x (R.lay cs).γ ∧
    Packed.ent2 (((R.lay cs).P.log (Par.upE a) (Par.upE b)).first (R.lay cs).γ (R.lay cs).ς) (XP.emb (ptP i)) = (rowP R i cs a).y :=
  ⟨funext fun t => (first_eq C.hp C.H.ok i cs a b t).1, funext fun t => (first_eq C.hp C.H.ok i cs a b t).2⟩
theorem wt_zero (h : i ∉ R.D) : R.wt ptP i = 0 := if_neg h
theorem term_eq (c x w y : EP) (hw : w = 0) : c * x = c * x + w * y := by rw [hw]; grind

variable (C : Cx R i ep es mx hd px sx d f cs a b u) {o : Ops} (T : Tied O o) {res ks : Vec} {rid : Y} {s : Strm} {key : E2E.Vec}
  (hk : Keys o R i rid s key hd ks) (hr : res.size = 4) (h0 : rd res 0 ≤ 40000) (hmx : chkMsg R.task.M2 ≤ mx)
include C T hk hr h0 hmx
set_option maxRecDepth 8000 in
theorem p2_spec {gam sg : Vec} (h9 : rd hd 9 = 12) (hγ : IsE XP gam (R.lay cs).γ) (hς : IsE XP sg (R.lay cs).ς) (hz : (R.lay cs).ς ≠ 0) :
    j_p2.Does O [] [sx, res, hd, ks, gam, sg, d] fun _ out => But (f.oc ≤ ·) sx (out 0) ∧
      let L := R.lay cs; let x := XP.emb (ptP i); let lg := L.P.log (Par.upE a) (Par.upE b)
      Wrote { sum := ⟨addPad s.p (.show 13) R.places i ((tab (2 * R.task.M1 - 2) (· + 1)).flatMap fun j =>
        R.foldTerm cs i (Packed.Prog.in1 L.Φ (lg.first L.γ L.ς) (L.Φ.e1 j) x) (Packed.Prog.in1 L.Φ (lg.second L.γ) (L.Φ.e1 j) x)
          ((L.P.h1 j).fn (Par.upE b) x)), []⟩ } [] (rd res 0) mx hd (out 0) (out 1) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24⟩ := C.nums
  obtain ⟨d0, -, d1, -, d12, -, d14, -, -, -, -, d23, -⟩ := C.offs
  obtain ⟨k1, -⟩ := dealer_iff C.H.toParams C.H.ok C.kind
  have bh := C.H.bnd
  have bs := C.H.bsx
  have sk := hk.size
  have sg1 : gam.size = 12 := hγ.1
  have sg2 : sg.size = 12 := hς.1
  have i1 : ∀ j, Packed.Prog.in1 (R.lay cs).Φ (((R.lay cs).P.log (Par.upE a) (Par.upE b)).first (R.lay cs).γ (R.lay cs).ς) ((R.lay cs).Φ.e1 j) (XP.emb (ptP i)) =
      ip1 R.task.M2 ((rowP R i cs a).x (R.lay cs).γ) (rowP R i cs a).y (XP.emb (ptF j)) := fun j => by
    rw [lay_fold, in1_true, e1_true, C.rows.1, C.rows.2]
  have i2 : ∀ j, Packed.Prog.in1 (R.lay cs).Φ (((R.lay cs).P.log (Par.upE a) (Par.upE b)).second (R.lay cs).γ) ((R.lay cs).Φ.e1 j) (XP.emb (ptP i)) =
      ip1 330 ((rowQ R cs b).x (R.lay cs).γ) (rowQ R cs b).y (XP.emb (ptF j)) := fun j =>
    (second_in1 C.hp C.H.ok i cs a b _).trans (by rw [lay_fold, e1_true])
  have i3 := (elts_eq C.hp C.H.ok cs a b (XP.emb (ptP i))).2.2.2.2.1
  vc_start
  vc_step 1
  have em : 1942 = 2 * R.task.M1 - 2 := by omega
  vc_call rowp_spec O C.hp C.H.ok C.H.toParams cs C.hd' C.G bs n10 rfl size_zeros hγ hς hz
  vc_call fold1_spec O h_j_rowp size_zeros hγ
  vc_call lsig_spec O C.hp C.H.ok C.H.toParams cs size_zeros hς
  have w1 := h_j_fold1.2.slice (k := 1) (m := 1942) (by omega)
  vc_call does1 O (terma_spec O bs n10 (to := f.oc) w1 h_j_lsig (by omega))
  have C1 := C.but h_j_terma.1 fun n hn => .inr hn.1
  vc_cut But (f.oc ≤ ·) sx_0 sx ∧ WE sx f.oc 1942 fun j => (R.lay cs).P.Lsig (fun j => XP.emb (ptP j)) R.places (R.lay cs).ς i *
      ip1 R.task.M2 ((rowP R i cs a).x (R.lay cs).γ) (rowP R i cs a).y (XP.emb (ptF (1 + j))) + XP.emb (R.wt ptP i) *
      (ip1 330 ((rowQ R cs b).x (R.lay cs).γ) (rowQ R cs b).y (XP.emb (ptF (1 + j))) -
        eltAt XP b (Packed.Lay.oE R.task + 48 + 12 * j))
  · vc_split
    · have hi := C.sub (k1.1 hc)
      vc_call rowq_spec O C.hp C.H.ok C.H.toParams cs C.hd' C1.G C1.H.bsx C1.H.eng.2.2.2 hi rfl sz_tl
      vc_call fold1_spec O h_j_rowq.1 sz_h hγ
      vc_call wtD_spec O C
      have w2 := h_j_fold1.2.slice (k := 1) (m := 1942) (by omega)
      have w3 := we_at (C1.G.b hi) (k := Packed.Lay.oE R.task + 48) (n := 1942) (by omega)
      have z1 := C1.H.eng.2.2.1
      vc_call does42 O (termb_spec O C1.H.bsx C1.H.eng.2.2.2 (to := f.oc) w2 w3 h_j_wt ⟨by omega, by omega⟩ (.inr ⟨rfl, h_j_terma.2⟩))
      vc
      exact ⟨(h_j_terma.1.mono fun z hz => hz.1).trans (h_j_termb.1.mono fun z hz => hz.1), h_j_termb.2⟩
    · vc
      exact ⟨h_j_terma.1.mono fun z hz => hz.1, h_j_terma.2.congr fun j _ => term_eq _ _ _ _ (by
        rw [wt_zero fun c => hc (k1.2 c)]; exact XP.hom.zero)⟩
  have C2 := C.but hcut.1 fun n hn => .inr hn
  vc_call does3 O (C2.sum O T hk hr h0 (r := 13) (by omega) hcut.2 (by omega) hmx)
  vc
  refine ⟨hcut.1.trans h_j_sum.1, ?_⟩
  have e : ∀ g : Nat → List FP, (tab (2 * R.task.M1 - 2) (· + 1)).flatMap g = (List.range 1942).flatMap fun j => g (j + 1) := fun g => by
    rw [tab, List.flatMap_map, ← em]
  dsimp only
  rw [e]
  refine cast (congrArg (fun l => Wrote { sum := ⟨addPad s.p (.show 13) R.places i l, []⟩ } [] (rd res_0 0) mx hd sx res) ?_) h_j_sum.2.2
  refine Basics.flatMap_congr fun j hj => ?_
  rw [Par.foldTerm, i1, i2, i3 j (by have := List.mem_range.1 hj; omega), Nat.add_comm j 1, show Packed.Lay.oE R.task + 12 * (4 + j) = Packed.Lay.oE R.task + 48 + 12 * j by omega]
end
end Threshold.JPf
