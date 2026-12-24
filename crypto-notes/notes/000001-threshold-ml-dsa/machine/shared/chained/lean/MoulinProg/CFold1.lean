import MoulinProg.CFold1B
/-! The first fold at all its points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

/-- The sums after p columns, at the even and at the odd points. -/
noncomputable def evn (D : RowD) (γ : EP) (p j : Nat) : EP := lsum (List.range p) fun e => D.x γ (D.m * j + e) * D.y (D.m * j + e)
noncomputable def oddS (D : RowD) (γ : EP) (p j : Nat) : EP := lsum (List.range p) fun e =>
  itp (fun i => D.x γ (D.m * i + e)) (zetaL ^ (2 * j + 1)) * itp (fun i => D.y (D.m * i + e)) (zetaL ^ (2 * j + 1))
def Hst (D : RowD) (γ : EP) (h : Vec) (p : Nat) : Prop := h.size = 40960 ∧ AccAt h 0 972 (32583061298 * p) (evn D γ p) ∧
  AccAt h 7776 972 (32583061298 * p) (oddS D γ p)
/-- CLanes of eight columns from b on. -/
def CLanes (D : RowD) (xb ye yo : Vec) (b : Nat) : Prop := xb.size = 7776 ∧ ye.size = 7776 ∧ yo.size = 7776 ∧ ∀ j c, j < 972 → c < 8 →
  rd xb (8 * j + c) = (if D.m * j + (b + c) < D.n then D.u (D.m * j + (b + c)) else 0).val ∧ rd ye (8 * j + c) = (D.yb (D.m * j + (b + c))).val ∧
  rd yo (8 * j + c) = (interp (fun j => zetaL ^ (2 * j)) (List.range 972) (fun i => D.yb (D.m * i + (b + c))) (zetaL ^ (2 * j + 1))).val

variable (O : Oracle)
section
variable {D : RowD} {sx tl q : Vec} (H : RowOk D sx tl q)
include H
theorem column_spec {h w ix x y yt yu xb ye yo rt tw g gam : Vec} {γ : EP} {b c : Nat} (hh : Hst D γ h (8 * b + c)) (hw : Wst D γ w ix (8 * b + c))
    (s1 : x.size = 7776) (s0 : y.size = 7776) (s2 : yt.size = 7776) (s3 : yu.size = 7776) (L : CLanes D xb ye yo (8 * b))
    (T : IsOdd rt tw) (hg : IsW g (scE * γ)) (hγ : IsE XP gam γ)
    (hc : c < 8) (hp : 8 * b + c < D.m) : j_column.Does O [8 * b + c] [h, w, ix, x, y, yt, yu, xb, ye, yo, tl, rt, tw, g, gam, q] fun _ out =>
      Hst D γ (out 0) (8 * b + c + 1) ∧ Wst D γ (out 1) (out 2) (8 * b + c + 1) ∧ (out 3).size = 7776 ∧ (out 4).size = 7776 ∧
        (out 5).size = 7776 ∧ (out 6).size = 7776 := by
  obtain ⟨q7, q8, q9, q11⟩ := H.par
  obtain ⟨m1, m2, nn, nt, w0⟩ := H.sizes
  obtain ⟨l, hl, -⟩ := H.seg
  have sq := hl.size
  have st := H.tail.1
  have N : 972 ≤ 972 := Nat.le_refl _
  have t1 : rt.size = 1944 := T.1.1
  have t2 : tw.size = 972 := T.2.1
  obtain ⟨sh, he, ho⟩ := hh
  obtain ⟨sb, se, so, L⟩ := L
  have pc : (8 * b + c) % 2 ^ 3 = c := by omega
  have sw := hw.1
  have si := hw.2.1
  have sg := hg.1
  have sa : gam.size = 8 := hγ.1.trans dimP
  generalize hp' : 8 * b + c = p at *
  have pc' : p % 8 = c := pc
  have L1 : ∀ j, j < 972 → rd xb (8 * j + p % 8) = (if D.m * j + p < D.n then D.u (D.m * j + p) else 0).val :=
    fun j hj => by rw [pc', ← hp']; exact (L j c hj hc).1
  have L2 : ∀ j, j < 972 → rd ye (8 * j + p % 2 ^ 3) = (D.yb (D.m * j + p)).val := fun j hj => by rw [pc, ← hp']; exact (L j c hj hc).2.1
  have L3 : ∀ j, j < 972 → rd yo (8 * j + p % 2 ^ 3) = (interp (fun j => zetaL ^ (2 * j)) (List.range 972)
      (fun i => D.yb (D.m * i + p)) (zetaL ^ (2 * j + 1))).val := fun j hj => by rw [pc, ← hp']; exact (L j c hj hc).2.2
  clear L pc pc'
  have c8 : p % 2 ^ 3 < 8 := Nat.mod_lt _ (by decide)
  have cut : ∀ {a lo B f}, AccAt a lo 972 B f → AccAt (slice a lo 7776) 0 972 B f := fun h => h.slice
  have c20 : 8 < 2 ^ 20 := by decide
  vc_start
  vc_call left_spec O H s1 hw sb L1 hg hγ (by omega)
  obtain ⟨x1, x2, x3, x4, x5⟩ := h_j_left
  vc_call acc_spec O (n := 972) (size_slice (by omega)) N (cut he) x1 se x2.lazy L2 c8 (by omega)
  obtain ⟨a1, a2⟩ := h_j_acc
  have he1 := a2.put (a := h) (lo := 0) a1 (by omega)
  have ho1 := ho.out (s := h') (o := 0) (.inl (by omega))
  have sh1 : (splice h 0 h').size = 40960 := by rw [size_splice, sh]
  generalize splice h 0 h' = h1 at *
  vc_cut h.size = 40960 ∧ yt.size = 7776 ∧ yu.size = 7776 ∧ AccAt h 0 972 (32583061298 * (p + 1)) (evn D γ (p + 1)) ∧
    AccAt h 7776 972 (32583061298 * p) (oddS D γ p) ∧
    (wide = 1 → RowsE yu 972 fun j => itp (fun i => D.yt (D.m * i + p)) (zetaL ^ (2 * j + 1)))
  · vc_split
    · vc_call right_spec O H s2 (by omega)
      obtain ⟨y1, y2⟩ := h_j_right
      vc_call acce_spec O (n := 972) (size_slice (by omega)) N (cut he1) x1 y1 x2 y2 (by omega)
      obtain ⟨b1, b2⟩ := h_j_acce
      vc_call odd_spec O (c := 8) (y2.whole y1) s3 T c20
      vc
      refine ⟨by simp [*], h_j_odd.2, h_j_odd.1.1, (b2.put b1 (by omega)).congr (by omega) fun j _ => ?_, ho1.out (.inl (by omega)), fun _ => ?_⟩
      · rw [evn, evn, lsum_range_succ, RowD.y_eq D (D.m * j + p)]; exact c_dist ..
      · exact odd_rows (X := fun i => D.yt (D.m * i + p)) h_j_odd.1
    · vc
      refine ⟨sh1, s2, s3, he1.congr (by omega) fun j hj => ?_, ho1, fun e => absurd e (by omega)⟩
      rw [evn, evn, lsum_range_succ, RowD.y_eq D (D.m * j + p), x5 (by omega) j hj]; exact c_dist0 ..
  · obtain ⟨u1, u2, u0, u3, u4, u5⟩ := hcut
    vc_call oddl_spec O (c := 8) (x2.whole x1) s0 T c20
    obtain ⟨o1, o2⟩ := h_j_oddl
    have x6 := odd_lazy (X := fun i => D.x γ (D.m * i + p)) o1
    have x7 : y.size = 7776 := o1.1
    vc_call acc_spec O (n := 972) (size_slice (by omega)) N (cut u4) x7 so x6 L3 c8 (by omega)
    obtain ⟨d1, d2⟩ := h_j_acc
    have ho2 := d2.put (a := h) (lo := 7776) d1 (by omega)
    have he2 := u3.out (s := h') (o := 7776) (.inr (by omega))
    have sh2 : (splice h 7776 h').size = 40960 := by rw [size_splice, u1]
    generalize splice h 7776 h' = h2 at *
    have sp := fun j => itp_split (fun i => D.yb (D.m * i + p)) (fun i => D.yt (D.m * i + p)) (fun i => D.y (D.m * i + p))
      (zetaL ^ (2 * j + 1)) fun i _ => D.y_eq _
    vc_split
    · vc_call norm_spec O o1
      have xa := odd_rows (X := fun i => D.x γ (D.m * i + p)) h_j_norm
      have x8 : y.size = 7776 := h_j_norm.1
      vc_call acce_spec O (n := 972) (size_slice (by omega)) N (cut ho2) x8 u0 xa (u5 (by omega)) (by omega)
      obtain ⟨b1, b2⟩ := h_j_acce
      vc
      refine ⟨⟨by simp [*], he2.out (.inr (by omega)), (b2.put b1 (by omega)).congr (by omega) fun j _ => ?_⟩, x3, o2, x8, u2, u0⟩
      rw [oddS, oddS, lsum_range_succ, sp j]; exact c_dist ..
    · vc
      refine ⟨⟨sh2, he2, ho2.congr (by omega) fun j _ => ?_⟩, x3, o2, x7, u2, u0⟩
      have z : itp (fun i => D.yt (D.m * i + p)) (zetaL ^ (2 * j + 1)) = 0 :=
        lsum_eq_zero fun i hi => by dsimp only; rw [x5 (by omega) i (List.mem_range.1 hi)]; exact Lean.Grind.Semiring.mul_zero _
      rw [oddS, oddS, lsum_range_succ, sp j, z]; exact c_dist0 ..
end
theorem fold1_spec {D : RowD} {h sx tl gam q : Vec} {γ : EP} (H : RowOk D sx tl q) (hh : h.size = 40960) (hγ : IsE XP gam γ) :
    j_fold1.Does O [] [h, sx, tl, gam, q] fun _ out => (out 0).size = 40960 ∧
      RowsE (out 0) 1943 fun j => ip1 D.m (D.x γ) D.y (XP.emb (ptF j)) := by
  obtain ⟨q7, q8, q9, q11⟩ := H.par
  obtain ⟨m1, m2, nn, nt, w0⟩ := H.sizes
  obtain ⟨l, hl, -⟩ := H.seg
  have sq := hl.size
  have st := H.tail.1
  have sa : gam.size = 8 := hγ.1.trans dimP
  have c20 : 8 < 2 ^ 20 := by decide
  vc_start
  vc_call oddtab_spec O size_zeros size_zeros
  have T := h_j_oddtab
  have t1 : rt.size = 1944 := T.1.1
  have t2 : tw.size = 972 := T.2.1
  vc_call epow_spec O Md.P extOk_P (e := 1) (size_zeros.trans dimP.symm) hγ (by decide)
  rw [Lean.Grind.Semiring.pow_one] at h_j_epow
  vc_call wmat_spec O size_zeros h_j_epow
  have hg : IsW g (scE * γ) := h_j_wmat
  vc_call starts_spec O H size_zeros size_zeros hγ
  have W0 : Wst D γ w ix 0 := ⟨h_j_starts.1, h_j_starts.2.1, fun j hj => ⟨(h_j_starts.2.2 j hj).1, fun k => Nat.le_of_eq ((h_j_starts.2.2 j hj).2 k)⟩⟩
  vc_step 1
  have A0 : ∀ lo f, (∀ j, f j = 0) → AccAt (zeros 40960) lo 972 (32583061298 * 0) f := fun lo f e z hz => by
    rw [rd_zeros, e, XP.coord_zero _ (by rw [dimP]; omega), nat_zero]; exact ⟨Nat.le_refl _, Lean.Grind.Semiring.zero_mul _⟩
  vc_for Hst D γ h (min (8 * b) D.m) ∧ Wst D γ w ix (min (8 * b) D.m) ∧ Bnd xb Fields.P ∧ Bnd ye Fields.P
  · rw [show min (8 * 0) D.m = 0 by omega]
    rw [hh]
    exact ⟨⟨by simp, A0 _ _ fun _ => rfl, A0 _ _ fun _ => rfl⟩, W0, Bnd.zeros (by decide), Bnd.zeros (by decide)⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc_call gather_spec O H (by assumption) (by assumption) i3 i4 (show 8 * b < 4096 by omega)
    obtain ⟨c1, c2, c3, c4, c5⟩ := h_j_gather
    vc_step 1
    have y3 : IsV ye (8 * 972) fun z => D.yb (D.m * (z / 8) + (8 * b + z % 8)) :=
      ⟨c2, fun z hz => by
        have := (c5 (z / 8) (z % 8) (by omega) (by omega)).2
        show _ = (D.yb _).val
        rw [RowD.yb, ← Nat.add_assoc, ← this]; congr 1; omega⟩
    vc_call odd_spec O (c := 8) y3 (by assumption) T c20
    have L : CLanes D xb ye yo (8 * b) := ⟨c1, c2, h_j_odd.1.1, fun j c hj hc => by
      have := c5 j c hj hc
      rw [← Nat.add_assoc]
      refine ⟨this.1, this.2, ?_⟩
      rw [h_j_odd.1.get (by omega), show (8 * j + c) / 8 = j by omega]
      refine congrArg _ (interp_congr (fun i _ => ?_) _)
      rw [show (8 * i + (8 * j + c) % 8) / 8 = i by omega, show (8 * i + (8 * j + c) % 8) % 8 = c by omega]⟩
    have so := L.2.2.1
    have sx' : x.size = 7776 := h_j_odd.2
    vc_for Hst D γ h (min (8 * b + c) D.m) ∧ Wst D γ w ix (min (8 * b + c) D.m)
    · exact ⟨i1, i2⟩
    · vc_split
      · rw [show min (8 * b + c) D.m = 8 * b + c by omega] at inv
        vc_call column_spec O H inv.1 inv.2 (by assumption) (by assumption) (by assumption) (by assumption) L T hg hγ (by omega) (by omega)
        vc
        rw [show min (8 * b + (c + 1)) D.m = 8 * b + c + 1 by omega]
        exact ⟨h_j_column.1, h_j_column.2.1⟩
      · vc
        rwa [show min (8 * b + (c + 1)) D.m = min (8 * b + c) D.m by omega]
    · vc
      exact ⟨inv.1, inv.2, c3, c4⟩
  · obtain ⟨⟨s1, he, ho⟩, -⟩ := inv
    rw [show min (8 * ((rd q 11 + 7) / 2 ^ 3)) D.m = D.m by omega] at he ho
    have A : AccAt h 0 1944 (2 ^ 60) fun j => if j < 972 then evn D γ D.m j else oddS D γ D.m (j - 972) := fun z hz => by
      by_cases e : z < 8 * 972
      · have := he z e
        exact ⟨by omega, by dsimp only; rw [if_pos (by omega)]; exact this.2⟩
      · have := ho (z - 8 * 972) (by omega)
        rw [show 7776 + (z - 8 * 972) = 0 + z by omega, show (z - 8 * 972) / 8 = z / 8 - 972 by omega,
          show (z - 8 * 972) % 8 = z % 8 by omega] at this
        exact ⟨by omega, by dsimp only; rw [if_neg (by omega)]; exact this.2⟩
    generalize hF : (fun j => if j < 972 then evn D γ D.m j else oddS D γ D.m (j - 972)) = F at A
    clear he ho
    generalize h = h0 at A s1
    vc_for ∀ z, (z < k → rd h z = (XP.coord (F (z / 8)) (z % 8)).val) ∧ (k ≤ z → rd h z = rd h0 z)
    · exact fun z => ⟨fun _ => by omega, fun _ => rfl⟩
    · have a := A k (by omega)
      rw [Nat.zero_add, ← (inv k).2 (Nat.le_refl _)] at a
      have a1 := a.1
      vc_step 1
      vc_call j_up.spec O (p := Fields.P) _ Md.P h_j_redp.2
      vc
      intro z
      rw [rd_wr]; split
      · next e =>
        obtain ⟨e, -⟩ := e
        subst e
        refine ⟨fun _ => ?_, fun _ => by omega⟩
        rw [← val_nat (p := Fields.P) h_j_up.1, h_j_up.2, ← a.2, h_j_redp.1, nat_mod (p := Fields.P) (Nat.mod_mod _ _)]
        exact congrArg _ (Lean.Grind.CommSemiring.mul_comm ..)
      · exact ⟨fun _ => (inv z).1 (by omega), fun _ => (inv z).2 (by omega)⟩
    · vc
      refine ⟨by omega, by omega, fun z hz => ?_⟩
      rw [(inv z).1 (by omega), ← hF]
      refine congrArg (fun e => (XP.coord e (z % 8)).val) ?_
      have hj : z / 8 < 1944 := by omega
      generalize z / 8 = j at hj
      simp only [ip1, f1_itp, ptF]
      split
      · next e => exact lsum_congr fun _ _ => by rw [itp_node _ e, itp_node _ e]
      · rfl
end Threshold.JPf
