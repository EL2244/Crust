import MoulinProg.PCoin1
/-! The packed batch: the products of the coins. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

open MM.Index (CF Prd Ref evalC prog single oh wA wU mA mU mE mD)
theorem coin_facts (T : Task) {n : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) :
    x0 T n + wideP n * T.G + mOf n * T.G = xb T (n + 1) ∧ xb T (n + 1) ≤ xb T 12 ∧ lb T (n + 1) ≤ lb T 12 ∧
    lb T n + T.cnt n = lb T (n + 1) ∧ (if n < 7 then T.b else 0) ≤ T.cnt n ∧
    T.st n - T.R + T.cnt n ≤ PM T + (if n < 7 then T.b else 0) ∧ mOf n ≤ 766 ∧ rowW n ≤ 8 ∧ rowO n ≤ 10668 := by
  have sv := T.st_vals
  have : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Task.cnt, x0, wideP, mOf, rowW, rowO, xb, lb, PM] <;> omega
theorem log_room {T : Task} {e : Nat} {sx : Vec} (hr : Room T e sx) : e + 8 * (nS T + 12) ≤ xX T e ∧ xY T e = xX T e + 8 * xb T 12 ∧
    xL T e = xY T e + 8 * xb T 12 ∧ xM T e = xL T e + 8 * lb T 12 ∧ xM T e ≤ sx.size := by
  have := hr.top
  refine ⟨by simp only [xX, xH, xZ, xQ, xB]; omega, rfl, rfl, rfl, ?_⟩
  simp only [top, xC, xD, xN, xU, xY', xX'] at this; omega
section
variable {T : Task} {eb me : Nat} {L : Packed.Layout FP EP Place T} {av : Nat → FP} {s0 sx z : Vec} {S SL : Nat → Prop} (hz : Dims T eb me z)
  (h : LG T eb L av s0 S S SL sx)
include hz h
theorem pcmp_spec {w d : Vec} {N x f : Nat} {fw fd : Nat → FP} (hw : IsV w N fw) (hd : IsV d N fd) (hN : N ≤ 64) (hx : x + 2 * N ≤ xb T 12)
    (F : ∀ v, v < N → fX T L av (x + v) = fw v ∧ fY T L av (x + v) = lsum (List.range v) (fun u => fd (Index.flip f N u)) ∧
      fX T L av (x + N + v) = fw v ∧ fY T L av (x + N + v) = fd (Index.flip f N v)) :
    j_pcmp.Does O [x, f] [sx, z, w, d] fun _ out =>
      LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 2 * N)) (fun t => S t ∨ (x ≤ t ∧ t < x + 2 * N)) SL (out 0) := by
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, g47, g48, -⟩ := hz.places
  have sw := hw.size
  have sd := hd.size
  have bw : Bnd w 16291530649 := hw.bnd
  have bd : Bnd d 16291530649 := hd.bnd
  have x12 : xb T 12 < 2 ^ 40 := by have := log_lay T eb; have := h.rm.top; have := h.rm.small; omega
  subst sw
  vc_start
  vc_step 2
  subst hn
  vc_for a = (lsum (List.range v) fun u => fd (Index.flip f w.size u)).val ∧
    LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + v) ∨ (x + w.size ≤ t ∧ t < x + w.size + v))
      (fun t => S t ∨ (x ≤ t ∧ t < x + v) ∨ (x + w.size ≤ t ∧ t < x + w.size + v)) SL sx
  · exact ⟨rfl, h.mono (fun _ c => c.resolve_right (by omega)) (fun _ c => c.resolve_right (by omega)) fun _ => id⟩
  · obtain ⟨i1, i2⟩ := inv
    obtain ⟨f1, f2, f3, f4⟩ := F v (by omega)
    have fl : Index.flip f w.size v < w.size := by unfold Index.flip; split <;> omega
    have ew := hw.get (show v < w.size by omega)
    have ed := hd.get fl
    vc_cut y = (fd (Index.flip f w.size v)).val
    · vc
      all_goals first | omega | exact ed | exact hy.trans ed | (split <;> omega)
    have ey := hcut
    vc_call (putX O i2 _ (x + v) _ g47 (by omega) (by rw [f1]; exact ew))
    vc_call (putY O h_j_pput _ (x + v) _ g48 (by omega) (by rw [f2]; exact i1))
    vc_call (putX O h_j_pput _ (x + w.size + v) _ g47 (by omega) (by rw [f3]; exact ew))
    vc_call (putY O h_j_pput _ (x + w.size + v) _ g48 (by omega) (by rw [f4]; exact ey))
    have k4 := h_j_pput
    vc_call (addP O _ _ _ _ i1 ey)
    vc
    refine ⟨by rw [lsum_range_succ]; omega, k4.mono (fun t c => ?_) (fun t c => ?_) fun _ => id⟩
    all_goals
      by_cases q : S t
      · simp [q]
      · simp only [q, false_or] at c ⊢; omega
  · vc
    exact inv.2.mono (fun _ c => c.imp id fun _ => by omega) (fun _ c => c.imp id fun _ => by omega) fun _ => id
variable {g e : Vec} {ev : Ref → FP} (hg : Regs g ev)
include hg
theorem psingle_spec {x m o w : Nat} {φ : Nat → Prd} (hx : x + m ≤ xb T 12) (hm : m ≤ 766) (hw : w ≤ 8) (ho : o ≤ 10668)
    (F : ∀ k, k < m → (RowIs (o + 2 * w * k) w (φ k).1 ∧ RowIs (o + 2 * w * k + w) w (φ k).2) ∧
      fX T L av (x + k) = evalC ev (φ k).1 ∧ fY T L av (x + k) = evalC ev (φ k).2) :
    j_psingle.Does O [x, m, o, w] [sx, z, g] fun _ out =>
      LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + m)) (fun t => S t ∨ (x ≤ t ∧ t < x + m)) SL (out 0) := by
  have sz := hz.size
  have bz := hz.bnd
  have sg := hg.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, g47, g48, -⟩ := hz.places
  have x12 : xb T 12 < 2 ^ 40 := by have := log_lay T eb; have := h.rm.top; have := h.rm.small; omega
  vc_start
  vc_for LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + k)) (fun t => S t ∨ (x ≤ t ∧ t < x + k)) SL sx
  · exact h.mono (fun _ c => c.resolve_right (by omega)) (fun _ c => c.resolve_right (by omega)) fun _ => id
  · obtain ⟨⟨t1, t2⟩, f1, f2⟩ := F k (by omega)
    have p := t2.1
    vc_call (pform_spec O hg t1)
    vc_call (putX O inv _ (x + k) _ g47 (by omega) (by rw [f1]; exact h_j_pform))
    vc_call (pform_spec O hg t2)
    vc_call (putY O h_j_pput _ (x + k) _ g48 (by omega) (by rw [f2]; exact h_j_pform))
    vc
    refine h_j_pput.mono (fun t c => ?_) (fun t c => ?_) fun _ => id
    all_goals
      by_cases q : S t
      · simp [q]
      · simp only [q, false_or] at c ⊢; omega
  · vc
    exact inv
variable (he : Par8 e)
include he
set_option maxRecDepth 4000 in
theorem pwide7_spec {x : Nat} (hx : x + 512 ≤ xb T 12)
    (F : ∀ r u, r < 64 → u < 8 → fX T L av (x + 8 * r + u) = evalC ev ((prog 7 r).getD u (CF.cst 0, CF.cst 0)).1 ∧
      fY T L av (x + 8 * r + u) = evalC ev ((prog 7 r).getD u (CF.cst 0, CF.cst 0)).2) :
    j_pwide7.Does O [x] [sx, z, g, e] fun _ out =>
      LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 512)) (fun t => S t ∨ (x ≤ t ∧ t < x + 512)) SL (out 0) := by
  have sz := hz.size
  have sg := hg.1
  have se := he.1
  have x12 : xb T 12 < 2 ^ 40 := by have := log_lay T eb; have := h.rm.top; have := h.rm.small; omega
  have h0 := h
  clear h
  vc_start
  vc_for LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 256 * s)) (fun t => S t ∨ (x ≤ t ∧ t < x + 256 * s)) SL sx
  · exact h0.mono (fun _ c => c.resolve_right (by omega)) (fun _ c => c.resolve_right (by omega)) fun _ => id
  · have hs : s < 2 := by omega
    obtain ⟨m1, -, m2⟩ := mons.2.2 s hs
    vc_call (poh_spec O (n := 4) hg he (by omega) sz_h m1)
    have kh := h_j_poh
    vc_for LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 256 * s + 16 * k)) (fun t => S t ∨ (x ≤ t ∧ t < x + 256 * s + 16 * k)) SL sx
    · exact inv
    · have hk : k < 16 := by omega
      vc_call (pscat_spec O (k := 3) (o := 512) (sh := 3 * (15 - k)) kh sz_w (by omega) (by omega) (by omega))
      have kw := h_j_pscat
      vc_call (poh_spec O (n := 3) hg he (by omega) sz_d (m2 (15 - k) (by omega)))
      have kd := h_j_poh
      vc_call (pcmp_spec O hz inv (x := x + 256 * s + 16 * k) (f := 0) kw kd (by omega) (by omega) fun v hv => by
        have a := F (32 * s + 2 * k + 0) v (by omega) hv
        have b := F (32 * s + 2 * k + 1) v (by omega) hv
        rw [prog7 hs hk (by omega), cmp_get _ _ hv, wA_eq] at a b
        rw [if_pos rfl, Index.evalC_sum] at a
        rw [if_neg (by omega)] at b
        rw [show x + 256 * s + 16 * k + v = x + 8 * (32 * s + 2 * k + 0) + v by omega,
          show x + 256 * s + 16 * k + 2 ^ 3 + v = x + 8 * (32 * s + 2 * k + 1) + v by omega]
        exact ⟨a.1, a.2, b.1, b.2⟩)
      vc
      refine h_j_pcmp.mono (fun t c => ?_) (fun t c => ?_) fun _ => id
      all_goals
        by_cases q : S t
        · simp [q]
        · simp only [q, false_or] at c ⊢; omega
    · vc
      exact inv.mono (fun _ c => c.imp id fun _ => by omega) (fun _ c => c.imp id fun _ => by omega) fun _ => id
  · vc
    exact inv
theorem pwide8_spec {x : Nat} (hx : x + 1792 ≤ xb T 12)
    (F : ∀ r u, r < 28 → u < 64 → fX T L av (x + 64 * r + u) = evalC ev ((prog 8 r).getD u (CF.cst 0, CF.cst 0)).1 ∧
      fY T L av (x + 64 * r + u) = evalC ev ((prog 8 r).getD u (CF.cst 0, CF.cst 0)).2) :
    j_pwide8.Does O [x] [sx, z, g, e] fun _ out =>
      LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 1792)) (fun t => S t ∨ (x ≤ t ∧ t < x + 1792)) SL (out 0) := by
  have sz := hz.size
  have sg := hg.1
  have se := he.1
  have x12 : xb T 12 < 2 ^ 40 := by have := log_lay T eb; have := h.rm.top; have := h.rm.small; omega
  have h0 := h
  clear h
  vc_start
  vc_call (poh_spec O (n := 8) hg he (by omega) (by simp) mons.1)
  have kh := h_j_poh
  vc_for LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 128 * k) ∨ (x + 896 ≤ t ∧ t < x + 896 + 128 * k))
    (fun t => S t ∨ (x ≤ t ∧ t < x + 128 * k) ∨ (x + 896 ≤ t ∧ t < x + 896 + 128 * k)) SL sx
  · exact h0.mono (fun _ c => c.resolve_right (by omega)) (fun _ c => c.resolve_right (by omega)) fun _ => id
  · have hk : k < 7 := by omega
    vc_call (poh_spec O (n := 6) hg he (by omega) sz_d (mons.2.1 (6 - k) (by omega)))
    have kd := h_j_poh
    vc_for LG T eb L av s0 (fun t => S t ∨ (x ≤ t ∧ t < x + 128 * (k + min s 1)) ∨ (x + 896 ≤ t ∧ t < x + 896 + 128 * (k + (s - 1))))
      (fun t => S t ∨ (x ≤ t ∧ t < x + 128 * (k + min s 1)) ∨ (x + 896 ≤ t ∧ t < x + 896 + 128 * (k + (s - 1)))) SL sx
    · exact inv
    · have hs : s < 2 := by omega
      vc_call (pscat_spec O (k := 6) (o := 256 * s) (sh := 6 * (6 - k)) kh sz_w (by omega) (by omega) (by omega))
      have kw := h_j_pscat
      vc_call (pcmp_spec O hz inv (x := x + 896 * s + 128 * k) (f := s) kw kd (by omega) (by omega) fun v hv => by
        have a := F (14 * s + 2 * k + 0) v (by omega) hv
        have b := F (14 * s + 2 * k + 1) v (by omega) hv
        rw [prog8 hs hk (by omega), cmp_get _ _ hv, wU_eq _ hs] at a b
        rw [if_pos rfl, Index.evalC_sum] at a
        rw [if_neg (by omega)] at b
        rw [show x + 896 * s + 128 * k + v = x + 64 * (14 * s + 2 * k + 0) + v by omega,
          show x + 896 * s + 128 * k + 2 ^ 6 + v = x + 64 * (14 * s + 2 * k + 1) + v by omega]
        exact ⟨a.1, a.2, b.1, b.2⟩)
      vc
      refine h_j_pcmp.mono (fun t c => ?_) (fun t c => ?_) fun _ => id
      all_goals
        by_cases q : S t
        · simp [q]
        · simp only [q, false_or] at c ⊢; omega
    · vc
      exact inv.mono (fun _ c => c.imp id fun _ => by omega) (fun _ c => c.imp id fun _ => by omega) fun _ => id
  · vc
    exact inv.mono (fun _ c => c.imp id fun _ => by omega) (fun _ c => c.imp id fun _ => by omega) fun _ => id
end
theorem negP (u : FP) (x : Nat) (hx : x = u.val) : j_neg.Does O [x, 16291530649] [] fun r _ => r = (0 - u).val :=
  (j_neg.spec O (p := Fields.P) _ Md.P (by rw [hx]; exact val_lt _)).mono fun r _ k => by
    rw [← val_nat k.1, k.2, hx, nat_val, show (nat 0 : FP) = 0 from rfl]
variable {R : Par} (hp : R.pk) (hR : R.Ok) {eb me : Nat} {z s0 : Vec} (hz : Dims R.task eb me z) (hr : Room R.task eb s0) {cs : List Common}
  {av : Nat → FP} (ha : W8 s0 eb (nS R.task + 12) av)
include hp hR hz hr ha

theorem pcoins_spec {n : Nat} (h5 : 5 ≤ n) (h10 : n ≤ 10) (h0 : ∀ x, base R.task + rb R.task n ≤ x → x < nS R.task → av x = 0)
    (hL : Logged R.task eb (R.lay cs) av (xb R.task n + if n = 5 then 10 * R.task.b else if n = 6 then R.task.b else 0)
      (lb R.task n + if n < 7 then R.task.b else 0) s0) : j_pcoins.Does O [n] [s0, z] fun _ out =>
    But (Ico (xX R.task eb) (xM R.task eb)) s0 (out 0) ∧ Logged R.task eb (R.lay cs) av (xb R.task (n + 1)) (lb R.task (n + 1)) (out 0) := by
  have sz := hz.size
  have bz := hz.bnd
  obtain ⟨-, -, -, -, -, -, -, -, z8, z9, z10, z11, -, -, z14, -⟩ := hz.get
  obtain ⟨z35, -, -, -, -, z40, -⟩ := hz.places
  obtain ⟨v1, v2, v3, v4, -⟩ := hz.vals
  obtain ⟨r1, r2, r3, r4, r5⟩ := log_room hr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := coin_facts R.task h5 h10
  have ss := hr.small
  have x12 : 25 * R.task.b + 4346 * R.task.G = xb R.task 12 := rfl
  have zz : rd z 9 * rd z 14 = R.task.wd * R.task.nmx := by rw [z9, z14]
  have c7 := fun c (hc : c < R.task.G) x u => coin7 hp hR cs (a := av) (x := x) (u := u) hc
  have c8 := fun c (hc : c < R.task.G) x u => coin8 hp hR cs (a := av) (x := x) (u := u) hc
  have c1 := fun c (hc : c < R.task.G) k (hk : k < mOf n) => And.intro (table_pair h5 h10 hk) (coin1 hp hR cs (a := av) h5 h10 hc hk)
  have cl := fun j hj => coin_lin hp hR cs (a := av) (j := j) h5 h10 hj h0
  have G0 := LG.start hr ha (x := x0 R.task n) (by omega) (by omega) hL
  have ew : wideP n * R.task.G = if n = 7 then 512 * R.task.G else if n = 8 then 1792 * R.task.G else 0 := by
    unfold wideP; (repeat' split) <;> simp
  generalize hb : (if n < 7 then R.task.b else 0) = b0 at *
  vc_start
  vc_cut m = mOf n
  · vc
    exact hm
  have e1 := hcut
  vc_cut w = rowW n
  · vc
    exact hw
  have e2 := hcut
  vc_cut o = rowO n
  · vc
    exact ho
  have e3 := hcut
  vc_call (pxb_spec O hz (n := n) (by omega))
  vc_cut xb = x0 R.task n
  · vc
    rw [hxb, h_j_pxb.1, z10]; rfl
  have e4 := hcut
  vc_cut xs = x0 R.task n + wideP n * R.task.G
  · vc
    rw [hxs, e4, z8, ew]
  have e5 := hcut
  vc_call (plb_spec O hz (n := n) (by omega))
  vc_cut lb = Pk.lb R.task n + b0
  · vc
    rw [hlb, h_j_plb.1, z10, hb]
  have e6 := hcut
  vc_call (pmb_spec O hz (n := n) (by omega) (by omega))
  vc_cut mb = R.task.wd * R.task.nmx + R.task.R + (R.task.st n - R.task.R)
  · vc
    rw [hmb, zz, z11, h_j_pmb.1]
  have e7 := hcut
  subst e1 e2 e3 e4 e5 e6 e7
  clear h_j_pxb h_j_plb h_j_pmb zz z9 z11 z14 h0 hL ew
  vc_call (ppar_spec O (by simp))
  have ke := h_j_ppar
  vc_for LG R.task eb (R.lay cs) av s0
    (fun t => t < x0 R.task n + wideP n * c ∨ (x0 R.task n + wideP n * R.task.G ≤ t ∧ t < x0 R.task n + wideP n * R.task.G + mOf n * c))
    (fun t => t < x0 R.task n + wideP n * c ∨ (x0 R.task n + wideP n * R.task.G ≤ t ∧ t < x0 R.task n + wideP n * R.task.G + mOf n * c))
    (· < Pk.lb R.task n + b0) sx
  · exact G0.mono (fun _ => by omega) (fun _ => by omega) fun _ => id
  · have hcG : c < R.task.G := by omega
    have q1 : wideP n * (c + 1) ≤ wideP n * R.task.G := Nat.mul_le_mul_left _ hcG
    have q2 : mOf n * (c + 1) ≤ mOf n * R.task.G := Nat.mul_le_mul_left _ hcG
    rw [Nat.mul_succ] at q1 q2
    vc_call (pregs_spec O hz inv.rm inv.av sz_g hcG)
    have kg := h_j_pregs
    vc_cut LG R.task eb (R.lay cs) av s0
      (fun t => t < x0 R.task n + wideP n * c + wideP n ∨
        (x0 R.task n + wideP n * R.task.G ≤ t ∧ t < x0 R.task n + wideP n * R.task.G + mOf n * c))
      (fun t => t < x0 R.task n + wideP n * c + wideP n ∨
        (x0 R.task n + wideP n * R.task.G ≤ t ∧ t < x0 R.task n + wideP n * R.task.G + mOf n * c))
      (· < Pk.lb R.task n + b0) sx
    · vc_split
      · obtain rfl : n = 7 := by omega
        have w7 : wideP 7 = 512 := rfl
        have w7c : wideP 7 * c = 512 * c := rfl
        vc_call (pwide7_spec O hz inv kg ke (x := x0 R.task 7 + 512 * c) (by omega) (c7 c hcG))
        vc
        exact h_j_pwide7.mono (fun _ => by omega) (fun _ => by omega) fun _ => id
      vc_split
      · obtain rfl : n = 8 := by omega
        have w8 : wideP 8 = 1792 := rfl
        have w8c : wideP 8 * c = 1792 * c := rfl
        vc_call (pwide8_spec O hz inv kg ke (x := x0 R.task 8 + 1792 * c) (by omega) (c8 c hcG))
        vc
        exact h_j_pwide8.mono (fun _ => by omega) (fun _ => by omega) fun _ => id
      · have w0 : wideP n = 0 := by unfold wideP; rw [if_neg (by omega), if_neg (by omega)]
        vc
        exact inv.mono (fun _ => by omega) (fun _ => by omega) fun _ => id
    vc_call (psingle_spec O hz hcut kg (x := x0 R.task n + wideP n * R.task.G + mOf n * c) (by omega) f7 f8 f9 (c1 c hcG))
    vc
    exact h_j_psingle.mono (fun _ => by rw [Nat.mul_succ, Nat.mul_succ]; omega) (fun _ => by rw [Nat.mul_succ, Nat.mul_succ]; omega) fun _ => id
  · have G1 : LG R.task eb (R.lay cs) av s0 (· < Pk.xb R.task (n + 1)) (· < Pk.xb R.task (n + 1)) (· < Pk.lb R.task n + b0) sx :=
      inv.mono (fun _ => by rw [z8]; omega) (fun _ => by rw [z8]; omega) fun _ => id
    vc_call (plb_spec O hz (n := n + 1) (by omega))
    have e8 := h_j_plb.1
    vc_for LG R.task eb (R.lay cs) av s0 (· < Pk.xb R.task (n + 1)) (· < Pk.xb R.task (n + 1)) (· < Pk.lb R.task n + b0 + j) sx
    · exact G1
    · vc_call (getA O inv eb (R.task.wd * R.task.nmx + R.task.R + (R.task.st n - R.task.R) + j) rfl (by omega))
      vc_call (negP O _ _ h_j_pw)
      vc_call (putL O inv _ (Pk.lb R.task n + b0 + j) _ (by omega) (by omega) (by
        rw [cl j (by omega), h_j_neg, imask, Nat.add_assoc (R.task.wd * R.task.nmx + R.task.R)]))
      vc
      exact h_j_pput.mono (fun _ => id) (fun _ => id) fun _ => by omega
    · vc
      exact ⟨inv.but, inv.done f2 f3 (fun _ c => ⟨c, c⟩) fun _ _ => by omega⟩
end Threshold.JPf.Pk
