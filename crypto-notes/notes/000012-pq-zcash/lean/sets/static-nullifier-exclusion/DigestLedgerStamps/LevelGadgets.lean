import DigestLedgerStamps.BinaryStepGadgets
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace ClearedLeafRows.SharedGadgets
open TowerField RowChecker Leaf Cell
variable [X : Ctx]
@[simp] theorem b1_b (w) : b1.b w = true := rfl
variable (P : Cell.Par)
def childG (H : Nat → Nat → Bit) (N : Nat → D Kv) (j : Nat) (x : D Kv) : C fun w => dx (x.e w) (Zl P) =
    dx (gt ((H 0 j).b w) (dx ((N 0).e w) (Zl P))) (dx (gt ((H 1 j).b w) (dx ((N 1).e w) (Zl P))) (dx (gt ((H 2 j).b w) (dx ((N 2).e w) (Zl P))) (dx (gt ((H 3 j).b w) (dx ((N 3).e w) (Zl P))) Z))) := do
  let z := cd (Zl P); let ⟨h⟩ ← mixG [(H 0 j, xd (N 0) z), (H 1 j, xd (N 1) z), (H 2 j, xd (N 2) z), (H 3 j, xd (N 3) z)] (xd x z)
  pure ⟨by sp; simpa only [z, mixv, e_xd, e_cd] using h⟩
def startG (k : D3) (nf : D Kv) (z0 z1 z2 : Bit) (g0 g1 g2 g3 : Nat → Bit) : G (D Kv) fun r w =>
    z0.b w = decide (k.1.e w = Z) → z1.b w = decide (k.2.1.e w = Z) → z2.b w = decide (k.2.2.e w = Z) → Canon (e3 k w) → ∀ i,
    (k.2.2.e w ≠ Z → i < 85 ∧ digit (k.1.e w) i = dv g0 w ∧ digit (k.2.1.e w) i = dv g1 w ∧ digit (k.2.2.e w) i = dv g2 w ∧ digit (nf.e w) i = dv g3 w ∧
      ¬ (dv g0 w = dv g3 w ∧ dv g1 w = dv g3 w ∧ dv g2 w = dv g3 w)) → r.e w = newSub P i (e3 k w) (nf.e w) := do
  let ⟨e01, a1⟩ ← eqG g0 g1; let ⟨e02, a2⟩ ← eqG g0 g2; let ⟨e03, a3⟩ ← eqG g0 g3; let ⟨e12, a4⟩ ← eqG g1 g2; let ⟨e13, a5⟩ ← eqG g1 g3; let ⟨e23, a6⟩ ← eqG g2 g3
  let ⟨a, ha⟩ ← andB e01 e02; let ⟨bb, hbb⟩ ← andB (e01.xor e02) e03; let ⟨cq, hcq⟩ ← andB e12 e13; let ⟨dd, hdd⟩ ← andB e03.not e13.not; let ⟨f2, hf2⟩ ← andB e02.not e12.not; let ⟨f3, hf3⟩ ← andB dd e23.not
  let x0 ← nd3; let ⟨n0, hn0⟩ ← hLG P x0; let ⟨s00⟩ ← eqd x0.1 k.1; let ⟨s01⟩ ← mixG [(e01, k.2.1), (e02.xor a, k.2.2), (e03.xor bb, nf)] x0.2.1; let ⟨s02⟩ ← mixG [(a, k.2.2), (bb, nf)] x0.2.2
  let x1 ← nd3; let ⟨n1, hn1⟩ ← hLG P x1; let ⟨s10⟩ ← eqd x1.1 k.2.1; let ⟨s11⟩ ← mixG [(e12, k.2.2), (e13.xor cq, nf)] x1.2.1; let ⟨s12⟩ ← mixG [(cq, nf)] x1.2.2
  let x2 ← nd3; let ⟨n2, hn2⟩ ← hLG P x2; let ⟨s20⟩ ← eqd x2.1 k.2.2; let ⟨s21⟩ ← mixG [(e23, nf)] x2.2.1; let ⟨s22⟩ ← eqd x2.2.2 (cd Z)
  let x3 ← nd3; let ⟨n3, hn3⟩ ← hLG P x3; let ⟨s30⟩ ← mixG [(z2, k.1), (z0.xor z2.not, nf)] x3.1; let ⟨s31⟩ ← mixG [(z2, k.2.1), (z0.xor z1, nf)] x3.2.1; let ⟨s32⟩ ← mixG [(z1.xor z2, nf)] x3.2.2
  let ⟨h0, q0⟩ ← hotG b1 (g0 0) g0; let ⟨m1, p1⟩ ← andB e01.not (g1 0); let ⟨h1, q1⟩ ← hotG e01.not m1 g1
  let ⟨m2, p2⟩ ← andB f2 (g2 0); let ⟨h2, q2⟩ ← hotG f2 m2 g2; let ⟨m3, p3⟩ ← andB f3 (g3 0); let ⟨h3', q3⟩ ← hotG f3 m3 g3
  let y0 ← nd; let y1 ← nd; let ⟨o0, r0⟩ ← hNG P y0 y1; let y2 ← nd; let y3 ← nd; let ⟨o1, r1⟩ ← hNG P y2 y3
  let y4 ← nd; let y5 ← nd; let ⟨o2, r2⟩ ← hNG P y4 y5; let y6 ← nd; let y7 ← nd; let ⟨o3, r3⟩ ← hNG P y6 y7
  let ⟨qa, r4⟩ ← hNG P o0 o1; let ⟨qb, r5⟩ ← hNG P o2 o3; let ⟨nn', r6⟩ ← hNG P qa qb
  let Y := fun j => [y0, y1, y2, y3, y4, y5, y6, y7].getD j y7
  let ⟨ch⟩ ← allC _ (fun j => childG P (fun a => [h0, h1, h2, h3'].getD a h0) (fun a => [n0, n1, n2, n3].getD a n0) j (Y j)) 8
  let ⟨r, hr⟩ ← seld z2.not n3 nn'
  pure ⟨r, by
    sp; intro c0 c1 c2 cn i hs
    simp only [e3, mixv, e_ck, e_cd, e_xor, xor_b, not_b, Canon, List.getD_cons_zero, List.getD_cons_succ, s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32, ha, hbb, hcq, c0, c1, c2] at hn0 hn1 hn2 hn3 hr cn ch ⊢
    rw [hr]; unfold newSub; by_cases z : k.2.2.e w = Z
    · rw [hn3]; by_cases u : k.1.e w = Z
      · simp [u, z, cn.1 u, put]
      · by_cases v : k.2.1.e w = Z <;> simp [u, v, z, put]
    · have v : ¬ k.2.1.e w = Z := fun a => z (cn.2 a)
      have u : ¬ k.1.e w = Z := fun a => v (cn.1 a)
      obtain ⟨hi, d0, d1, d2, d3, df⟩ := hs z
      have n3' : n3.e w = hL P (nf.e w, Z, Z) := by rw [hn3]; simp [u, v, z]
      have K : ∀ j < 8, (Y j).e w = R P (85 - i) (i + 1) ([k.1.e w, k.2.1.e w, k.2.2.e w, nf.e w].filter (digit · i = j)) := fun j hj =>
        child_ok P _ i j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d0 d1 d2 d3 a1 a2 a3 a4 a5 a6 df (by
          rw [ch j hj, q0 rfl j hj, q1 p1 j hj, q2 p2 j hj, q3 p3 j hj, hn0, hn1, hn2, n3', hf3, hf2, hdd]; rfl)
      dsimp only; rw [if_neg u, if_neg v, if_neg z, if_pos (by simp [z]), show 86 - i = 85 - i + 1 by omega, R, if_neg (by simp), oct]
      rw [← K 0 (by omega), ← K 1 (by omega), ← K 2 (by omega), ← K 3 (by omega), ← K 4 (by omega), ← K 5 (by omega), ← K 6 (by omega), ← K 7 (by omega),
        r6, r4, r5, r0, r1, r2, r3]; rfl⟩
structure LS where
  (o o2 : D Kv)
  L : Wv → Lvl
def lvlG (i : Nat) (k lf start : D Kv) (b2 b1 b0 on on' u : Bit) (x : LS) : G LS fun y w => digit (k.e w) i = dg (b2.b w) (b1.b w) (b0.b w) → (on'.b w → on.b w) →
    y.o.e w = up P (digit (k.e w) i) (y.L w) (if on'.b w then x.o.e w else if on.b w then lf.e w else Zl P) ∧ (on.b w = false → y.o.e w = E P 3) ∧
    y.o2.e w = if u.b w then up P (digit (k.e w) i) (y.L w) (x.o2.e w) else start.e w := do
  let z := Zl P; let zo : D Kv := ⟨on.not.v.sc z.a, on.not.v.sc z.b, on.not.v.sc z.c, on.not.v.sc z.d⟩
  let cur ← nd; let ⟨hc⟩ ← mixG [(on', x.o), (on.xor on', lf)] (xd cur zo)
  let ⟨a0, h0⟩ ← twoG P b0 cur x.o2; let ⟨a1, h1⟩ ← twoG P b1 a0.1 a0.2.1; let ⟨a2, h2⟩ ← twoG P b2 a1.1 a1.2.1
  let ⟨em⟩ ← eqIfD on.not a2.1 (cd (E P 3))
  let ⟨o2, ho⟩ ← seld u start a2.2.1
  pure ⟨⟨a2.1, o2, fun w => (a0.2.2 w, a1.2.2 w, a2.2.2 w)⟩, by
    sp; intro hd mo
    have ez : zo.e w = gt (!on.b w) (Zl P) := by simp only [zo, z, D.e, e_sc, on.not.h w hw, not_b]; cases on.b w <;> simp [bitK, Z]
    simp only [e_ck, e_cd, not_b, e_xd, mixv, xor_b, ez] at em hc
    have ec : cur.e w = if on'.b w then x.o.e w else if on.b w then lf.e w else Zl P := by revert mo hc; cases on.b w <;> cases on'.b w <;> simp [dx_eqZ]
    simp only [up, hd, dg_bit]
    exact ⟨by rw [h2.1, h1.1, h0.1, ec], fun a => em (by simp [a]), by rw [ho, h2.2, h1.2, h0.2]⟩⟩
omit X in theorem dig_dx (a b : Dg) (i) (hi : i < 85) : digit a i = dg (tb (dx a b) (3 * i) ^^ tb b (3 * i)) (tb (dx a b) (3 * i + 1) ^^ tb b (3 * i + 1)) (tb (dx a b) (3 * i + 2) ^^ tb b (3 * i + 2)) := by
  simp [tb_dx, digit_eq a i hi, dg]
omit X in theorem dg_inj : ∀ a b c x y z : Bool, dg (a ^^ x) (b ^^ y) (c ^^ z) = dg x y z → a = false ∧ b = false ∧ c = false := by decide
omit X in theorem fin_u (c d n m : Nat) (k S : Dg) (lf : Dg × Dg × Dg) (p : Nat → Lvl) (N : Nat → Dg) (hc : c + d ≤ 85) (nm : n ≤ m) (md : m ≤ d) (cn : Canon lf) (hS : S = newSub P (c + m) lf k) (N0 : N 0 = S)
    (hN : ∀ t < d, N (t + 1) = if d - 1 - t < m then up P (digit k (c + d - 1 - t)) (p (c + d - 1 - t)) (N t) else S)
    (ch : ∀ i < c + m, c + n ≤ i → lf.2.2 ≠ Z ∧ digit lf.1 i = digit k i ∧ digit lf.2.1 i = digit k i ∧ digit lf.2.2 i = digit k i ∧ up P (digit k i) (p i) (Zl P) = E P 3)
    (nc : ¬ ∃ i < c + d, Coll P (p i) (digit k i)) : N d = reroot P c n k p (newSub P (c + n) lf k) n := by
  have A : ∀ t ≤ d - n, N t = newSub P (c + min m (d - t)) lf k := by
    intro t ht; induction t with
    | zero => rw [N0, hS, min_eq_left (by omega)]
    | succ t ih =>
      rw [hN t (by omega)]; split
      · next a =>
        obtain ⟨z, d0, d1, d2, ok⟩ := ch (c + d - 1 - t) (by omega) (by omega)
        have v : ¬ lf.2.1 = Z := fun a => z (cn.2 a)
        have u : ¬ lf.1 = Z := fun a => v (cn.1 a)
        have T : p (c + d - 1 - t) = (E P 0, E P 1, E P 2) := by_contra fun x => nc ⟨_, by omega, x, ok⟩
        rw [ih (by omega), min_eq_right (by omega), min_eq_right (by omega)]; simp only [newSub, u, v, z, if_false]
        rw [show c + (d - t) = c + d - 1 - t + 1 by omega, T, R_chain P _ _ _ _ _ _ d0 d1 d2]; congr 1 <;> omega
      · rw [hS, min_eq_left (by omega)]
  have B : ∀ j ≤ n, N (d - n + j) = reroot P c n k p (newSub P (c + n) lf k) j := by
    intro j hj; induction j with
    | zero => rw [Nat.add_zero, A _ (by omega), min_eq_right (by omega), show d - (d - n) = n by omega]; rfl
    | succ j ih => rw [← Nat.add_assoc, hN _ (by omega), if_pos (by omega), ih (by omega), show c + d - 1 - (d - n + j) = c + n - 1 - j by omega]; rfl
  have := B n (by omega); rwa [show d - n + n = d by omega] at this
def uG (c d : Nat) (rt nf : D Kv) : G (D Kv × (Wv → XW)) fun r w => c + d ≤ 85 → 0 < d → InsW P c d (rt.e w) (nf.e w) (r.1.e w) (r.2 w) := do
  let nl := min (d + 1) (85 - c); let k ← nd3; let ⟨lf, hlf⟩ ← hLG P k
  let ⟨n0⟩ ← neG k.1 nf; let ⟨n1⟩ ← neG k.2.1 nf; let ⟨n2⟩ ← neG k.2.2 nf
  let w0 ← nw; let w1 ← nw; let w2 ← nw; let ⟨z0, c0⟩ ← zG w0 k.1; let ⟨z1, c1⟩ ← zG w1 k.2.1; let ⟨z2, c2⟩ ← zG w2 k.2.2
  let ⟨B0, t0⟩ ← topG (xd k.1 nf) (3 * (c + nl)); let ⟨B1, t1⟩ ← topG (xd k.2.1 nf) (3 * (c + nl)); let ⟨B2, t2⟩ ← topG (xd k.2.2 nf) (3 * (c + nl)); let ⟨B3, t3⟩ ← topG nf (3 * (c + nl))
  let B ← bitv (2 * d); let on := fun l => if l < d then B l else bz; let up := fun l => if l < d then B (d + l) else bz
  let ⟨mo⟩ ← monoG on d; let ⟨mu⟩ ← monoG up d
  let ⟨cv⟩ ← allC _ (fun l => nand (on l) ((on l).xor (up l))) d; let ⟨nc⟩ ← allC _ (fun l => nand z2 ((on l).xor (up l))) d
  let q := fun (b : Nat → Bit) => allC _ (fun l => eqIf ((on l).xor (up l)) (dgK (b (3 * (c + l))) (b (3 * (c + l) + 1)) (b (3 * (c + l) + 2))) (ck 0)) d
  let ⟨x0⟩ ← q B0; let ⟨x1⟩ ← q B1; let ⟨x2⟩ ← q B2
  let st := fun l => (up l).xor (if l = 0 then b1 else up (l - 1)); let m := fun w => cnt (fun l => (up l).b w) d
  have hu : ∀ w, V w → m w ≤ d ∧ ∀ l, (up l).b w = decide (l < m w) := fun w hw => by
    have := cnt_spec (fun l => (up l).b w) d (mu w hw); refine ⟨this.1, fun l => ?_⟩; by_cases a : l < d
    · exact this.2 l a
    · rw [decide_eq_false (by have := this.1; simp only [m]; omega)]; simp [up, a]
  have hm : ∀ w, V w → ∀ l < nl, (st l).b w = decide (l = m w) := fun w hw l _ => by
    simp only [st, xor_b, apply_ite (fun x : Bit => x.b w), (hu w hw).2, b1_b]; rw [Bool.eq_iff_iff]; split <;> simp <;> omega
  let ⟨g0, y0⟩ ← digG nl st (fun t => B0 (3 * c + t)) m hm; let ⟨g1, y1⟩ ← digG nl st (fun t => B1 (3 * c + t)) m hm
  let ⟨g2, y2⟩ ← digG nl st (fun t => B2 (3 * c + t)) m hm; let ⟨g3, y3⟩ ← digG nl st (fun t => B3 (3 * c + t)) m hm
  let i0 ← nw; let i1 ← nw; let i2 ← nw; let ⟨df⟩ ← reqF [((dgK (g0 0) (g0 1) (g0 2), dgK (g1 0) (g1 1) (g1 2), dgK (g2 0) (g2 1) (g2 2)), (i0, i1, i2))] (k3 z2.not.v)
  let ⟨S, hS⟩ ← startG P k nf z0 z1 z2 (fun i => (g0 i).xor (g3 i)) (fun i => (g1 i).xor (g3 i)) (fun i => (g2 i).xor (g3 i)) g3
  let ⟨g, hg⟩ ← trace _ ⟨cd Z, S, fun _ => (Z, Z, Z)⟩ (fun t x => lvlG P (c + d - 1 - t) nf lf S (B3 (3 * (c + d - 1 - t))) (B3 (3 * (c + d - 1 - t) + 1)) (B3 (3 * (c + d - 1 - t) + 2)) (on (d - 1 - t)) (on (d - t)) (up (d - 1 - t)) x) d
  let ⟨rr⟩ ← mixG [(on 0, xd (g d).o lf)] (xd rt lf)
  pure ⟨((g d).o2, fun w => ⟨cnt (fun l => (on l).b w) d, e3 k w, fun i => (g (c + d - i)).L w⟩), by
    sp; intro hc hd
    have cs := cnt_spec (fun l => (on l).b w) d mo; generalize cnt (fun l => (on l).b w) d = n at *
    have ho : ∀ l, (on l).b w = decide (l < n) := fun l => by
      by_cases a : l < d
      · exact cs.2 l a
      · rw [decide_eq_false (by omega)]; simp [on, a]
    have nl1 : nl = min (d + 1) (85 - c) := rfl
    generalize m w = M at hu hm y0 y1 y2 y3
    simp only [xor_b, ho, hu.2, e_xd, e_ck, mixv, BitVec.ofNat_eq_ofNat, dgK_z hw] at cv nc x0 x1 x2 hg rr t0 t1 t2
    have nm : n ≤ M := by
      by_contra a; have := cv M (by omega) (by simp; omega); simp at this; omega
    have G := fun t ht => hg.2 t ht (by rw [t3 _ (by omega) (by omega), t3 _ (by omega) (by omega), t3 _ (by omega) (by omega)]; exact digit_eq _ _ (by omega)) (by simp; omega)
    have G' : ∀ i < c + d, c ≤ i → (g (c + d - i)).o.e w = ClearedLeafRows.up P (digit (nf.e w) i) ((g (c + d - i)).L w) (if i + 1 < c + n then (g (c + d - (i + 1))).o.e w else if i < c + n then lf.e w else Zl P) ∧
        (c + n ≤ i → (g (c + d - i)).o.e w = E P 3) := fun i a b => by
      have := G (c + d - 1 - i) (by omega)
      rw [show c + d - 1 - (c + d - 1 - i) = i by omega, show c + d - 1 - i + 1 = c + d - i by omega, show c + d - 1 - i = c + d - (i + 1) by omega] at this
      have e1 : (d - (c + d - (i + 1)) < n) = (i + 1 < c + n) := propext (by omega)
      have e2 : (d - 1 - (c + d - (i + 1)) < n) = (i < c + n) := propext (by omega)
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, e1, e2] at this
      exact ⟨this.1, fun x => this.2.1 (by omega)⟩
    refine ⟨⟨cs.1, ?_, n0, n1, n2⟩, fun cn => or_iff_not_imp_left.2 fun nco => ?_⟩
    · have A : ∀ j ≤ n, reroot P c n (nf.e w) (fun i => (g (c + d - i)).L w) (lf.e w) j = if j = 0 then lf.e w else (g (d - n + j)).o.e w := by
        intro j hj; induction j with
        | zero => rfl
        | succ j ih =>
          rw [reroot, ih (by omega), if_neg (Nat.succ_ne_zero j), show d - n + (j + 1) = c + d - (c + n - 1 - j) by omega, (G' _ (by omega) (by omega)).1]; congr 1; split
          · rw [if_neg (by omega), if_pos (by omega)]
          · rw [if_pos (by omega), show c + d - (c + n - 1 - j + 1) = d - n + j by omega]
      unfold PathOk; dsimp only; rw [← hlf, A n (by omega)]; split
      · rw [decide_eq_false (by omega)] at rr; simp only [gt_f, dx_Z, dx_eqZ] at rr; rw [rr]
      · rw [show d - n + n = d by omega]; rw [decide_eq_true (by omega)] at rr; simpa [dx_can] using rr.symm
    · refine fin_u P c d n M _ (S.e w) _ _ (fun t => (g t).o2.e w) hc nm hu.1 cn (hS c0 c1 c2 cn _ fun z => ?_) (by rw [hg.1]) (fun t ht => ?_) (fun i a b => ?_) nco
      · have dn : ¬ (((g0 0).b w = false ∧ (g0 1).b w = false ∧ (g0 2).b w = false) ∧ ((g1 0).b w = false ∧ (g1 1).b w = false ∧ (g1 2).b w = false) ∧ ((g2 0).b w = false ∧ (g2 1).b w = false ∧ (g2 2).b w = false)) := by
          intro ⟨a, b, e⟩; have := congrArg T.c0 df
          simp [dotF, F3.e, k3, (dgK_z hw ..).2 a, (dgK_z hw ..).2 b, (dgK_z hw ..).2 e, fadd, fmul, T.zero, z2.not.h w hw, c2, z, bitK] at this
        have ml : M < nl := by
          by_contra a; exact dn (by simp [y0, y1, y2, a])
        have ex : ∀ i, 3 * c + (3 * M + i) = 3 * (c + M) + i := by omega
        simp only [ml, decide_true, Bool.true_and, ex] at y0 y1 y2 y3
        refine ⟨by omega, ?_, ?_, ?_, ?_, fun ⟨a, b, e⟩ => dn ⟨dg_inj _ _ _ _ _ _ a, dg_inj _ _ _ _ _ _ b, dg_inj _ _ _ _ _ _ e⟩⟩ <;>
          simp (disch := omega) only [dv, xor_b, y0, y1, y2, y3, t0, t1, t2, t3, Nat.add_zero]
        · exact dig_dx _ _ _ (by omega)
        · exact dig_dx _ _ _ (by omega)
        · exact dig_dx _ _ _ (by omega)
        · exact digit_eq _ _ (by omega)
      · have := (G t ht).2.2; simp only [decide_eq_true_eq] at this; dsimp only; rw [this, show c + d - (c + d - 1 - t) = t + 1 by omega]
      · have C : (decide (i - c < n) ^^ decide (i - c < M)) = true := by rw [decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
        have x0 := x0 (i - c) (by omega) C; have x1 := x1 (i - c) (by omega) C; have x2 := x2 (i - c) (by omega) C
        rw [show c + (i - c) = i by omega] at x0 x1 x2; simp (disch := omega) only [t0, t1, t2] at x0 x1 x2
        have D : ∀ a : Dg, tb (dx a (nf.e w)) (3 * i) = false ∧ tb (dx a (nf.e w)) (3 * i + 1) = false ∧ tb (dx a (nf.e w)) (3 * i + 2) = false → digit a i = digit (nf.e w) i := fun a h => by
          rw [dig_dx a (nf.e w) i (by omega), h.1, h.2.1, h.2.2, digit_eq _ _ (by omega)]; simp [dg]
        have := G' i (by omega) (by omega); rw [if_neg (by omega), if_neg (by omega)] at this
        exact ⟨fun z => absurd (C.symm.trans (nc (i - c) (by omega) (c2.trans (decide_eq_true z)))) (by decide), D _ x0, D _ x1, D _ x2, this.1.symm.trans (this.2 b)⟩⟩
end ClearedLeafRows.SharedGadgets
