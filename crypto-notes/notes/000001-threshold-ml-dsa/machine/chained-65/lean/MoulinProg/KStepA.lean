import MoulinProg.KRow
import MoulinProg.KKeyB3
import MoulinProg.KKeyC
import MoulinProg.KTopCode
/-! Contracts: rows of the table, opened values, Reveal; the form of a step. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem row_absorb {a t : Vec} {x x' n m : Nat} {f : Nat → FP} {l : List FP} (ba : Bnd a 256) (sa : a.size < 2 ^ 40) (h : W8 a x n f) (e : x' = x)
    (em : m = 8 * n) (ht : t.toList = encP l) (hl : l.length = n) : j_absorb.Does O [] [slice a x' m, t] fun _ out => (out 0).size = m ∧
      Only a (splice a x' (out 0)) [(x, x + 8 * n)] ∧ W8 (splice a x' (out 0)) x n fun k => l.getD k 0 - f k := by
  subst e em
  have w := Wd.slice (s := 8) h (u := x') (l := 8 * n) (Nat.le_refl _) (Nat.le_refl _) h.1
  rw [Nat.sub_self] at w
  have z : (slice a x' (8 * n)).size = 8 * n := size_slice h.1
  have := h.1
  refine (absorb_spec O ba.slice (by omega) z w ht hl).mono fun _ out ⟨h1, h2, h3⟩ => ⟨h1.trans z, ?_, Wd.splice (s := 8) h3 (u := x') (by omega)⟩
  have := Only.splice (o := x') ba h2 (by omega); rwa [h1, z] at this
theorem row_wt {R : Par} {i : Place} {hd : Vec} (kb : KB R) (ok : R.Ok) (hh : Params R i hd) {n : Nat} (e : n = 2 * R.f + 1) :
    j_wt.Does O [n, 16291530649] [hd] fun r _ => r = (sc Fields.P * R.wt ptP i).val := by
  obtain ⟨-, -, p1, -, p2, -, -, p3⟩ := places_small kb.unpacked.1 ok hh
  obtain ⟨-, p4⟩ := p3 kb.unpacked.2
  have eD : R.places.take n = R.D := by rw [p4, e, Par.D, if_neg kb.unpacked.2]
  have := ok.S_len
  have h := wt_spec O Md.P hh (n := n) (by rw [p4]; omega) p1 p2 (distinct_pt Md.P (p2.sublist (List.take_sublist ..))
    (.inl fun j hj => ok.S_old j (p4 ▸ List.mem_of_mem_take hj)))
  rw [eD] at h
  exact h
theorem krow_get {n : Nat} {l : List Nat} (e : (List.range 20).map (fun k => rd j_rowT.data (20 * n + k)) = l) (x j : Nat) (hx : x = 20 * n + j)
    (hj : j < 20) : rd j_rowT.data x = l.getD j 0 := by
  rw [← e, hx]; simp [List.getD, hj]
/-- The facts of a row in the terms of the program. -/
theorem row_use {R : Par} (kb : KB R) (ok : R.Ok) {r n L : Nat} (h2 : 2 ≤ r) (hr : r < R.k) (en : r - 2 = n) (eL : R.lens.getD (r - 1) 0 = L) :
    (n < 13 ∧ rd j_rowT.data (20 * n) = L ∧ rd j_rowT.data (20 * n + 1) = rel0 R r ∧
      rel0 R (r + 1) = rel0 R r + L ∧ rel0 R r + L ≤ rlK R ∧ L ≤ 9364 ∧ pEnd R r ≤ prK R) ∧
    (∀ a b c, rd j_rowT.data (20 * n + 17) = a → rd j_rowT.data (20 * n + 18) = b → rd j_rowT.data (20 * n + 19) = c →
      maskK R r = (a, b, c) ∧ (c = 0 ∧ a = 0 ∨ rel0 R r ≤ a ∧ a + c ≤ rel0 R r + L) ∧ nsq R + b + c ≤ R.cntP false ∧
      ∀ cs s m, m < c → linAt s R cs (a + m) = - s (.inl (nsq R + b + m))) ∧
    ∃ cum : Nat → Nat, cum 0 = 0 ∧ cum 4 = L ∧ ∀ k, k < 4 → ∀ t p c m, rd j_rowT.data (20 * n + 4 * k + 1) = t →
      rd j_rowT.data (20 * n + 4 * k + 2) = p → rd j_rowT.data (20 * n + 4 * k + 3) = c → rd j_rowT.data (20 * n + 4 * k + 4) = m →
      (t = rel0 R r + cum k ∨ c = 0 ∧ t = rel0 R r) ∧ cum (k + 1) = cum k + c ∧ cum (k + 1) ≤ L ∧ p + m * c ≤ pEnd R r ∧ m ≤ 127 ∧ Seg R t p c m := by
  have hg := kb.key ok
  obtain ⟨k15, np, nr, -⟩ := numG hg ok
  obtain ⟨cc, t0, p0, c0, m0, t1, p1, c1, m1, t2, p2, c2, m2, t3, p3, c3, m3, tm, cm, nm, e,
    ⟨f1, f2, f3, f4, f5, f6, f8, f9, f10, f11, g0, g1, g2, g3, f14, f15⟩, ⟨b0, b1, b2, b3⟩, s0, s1, s2, s3, hm⟩ := rowG hg ok h2 (k15 ▸ hr)
  subst en eL
  have ee := krow_get e
  refine ⟨⟨by omega, (ee (20 * (r - 2)) 0 rfl (by decide)).trans f1, (ee _ 1 rfl (by decide)).trans f2, f3, nr ▸ f4, f5, np ▸ f6⟩,
    fun a b c x1 x2 x3 => ?_, fun k => [0, c0, c0 + c1, c0 + c1 + c2].getD k (R.lens.getD (r - 1) 0), rfl, rfl, fun k hk t p c m x1 x2 x3 x4 => ?_⟩
  · refine ⟨by rw [maskK, x1, x2, x3], ?_⟩
    rw [ee _ 17 rfl (by decide)] at x1; rw [ee _ 18 rfl (by decide)] at x2; rw [ee _ 19 rfl (by decide)] at x3
    subst x1 x2 x3
    exact ⟨f14, (cntG hg).1 ▸ f15, hm⟩
  · rw [ee _ (4 * k + 1) (by omega) (by omega)] at x1
    rw [ee _ (4 * k + 2) (by omega) (by omega)] at x2
    rw [ee _ (4 * k + 3) (by omega) (by omega)] at x3
    rw [ee _ (4 * k + 4) (by omega) (by omega)] at x4
    subst x1 x2 x3 x4
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact ⟨.inl f2, (Nat.zero_add _).symm, show c0 ≤ _ by omega, g0, b0, s0⟩
    · exact ⟨f9, rfl, show c0 + c1 ≤ _ by omega, g1, b1, s1⟩
    · exact ⟨f10, rfl, show c0 + c1 + c2 ≤ _ by omega, g2, b2, s2⟩
    · exact ⟨f11, f8.symm, Nat.le_refl _, g3, b3, s3⟩
theorem row_lin {a b : Vec} {z r0 L t c : Nat} {f g : Nat → FP} (o1 : Only a b [(z + 8 * t, z + 8 * t + 8 * c)]) (w : W8 b (z + 8 * t) c g)
    (h : c = 0 ∨ r0 ≤ t ∧ t + c ≤ r0 + L) (hg : ∀ m, m < c → f (t + m) = g m) (hs : z + 8 * (r0 + L) ≤ a.size)
    (hl : ∀ n, r0 ≤ n → n < r0 + L → n < t ∨ t + c ≤ n → W8 a (z + 8 * n) 1 fun _ => f n) : W8 b (z + 8 * r0) L fun j => f (r0 + j) :=
  W8.one (fun j hj => by
    by_cases x : r0 + j < t ∨ t + c ≤ r0 + j
    · have := o1.w (hl _ (by omega) (by omega) x) (by simp; omega)
      rwa [Nat.mul_add, ← Nat.add_assoc] at this
    · refine W8.at w (k := r0 + j - t) (by omega) (by omega) fun y hy => ?_
      rw [← hg _ (by omega)]; exact congrArg f (by omega)) (by have := o1.1; omega)
theorem row_kseg {R : Par} {cs s} {a0 a : Vec} {x y z pe r0 L tmp n t p c m w x1 x2 x3 x4 : Nat} {u : FP}
    (X : W8 a0 x pe fun n => (prodAt s R cs n).1) (Y : W8 a0 y pe fun n => (prodAt s R cs n).2)
    (Z : W8 a0 (z + 8 * r0) L fun j => linAt s R cs (r0 + j)) (i1 : Only a0 a [(tmp, tmp + 8 * L)])
    (i2 : W8 a tmp n fun j => u * relAt s R cs (r0 + j)) (h : x + 8 * pe ≤ tmp ∧ y + 8 * pe ≤ tmp ∧ z + 8 * (r0 + L) ≤ tmp ∧ tmp + 8 * L ≤ a0.size ∧ a0.size < 2 ^ 40)
    (y1 : t = r0 + n ∨ c = 0 ∧ t = r0) (y3 : n + c ≤ L) (y4 : p + m * c ≤ pe) (y5 : m ≤ 127) (y6 : Seg R t p c m) (hw : w = (sc Fields.P * u).val)
    (e : x1 = tmp + 8 * (t - r0) ∧ x2 = x + 8 * p ∧ x3 = y + 8 * p ∧ x4 = z + 8 * t) :
    j_kseg.Does O [x1, x2, x3, x4, c, m, w] [a] fun _ out => Only a0 (out 0) [(tmp, tmp + 8 * L)] ∧ W8 (out 0) tmp (n + c) fun j => u * relAt s R cs (r0 + j) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  have s2 := i1.1
  refine (kseg_spec O i1.2.1 (by omega) (c := u) (f := fun q => (prodAt s R cs (p + q)).1) (g := fun q => (prodAt s R cs (p + q)).2)
    (l := fun j => linAt s R cs (t + j)) (W8.at (i1.w X (by simp; omega)) (k := p) rfl y4 fun _ _ => rfl)
    (W8.at (i1.w Y (by simp; omega)) (k := p) rfl y4 fun _ _ => rfl)
    (W8.at (i1.w Z (by simp; omega)) (k := t - r0) (by omega) (by omega) fun j _ => congrArg _ (by omega)) y5 hw (by omega) (by omega)).mono
    fun _ out ⟨z1, z2⟩ => ⟨i1.trans z1 (by simp; omega), ?_⟩
  rcases y1 with y1 | ⟨y1, y1'⟩
  · refine Wd.join (s := 8) (z1.w i2 (by simp; omega)) (W8.at z2 (k := 0) (by omega) (by omega) fun j hj => ?_)
    rw [Nat.zero_add, ← Nat.add_assoc r0, ← y1, y6 cs s j hj]; simp only [Nat.add_assoc]
  · subst y1; exact z1.w i2 (by simp; omega)
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {v : View} {key : E2E.Vec} {k : Key} {hd px a ks d inp ix res : Vec} {s : Val → FP}
  {cs : List Common} (hO : Tied O o) (kb : KB R) (hh : HdrK R i hd px a) (hk : Keys o R i rid v.s key hd ks) (hd' : IsD R d)
include kb hh hd' in
theorem took_spec {r : Nat} {t : Vec} (h2 : 2 ≤ r) (hr : r < R.k) (hl : LogTo R cs s r a) (ht : t.toList = encP (cs.getD r .nil).sum.p)
    (hn : (cs.getD r .nil).sum.p.length = R.lens.getD (r - 1) 0) : j_took.Does O [r - 2] [a, t, d] fun _ out =>
      Only a (out 0) [(oZ R + 8 * rel0 R r, oZ R + 8 * rel0 R (r + 1))] ∧ W8 (out 0) (oZ R) (rel0 R (r + 1)) (zOf (R.log cs) s) := by
  obtain ⟨⟨n20, f1, f2, f3, f4, f5, -⟩, -⟩ := row_use kb hh.ok h2 hr rfl rfl
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, -⟩ := row_lay kb.unpacked.1 hh
  obtain ⟨sd, -, -, -, -, -, -, d6, -⟩ := hd'.row
  have m0 := congrArg (8 * ·) f1
  have ba := hh.bsx
  generalize r - 2 = n at *
  vc_start
  vc_call (row_absorb O ba l13 (hl.lin h2) (by omega) m0 ht hn)
  vc
  obtain ⟨-, k1, k2⟩ := h_j_absorb
  refine ⟨by rw [f3, Nat.mul_add 8 (rel0 R r), ← Nat.add_assoc (oZ R)]; exact k1, ?_⟩
  rw [f3]
  refine Wd.join (s := 8) (k1.w hl.z (by simp)) (Wd.congr (s := 8) k2 fun j hj => ?_)
  rw [zOf, (log_R cs s kb hh.ok).2.2, zp_at cs kb (by omega) hr hj]; rfl
include hO kb hh hk hd' in
/-- The log is complete up to the working masks of the round. -/
theorem reveal_spec {r t : Nat} (hi : i ∈ R.D) (h2 : 2 ≤ r) (hr : r < R.k) (h9 : rd hd 9 = r + 1) (ht : word hd 288 ≤ t ∧ t ≤ word hd 288 + 42096)
    (hA : W8 a (oA R) (R.cntP false) fun n => s (.inl n)) (hx : W8 a (oX R) (pEnd R r) fun n => (prodAt s R cs n).1)
    (hy : W8 a (oY R) (pEnd R r) fun n => (prodAt s R cs n).2) (hz : W8 a (oZ R) (rel0 R r) (zOf (R.log cs) s))
    (hl : ∀ n, rel0 R r ≤ n → n < rel0 R (r + 1) → n < (maskK R r).1 ∨ (maskK R r).1 + (maskK R r).2.2 ≤ n →
      W8 a (oZ R + 8 * n) 1 fun _ => linAt s R cs n) :
    j_reveal.Does O [r - 2, t] [a, hd, ks, d] fun e out =>
      Only a (out 0) [(oZ R + 8 * rel0 R r, oZ R + 8 * rel0 R (r + 1)), (t, a.size)] ∧ LogTo R cs s r (out 0) ∧
      Text (out 0) t e (encP (addPad v.s.p (.show (r + 2)) R.D i
        (tab (R.lens.getD (r - 1) 0) fun j => R.wt ptP i * relAt s R cs (rel0 R r + j)))) ∧ e + 340 ≤ word hd 288 + 43000 + 6 * R.lens.getD (r - 1) 0 := by
  obtain ⟨D, rfl⟩ : ∃ D, D = t := ⟨t, rfl⟩
  generalize en : r - 2 = n
  generalize eL : R.lens.getD (r - 1) 0 = L
  obtain ⟨⟨n20, g0, g1, f3, f4, f5, f6⟩, mk, cum, q0, q3, sg⟩ := row_use kb hh.ok h2 hr en eL
  obtain ⟨em, f14, f15, hm⟩ := mk _ _ _ rfl rfl rfl
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := row_lay kb.unpacked.1 hh
  obtain ⟨sd, d0, -, -, -, d4, d5, d6, -, -, -, -, -, -, d16⟩ := hd'.row
  rw [em, f3] at hl
  have l1' : oA R + 8 * R.cntP false ≤ oX R := by omega
  have l7' : oZ R + 8 * rlK R ≤ oE R := by omega
  clear mk em l1 l2 l3 l4 l7 l8 l9
  have ba := hh.bsx; have bh := hh.bnd; have sh := hh.size; have h3 := hh.par.2.2.1; have fl := hh.ok.f_le
  have rk : r < 15 := by have := (numG (kb.key hh.ok) hh.ok).1; omega
  have w288 : Num.le (slice hd 288 8).toList 0 8 = oE R := (le_slice_zero (Nat.le_refl _)).trans l10
  have lz : ∀ n, lenZ 16291530649 n = lenP n := fun n => by simp [lenZ]
  have lp : lenP L ≤ 6 * L := by unfold lenP; omega
  vc_start
  vc
  vc_call (row_wt O kb hh.ok hh.toParams (by omega))
  vc_call (submask_spec O ba l13 (f := fun _ => 0) (g := fun k => s (.inl (nsq R + rd j_rowT.data (20 * n + 18) + k)))
    (W8.at hA (k := nsq R + rd j_rowT.data (20 * n + 18)) (by rw [d0, d16]) f15 fun _ _ => rfl) (by omega) (by omega) (by omega))
  obtain ⟨o1, m1⟩ := h_j_submask
  rw [d6] at o1 m1
  generalize rd j_rowT.data (20 * n + 19) = nm at o1 m1 f14 f15 hm hl
  generalize rd j_rowT.data (20 * n + 17) = tm at o1 m1 f14 hm hl
  have Zl := row_lin (f := linAt s R cs) o1 m1 (f14.imp (·.1) id) (fun m x => by rw [hm cs s m x, if_neg (by decide)]; grind) (by omega) hl
  have o2 : Only a_0 a [(oZ R + 8 * rel0 R r, oZ R + 8 * (rel0 R r + L))] := (Only.refl ba []).trans o1 (by simp; omega)
  clear o1 m1 hm f14 f15 hl
  have X := o2.w hx (by simp; omega)
  have Y := o2.w hy (by simp; omega)
  have Z := o2.w hz (by simp)
  have tm' : tmp = oE R + 43000 + 6 * L := by omega
  have cL : c = L := by omega
  have rm : oX R + 8 * pEnd R r ≤ tmp ∧ oY R + 8 * pEnd R r ≤ tmp ∧ oZ R + 8 * (rel0 R r + L) ≤ tmp ∧ tmp + 8 * L ≤ a.size ∧ a.size < 2 ^ 40 := by omega
  vc_for Only a₀ a [(tmp, tmp + 8 * L)] ∧ W8 a tmp (cum k) fun j => R.wt ptP i * relAt s R cs (rel0 R r + j)
  · exact ⟨Only.refl o2.2.1 _, by rw [q0]; exact kl_nil (by omega)⟩
  · obtain ⟨i1, i2⟩ := inv
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := sg k hi_k _ _ _ _ rfl rfl rfl rfl
    vc
    vc_call (row_kseg O X Y Zl i1 i2 rm y1 (by omega) y4 y5 y6 h_j_wt (by omega))
    vc
    rw [y2]; exact h_j_kseg
  · obtain ⟨i1, i2⟩ := inv
    rw [q3, ← cL] at i2
    have s2 := i1.1
    vc_call (showw_spec O i1.2.1 (by omega) hO kb hh.ok hh.toParams hk hi (r := r + 2) (by omega) (by omega) i2 (by omega) (by rw [cL]; omega))
    vc
    obtain ⟨z1, z2⟩ := h_j_showw
    rw [cL] at z1 z2
    have s3 := z1.1; have s4 := o2.1
    have o3 := i1.trans z1 (ts := [(D, a.size)]) (by simp; omega)
    refine ⟨o2.trans o3 (by simp; omega), ⟨o3.w X (by simp; omega), o3.w Y (by simp; omega), o3.w Z (by simp; omega), fun _ => ?_⟩, ⟨z2, ?_⟩, ?_⟩
    · rw [eL]; exact o3.w Zl (by simp; omega)
    · rw [kl_length_encP, h_j_bytes.1, lz, cL]; simp [addPad, tab]
    · rw [h_j_bytes.1, lz, cL]; omega

/-- A step takes the reply y, with the common part c, after the replies tr; cs goes on from the common parts of tr and c. -/
structure StepIn (o : Ops) (R : Par) (i : Place) (rid : Y) (v : View) (tr : List Reply) (y : Got) (rc : Nat) (c : Common) (cs : List Common)
    (hd inp ix res : Vec) (t : Nat) : Prop where
  round : rd hd 9 = tr.length + 2
  loc : Located (runPlan R i tr.length rc) y inp ix
  res : res.size = 4
  start : word hd 288 + 48 ≤ t ∧ t ≤ word hd 288 + 40048
  sum : c.sum = y.1.x.com.sum
  ents : c.ents = y.1.x.com.ents
  word : c.word = match y.1.x.com.word with
    | .salt b => if R.kind = .batch ∧ tr.length = 1 then auditOf (nAud R) (nPairs R) b (o.ro (.pub (.audit rid b))).byte else .salt b
    | w => w
  more : tr.map (·.com) ++ [c] <+: cs
/-- The result r, the state, and the text of the next message after its 48 zeros. -/
def StepOut (o : Ops) (R : Par) (i : Place) (v : View) (key : E2E.Vec) (k : Key) (tr : List Reply) (x : Reply) (cs : List Common)
    (hd px a ks : Vec) (t r : Nat) (px' a' res' : Vec) : Prop :=
  let tr' := tr ++ [x]; let m := R.send v key i tr'
  HdrK R i hd px' a' ∧ Only a a' [(8192, oA R), (oX R, oC R), (t, a.size)] ∧ res'.size = 4 ∧ t ≤ rd res' 1 ∧ rd res' 1 < 2 ^ 41 ∧ r ≤ 2 ∧
  (r = 0 ↔ ¬ R.Form i tr.length x) ∧ (r = 2 ↔ R.Form i tr.length x ∧ R.test (tr.map (·.com)) x.com) ∧
  (r = 2 → InvK o R i k (R.shP v i tr') (R.shQ v i tr') cs tr'.length px' a' ∧ (cs = tr'.map (·.com) → tr'.length < R.k → m.ent = .nil ∧
    Text a' t (rd res' 1) ((if m.seeds = [] then [] else (audOf R cs).map (seedAt ks)).flatten ++ encM ({ m with seeds := [] }, [])) ∧
    rd res' 1 + 48 ≤ t + mxK R + 4096 ∧ rd res' 1 + 48 < t + (2 ^ 25 - 2 ^ 19)))
end Threshold.JPf
