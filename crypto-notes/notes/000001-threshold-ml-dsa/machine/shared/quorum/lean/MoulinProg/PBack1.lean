import MoulinProg.PRelVal
/-! The packed batch: the loops that add sums and store returned shares. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
attribute [local irreducible] fX fY fL
variable (O : Oracle)

theorem bk_one {a : Vec} {o n t : Nat} {f : Nat → FP} (h : W8 a o n f) (ht : t < n) : W8 a (o + 8 * t) 1 fun _ => f t :=
  ⟨by have := h.1; omega, fun i hi => by rw [show i = 0 by omega]; exact h.2 t ht⟩
theorem bk_all {a : Vec} {o n : Nat} {f : Nat → FP} (hs : o + 8 * n ≤ a.size) (h : ∀ t, t < n → W8 a (o + 8 * t) 1 fun _ => f t) : W8 a o n f :=
  ⟨hs, fun i hi => (h i hi).2 0 (by omega)⟩
theorem bk_lay (T : Task) (e : Nat) : e + 8 * (nS T + 12) ≤ xX T e ∧ xY T e = xX T e + 8 * xb T 12 ∧ xL T e = xY T e + 8 * xb T 12 ∧
    xM T e = xL T e + 8 * lb T 12 ∧ xX' T e = xM T e + 8 * T.b ∧ xX' T e ≤ top T e ∧ xB T e = e + 8 * (nS T + 12) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp only [xX, xH, xZ, xQ, xB]; omega
  · simp only [top, xC, xD, xN, xU, xY']; omega
theorem bk_put {s : Vec} (bs : Bnd s 256) (hs : s.size < 2 ^ 40) (v : FP) (o n x : Nat) (h : o + 8 * n + 8 ≤ s.size) (hx : x = v.val) :
    j_pput.Does O [o, n, x] [s] fun _ out => But (Ico (o + 8 * n) (o + 8 * n + 8 * 1)) s (out 0) ∧ W8 (out 0) (o + 8 * n) 1 fun _ => v :=
  (j_pput.spec O s o n x bs h hs (by rw [hx]; exact Nat.lt_trans (val_lt v) (by decide))).mono fun _ out h' =>
    ⟨h'.1, by rw [h'.1.size]; omega, fun i hi => by rw [show i = 0 by omega]; exact h'.2.trans hx⟩
theorem bk_sub (u v : FP) (a b : Nat) (ha : a = u.val) (hb : b = v.val) : j_sub.Does O [a, b, 16291530649] [] fun r _ => r = (u - v).val := by
  subst ha hb
  exact (j_sub.spec O (p := Fields.P) _ _ Md.P (val_lt u) (val_lt v)).mono fun r _ h => by rw [← val_nat h.1, h.2, nat_val, nat_val]
theorem idx_filter (q : Nat → Bool) {v : Nat} (hv : q v = true) : ∀ {n : Nat}, v < n →
    ((List.range n).filter q).idxOf v = ((List.range v).filter q).length ∧ ((List.range v).filter q).length < ((List.range n).filter q).length
  | n + 1, h => by
    rw [List.range_succ, List.filter_append, List.idxOf_append, List.length_append]
    by_cases c : v < n
    · have t := idx_filter q hv c
      rw [if_pos (List.mem_filter.2 ⟨List.mem_range.2 c, hv⟩)]
      exact ⟨t.1, by omega⟩
    · obtain rfl : v = n := by omega
      rw [if_neg fun m => by have := List.mem_range.1 (List.mem_filter.1 m).1; omega]
      simp [hv]
theorem cnt_succ (q : Nat → Bool) (v : Nat) : ((List.range (v + 1)).filter q).length = ((List.range v).filter q).length + if q v then 1 else 0 := by
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : q v <;> simp [h]
theorem cnt_skip (q : Nat → Bool) {u : Nat} : ∀ {v : Nat}, u ≤ v → (∀ x, u ≤ x → x < v → q x = false) →
    ((List.range v).filter q).length = ((List.range u).filter q).length := fun {v} h k => by
  induction v with
  | zero => rw [show u = 0 by omega]
  | succ v ih =>
    by_cases c : u = v + 1
    · rw [c]
    · rw [cnt_succ, k v (by omega) (by omega), ih (by omega) fun x a b => k x a (by omega)]; rfl
theorem at_idx {G : List Place} {i : Place} (hi : i ∈ G) : G.idxOf i < G.length ∧ G[G.idxOf i]! = i := by
  have l := List.idxOf_lt_length_of_mem hi
  exact ⟨l, by rw [getElem!_pos G _ l, List.getElem_idxOf]⟩
theorem next_t {n d t : Nat} (hn : 0 < n) (h : t = d % n) : (if t + 1 = n then 0 else t + 1) = (d + 1) % n := by
  have l := Nat.mod_lt d hn
  subst h
  rw [← Nat.mod_add_mod]
  split
  · next e => rw [e, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm
theorem getP {s : Vec} {o k : Nat} {l : List FP} (h : Has s o (encP l)) (bs : Bnd s 256) (hs : s.size < 2 ^ 40) (hk : k < l.length) :
    j_pget.Does O [o, k, 16291530649] [s] fun r _ => r = (l.getD k 0).val := pget_spec O Md.P (encZ_P l ▸ h) hk bs hs

variable {p : Nat} [FermatPrime p]
/-- The words after the sums of the values below m are added. -/
noncomputable def upTo (q : Nat → Bool) (old ad : Nat → Zp p) (bs gap m x : Nat) : Zp p :=
  if (x < bs ∨ bs + gap ≤ x) ∧ (if x < bs then x else x - gap) < m ∧ q (if x < bs then x else x - gap) = true
  then old x + ad (if x < bs then x else x - gap) else old x
theorem upTo_step {q : Nat → Bool} {old ad : Nat → Zp p} {bs gap m : Nat} (hq : q m = true) (x : Nat) : upTo q old ad bs gap (m + 1) x =
    if x = spot bs gap m then upTo q old ad bs gap m (spot bs gap m) + ad m else upTo q old ad bs gap m x := by
  by_cases c : x = spot bs gap m
  · have e : (if x < bs then x else x - gap) = m := by rw [c, spot]; split <;> (try split) <;> omega
    have r : x < bs ∨ bs + gap ≤ x := by rw [c, spot]; split <;> omega
    rw [if_pos c, ← c, upTo, upTo, e, if_pos ⟨r, by omega, hq⟩, if_neg fun k => by omega]
  · rw [if_neg c, upTo, upTo]
    congr 1
    apply propext
    have : (x < bs ∨ bs + gap ≤ x) → (if x < bs then x else x - gap) ≠ m := fun r e => c (by rw [spot, ← e]; split <;> (try split) <;> omega)
    exact ⟨fun k => ⟨k.1, by have := this k.1; omega, k.2.2⟩, fun k => ⟨k.1, by omega, k.2.2⟩⟩
theorem upTo_skip {q : Nat → Bool} {old ad : Nat → Zp p} {bs gap u v : Nat} (h : u ≤ v) (k : ∀ x, u ≤ x → x < v → q x = false) (x : Nat) :
    upTo q old ad bs gap v x = upTo q old ad bs gap u x := by
  rw [upTo, upTo]
  congr 1
  apply propext
  refine ⟨fun c => ⟨c.1, Nat.lt_of_not_le fun l => ?_, c.2.2⟩, fun c => ⟨c.1, by omega, c.2.2⟩⟩
  have := c.2.2
  rw [k _ l c.2.1] at this
  cases this
theorem aux_sums (hp : Md p) {s0 inp : Vec} (bs : Bnd s0 256) (ss : s0.size < 2 ^ 40) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    {o a n dg me wd nd cnt base gap ws : Nat} {old : Nat → Zp p} {got : List (Zp p)} {Q : Nat → Bool} (hw : ws = 8 ∨ ws = 4 ∧ p = 8380417)
    (h0 : 0 < wd) (h1 : wd ≤ 128) (h2 : cnt < 2 ^ 24) (h3 : base ≤ cnt) (h4 : dg < n) (h5 : n ≤ 128) (h6 : me < n) (h7 : nd ≤ cnt)
    (ha : Wd ws s0 a (cnt + gap) old) (hg : Has inp o (encZ got)) (hn : got.length = ((List.range cnt).filter Q).length)
    (hQ : ∀ v, Q v = decide (rank n me (v / wd) < n - dg - 1)) :
    j_psums.Does O [o, a, n, dg, me, wd, nd, cnt, base, gap, ws, p] [s0, inp] fun _ out => But (Ico a (a + ws * (cnt + gap))) s0 (out 0) ∧
      Wd ws (out 0) a (cnt + gap) (upTo Q old (fun v => got.getD ((List.range v).filter Q).length 0) base gap (min (wd * nd) cnt)) := by
  have sa := ha.1
  have pl : p < 2 ^ 44 := by rcases hp with e | e <;> omega
  have ga : gap < 2 ^ 40 := by rcases hw with e | ⟨e, -⟩ <;> subst e <;> omega
  vc_start
  vc_step 2
  vc_for t = d % n ∧ c = ((List.range (min (wd * d) cnt)).filter Q).length ∧ But (Ico a (a + ws * (cnt + gap))) s0 sx ∧
    Wd ws sx a (cnt + gap) (upTo Q old (fun v => got.getD ((List.range v).filter Q).length 0) base gap (min (wd * d) cnt))
  · exact ⟨by simp, by simp, but_refl bs, ha.congr fun x _ => by rw [upTo, if_neg fun k => by omega]⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have tl : t < n := i1 ▸ Nat.mod_lt _ (by omega)
    have md : wd * d ≤ 128 * 2 ^ 24 := Nat.mul_le_mul h1 (by omega)
    have dv : ∀ x, wd * d ≤ x → x < wd * d + wd → x / wd = d := fun x l r => by
      rw [show x = wd * d + (x - wd * d) by omega, Index.divmod_div _ (by omega)]
    vc_call (j_rank.spec O n me t h5 h6 tl)
    have rk := h_j_rank.1
    rw [i1, rank_mod] at rk
    vc_cut c = ((List.range (min (wd * d + wd) cnt)).filter Q).length ∧ But (Ico a (a + ws * (cnt + gap))) s0 sx ∧
      Wd ws sx a (cnt + gap) (upTo Q old (fun v => got.getD ((List.range v).filter Q).length 0) base gap (min (wd * d + wd) cnt))
    · vc_split
      · vc_for c = ((List.range (min (wd * d + h) cnt)).filter Q).length ∧ But (Ico a (a + ws * (cnt + gap))) s0 sx ∧
          Wd ws sx a (cnt + gap) (upTo Q old (fun v => got.getD ((List.range v).filter Q).length 0) base gap (min (wd * d + h) cnt))
        · exact ⟨i2, i3, i4⟩
        · obtain ⟨j1, j2, j3⟩ := inv
          vc_step 1
          vc_split
          · have qv : Q v = true := by rw [hQ, dv v (by omega) (by omega), ← rk]; exact decide_eq_true hc_0
            have ix := idx_filter Q qv hc
            rw [show min (wd * d + h) cnt = v by omega] at j1 j3
            have sp : spot base gap v < cnt + gap := by unfold spot; split <;> omega
            have mu : ws * spot base gap v + ws ≤ ws * (cnt + gap) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ sp
            have cl : c ≤ v := j1 ▸ Nat.le_trans (List.length_filter_le ..) (by simp)
            have z := j2.size
            have xs : a + ws * (if v < base then v else v + gap) = a + ws * spot base gap v := rfl
            have xl : ws * (if v < base then v else v + gap) ≤ ws * (cnt + gap) := Nat.le_trans (Nat.le_add_right _ ws) mu
            vc_step 1
            rw [xs] at hx
            vc_call (j_pld.spec O sx x ws j2.bnd (by omega) (by omega) (by omega))
            vc_call (pget_spec O hp hg (k := c) (by omega) bi si)
            have e1 := h_j_pld.1
            rw [hx, wd_get j3 sp] at e1
            vc_call (j_add.spec O _ _ hp (e1 ▸ val_lt _) (h_j_pget ▸ val_lt _))
            have ra := h_j_add.1
            vc_call (j_pst.spec O sx x _ ws j2.bnd (by omega) (by omega) (by omega))
            vc
            rw [show min (wd * d + (h + 1)) cnt = v + 1 by omega, cnt_succ, qv]
            rw [hx] at h_j_pst
            refine ⟨by simp only [if_true]; omega, but_trans j2 h_j_pst.1 fun y k => by simp only [Ico] at *; omega, ?_⟩
            refine (wd_put (x := upTo Q old (fun v => got.getD ((List.range v).filter Q).length 0) base gap v (spot base gap v) +
              got.getD ((List.range v).filter Q).length 0) j3 sp h_j_pst.1 ?_).congr fun y _ => (upTo_step qv y).symm
            rw [h_j_pst.2, ← val_nat ra, h_j_add.2, e1, h_j_pget, nat_val, nat_val, j1]
            all_goals omega
          · vc
            rw [show min (wd * d + (h + 1)) cnt = min (wd * d + h) cnt by omega]
            exact ⟨j1, j2, j3⟩
          all_goals omega
        · vc
          exact inv
      · vc
        have k : ∀ x, min (wd * d) cnt ≤ x → x < min (wd * d + wd) cnt → Q x = false := fun x l r => by
          rw [hQ, dv x (by omega) (by omega), ← rk]; exact decide_eq_false hc
        exact ⟨i2.trans (cnt_skip Q (by omega) k).symm, i3, i4.congr fun x _ => (upTo_skip (by omega) k x).symm⟩
      all_goals omega
    · vc
      rw [Nat.mul_add, Nat.mul_one]
      exact ⟨ht.trans (next_t (by omega) i1), hcut⟩
  · vc
    exact inv.2.2
  all_goals omega
theorem aux_ret {s0 inp : Vec} (bs : Bnd s0 256) (ss : s0.size < 2 ^ 40) (bi : Bnd inp 256) (si : inp.size < 2 ^ 40)
    {o a n f me cnt l lo : Nat} {g : Nat → FP} {got : List FP} {Q : Nat → Bool} (h1 : cnt < 2 ^ 24) (h2 : lo ≤ cnt) (h5 : n ≤ 128) (h6 : me < n)
    (ha : W8 s0 a cnt fun _ => 0) (hl : lo < cnt → W8 s0 (l + 8 * lo) (cnt - lo) g) (h4 : a + 8 * cnt ≤ l) (h7 : l < 2 ^ 40)
    (hg : Has inp o (encP got)) (hn : got.length = ((List.range cnt).filter Q).length) (hQ : ∀ v, Q v = decide (f ≤ rank n me v))
    {ret : Nat → FP} (hr : ∀ v, v < cnt → ret v = if Q v then got.getD ((List.range v).filter Q).length 0 else 0) :
    j_pret.Does O [o, a, n, f, me, cnt, l, lo] [s0, inp] fun _ out =>
      But (fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) s0 (out 0) ∧ W8 (out 0) a cnt ret ∧
      (lo < cnt → W8 (out 0) (l + 8 * lo) (cnt - lo) fun t => g t - ret (lo + t)) := by
  have sa := ha.1
  vc_start
  vc_step 2
  vc_for t = d % n ∧ c = ((List.range d).filter Q).length ∧ But (fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) s0 sx ∧
    W8 sx a cnt (fun x => if x < d then ret x else 0) ∧ (lo < cnt → W8 sx (l + 8 * lo) (cnt - lo) fun x => if lo + x < d then g x - ret (lo + x) else g x)
  · exact ⟨by simp, by simp, but_refl bs, ha, hl⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := inv
    have tl : t < n := i1 ▸ Nat.mod_lt _ (by omega)
    have z := i3.size
    have cl : c ≤ d := i2 ▸ Nat.le_trans (List.length_filter_le ..) (by simp)
    have rd' := hr d hi_d
    vc_call (j_rank.spec O n me t h5 h6 tl)
    have rk := h_j_rank.1
    rw [i1, rank_mod] at rk
    vc_cut c = ((List.range (d + 1)).filter Q).length ∧ But (fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) s0 sx ∧
      W8 sx a cnt (fun x => if x < d + 1 then ret x else 0) ∧
      (lo < cnt → W8 sx (l + 8 * lo) (cnt - lo) fun x => if lo + x < d + 1 then g x - ret (lo + x) else g x)
    · vc_split
      · have qv : Q d = true := by rw [hQ, ← rk]; exact decide_eq_true hc
        have ix := idx_filter Q qv hi_d
        rw [qv, if_pos rfl, ← i2] at rd'
        vc_call (getP O hg bi si (k := c) (by omega))
        vc_call (bk_put O i3.bnd (by omega) (ret d) a d x (by omega) (by rw [rd']; exact h_j_pget))
        have B1 := but_trans (q'' := fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) i3 h_j_pput.1 fun y k => by
          simp only [Ico] at *; omega
        have A1 : W8 sx a cnt fun x => if x < d + 1 then ret x else 0 :=
          (wd_put (w8_iff.1 i4) hi_d h_j_pput.1 (h_j_pput.2.2 0 (by omega))).congr fun y _ => by
            by_cases k : y = d
            · rw [if_pos k, if_pos (by omega), k]
            · rw [if_neg k]; congr 1; apply propext; omega
        have L1 := fun k => wd_but (w8_iff.1 (i5 k)) h_j_pput.1 fun y a1 _ k => by have := k.2; omega
        have z1 := B1.size
        vc_cut But (fun x => Ico a (a + 8 * cnt) x ∨ Ico (l + 8 * lo) (l + 8 * cnt) x) s0 sx ∧ W8 sx a cnt (fun x => if x < d + 1 then ret x else 0) ∧
          (lo < cnt → W8 sx (l + 8 * lo) (cnt - lo) fun x => if lo + x < d + 1 then g x - ret (lo + x) else g x)
        · vc_split
          · have L2 := L1 (by omega)
            have s2 := L2.1
            have e := wd_get L2 (k := d - lo) (by omega)
            rw [if_neg (by omega), show l + 8 * lo + 8 * (d - lo) = l + 8 * d by omega] at e
            vc_call (j_pw.spec O sx l d B1.bnd (by omega) (by omega))
            vc_call (bk_sub O (g (d - lo)) (ret d) _ _ (h_j_pw.1.trans e) (by rw [rd']; exact h_j_pget))
            vc_call (bk_put O B1.bnd (by omega) _ l d _ (by omega) h_j_sub)
            vc
            rw [show l + 8 * d = l + 8 * lo + 8 * (d - lo) by omega] at h_j_pput
            refine ⟨but_trans B1 h_j_pput.1 fun y k => by simp only [Ico] at *; omega,
              wd_but A1 h_j_pput.1 fun y _ a2 k => by have := k.1; omega, fun _ => ?_⟩
            refine (wd_put L2 (k := d - lo) (by omega) h_j_pput.1 (h_j_pput.2.2 0 (by omega))).congr fun y _ => ?_
            by_cases k : y = d - lo
            · rw [if_pos k, if_pos (by omega), k, show lo + (d - lo) = d by omega]
            · rw [if_neg k]; congr 1; apply propext; omega
          · vc
            exact ⟨B1, A1, fun k => (L1 k).congr fun y _ => by rw [if_neg (by omega), if_neg (by omega)]⟩
        · vc
          exact ⟨by rw [cnt_succ, qv, ← i2]; exact hc, hcut⟩
      · have qv : Q d = false := by rw [hQ, ← rk]; exact decide_eq_false hc
        rw [qv, if_neg (by simp)] at rd'
        vc
        refine ⟨by rw [cnt_succ, qv]; exact i2, i3, (w8_iff.1 i4).congr fun y _ => ?_, fun k => (w8_iff.1 (i5 k)).congr fun y _ => ?_⟩
        · by_cases k : y = d
          · rw [if_neg (by omega), if_pos (by omega), k, rd']
          · congr 1; apply propext; omega
        · by_cases k : lo + y = d
          · rw [if_neg (by omega), if_pos (by omega), k, rd']; grind
          · congr 1; apply propext; omega
    · vc
      exact ⟨ht.trans (next_t (by omega) i1), hcut⟩
  · vc
    exact ⟨inv.2.2.1, (w8_iff.1 inv.2.2.2.1).congr fun y k => if_pos k, fun k => (w8_iff.1 (inv.2.2.2.2 k)).congr fun y _ => if_pos (by omega)⟩
  all_goals omega
end Threshold.JPf.Pk
