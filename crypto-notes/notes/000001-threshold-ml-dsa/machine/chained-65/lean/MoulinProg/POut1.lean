import MoulinProg.PSecond
/-! Moves of words, candidates, and the loop over the outputs. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem encQ_getD {l : List Fq} {t k : Nat} (ht : t < l.length) (hk : k < 3) : (encQ l).getD (3 * t + k) 0 = (l.getD t 0).val / 256 ^ k % 256 := by
  induction l generalizing t with
  | nil => cases ht
  | cons a l ih =>
    have e : encQ (a :: l) = a.val / 256 ^ 0 % 256 :: a.val / 256 ^ 1 % 256 :: a.val / 256 ^ 2 % 256 :: encQ l := rfl
    rw [e]
    cases t with
    | zero =>
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    | succ t =>
      rw [show 3 * (t + 1) + k = 3 * t + k + 1 + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simpa using ht)
theorem ld3N (s : Vec) (hs : s.size = 3) (bs : Bnd s 256) : j_ld3.Does O [] [s] fun r _ => r = rd s 0 + rd s 1 * 2 ^ 8 + rd s 2 * 2 ^ 16 := by
  vc_start
  vc
  rfl
theorem bit_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = bit q := by
  by_cases c : p
  · rw [bit_pos c, bit_pos (h.1 c)]
  · rw [bit_neg c, bit_neg fun d => c (h.2 d)]
theorem but_wr {a0 a : Vec} {q : Nat → Prop} {i v : Nat} (h : But q a0 a) (hq : q i) (hv : v < 256) : But q a0 (wr a i v) :=
  ⟨size_wr.trans h.size, h.bnd.wr hv, fun n hn => (rd_wr_ne fun e : n = i => hn (by rw [e]; exact hq)).trans (h.same n hn)⟩
theorem val_one {x : FP} : x.val = 1 ↔ x = 1 := ⟨fun h => val_inj (h.trans rfl), fun h => h ▸ rfl⟩
theorem val_le_one {x : FP} : x.val ≤ 1 ↔ x = 0 ∨ x = 1 :=
  ⟨fun h => (Nat.le_one_iff_eq_zero_or_eq_one.1 h).imp (fun e => val_inj (e.trans rfl)) val_one.1, fun h => by rcases h with rfl | rfl <;> decide +kernel⟩
theorem td_val {T : Task} (L : Packed.Layout FP EP Place T) (b : Nat → FP) (j g : Nat) :
    evA b (L.tdA j g) = if j < 2 * T.G then L.word j g else b (T.un (T.n11 j) g) + L.word j g := by
  unfold Packed.Layout.tdA
  split <;> simp only [evA, Packed.Aff.fn, lsum_cons, lsum_nil] <;> grind
theorem pmove_spec (sx : Vec) (b a n c : Nat) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (hb : b + n ≤ sx.size) (h : c ≠ 0 → b + n ≤ a ∧ a + n ≤ sx.size) :
    j_pmove.Does O [b, a, n, c] [sx] fun _ out => But (Ico b (b + n)) sx (out 0) ∧ ∀ t, t < n → rd (out 0) (b + t) = if c = 0 then 0 else rd sx (a + t) := by
  vc_start
  vc_for But (Ico b (b + t)) sx₀ sx ∧ ∀ k, k < t → rd sx (b + k) = if c = 0 then 0 else rd sx₀ (a + k)
  · exact ⟨but_refl bs, fun k hk => absurd hk (by omega)⟩
  · have bx := inv.1.bnd
    have key : ∀ v, v < 256 → (v = if c = 0 then 0 else rd sx_0 (a + t)) → But (Ico b (b + (t + 1))) sx_0 (wr sx (b + t) v) ∧
        ∀ k, k < t + 1 → rd (wr sx (b + t) v) (b + k) = if c = 0 then 0 else rd sx_0 (a + k) := fun v hv e =>
      ⟨but_wr (but_mono inv.1 fun x hx => by unfold Ico at *; omega) (by unfold Ico; omega) hv, fun k hk => by
        by_cases d : k = t
        · rw [d, rd_wr_same (by omega), e]
        · rw [rd_wr_ne (by omega), inv.2 k (by omega)]⟩
    by_cases d : c = 0
    · vc
      · exact key _ (by decide) (if_pos d).symm
      all_goals first | omega | exact absurd d hc
    · have := h d
      vc
      · exact absurd hc d
      · exact key _ (bx _) (by rw [if_neg d]; exact inv.1.same _ (by unfold Ico; omega))
      all_goals omega
  · vc
    exact inv
theorem moveN {p : Nat} [FermatPrime p] {s n : Nat} (f : Nat → Zp p) {sx : Vec} (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (b a m c : Nat) (e : m = s * n)
    (hb : b + m ≤ sx.size) (h : c ≠ 0 → b + m ≤ a ∧ Wd s sx a n f) : j_pmove.Does O [b, a, m, c] [sx] fun _ out =>
      But (Ico b (b + m)) sx (out 0) ∧ Wd s (out 0) b n fun k => if c = 0 then 0 else f k := by
  subst e
  refine (pmove_spec O sx b a _ c bs ss hb fun d => ⟨(h d).1, (h d).2.1⟩).mono fun _ out g => ⟨g.1, ?_⟩
  by_cases d : c = 0
  · simp only [d, if_true] at g ⊢
    exact Wd.zeros (fun k h1 h2 => by
      have := g.2 (k - b) (by omega)
      rwa [show b + (k - b) = k by omega] at this) (by rw [g.1.size]; exact hb)
  · simp only [d, if_false] at g ⊢
    refine ⟨by rw [g.1.size]; exact hb, fun k hk => (le_same fun j hj => ?_).trans (((h d).2).2 k hk)⟩
    have : s * k + j < s * n := Index.divmod_lt hj hk
    rw [getD_toList, getD_toList, Nat.add_assoc, Nat.add_assoc, g.2 _ this]
theorem wd_ext {p : Nat} [FermatPrime p] {s o n m y : Nat} {a b : Vec} {f g : Nat → Zp p} {hi : Nat} (h : Wd s a o n f) (hb : But (Ico y hi) a b)
    (h' : Wd s b y m g) (ey : y = o + s * n) (e : ∀ k, k < m → g k = f (n + k)) : Wd s b o (n + m) f := by
  subst ey
  exact (wd_but h hb fun x h1 h2 => by unfold Ico; omega).join (h'.congr e)
section
variable {R : Par} {cs cs' : List Common}
theorem opened_eq {l : List FP} (hw : (cs.getD 9 .nil).word = .vals l) (j h : Nat) : R.opened cs j h = l.getD (R.kap * j + h) 0 := by
  simp only [Par.opened, hw]
theorem cand_val {l : List FP} (hw : (cs.getD 9 .nil).word = .vals l) {a : Nat} (ha : a < R.T) : (R.cand cs a).isSome ↔
    (l.getD (R.kap * (2 * (a / R.kap)) + a % R.kap) 0).val = 1 ∧ (l.getD (R.kap * (2 * (a / R.kap) + 1) + a % R.kap) 0).val = 1 := by
  simp only [Par.cand, Par.candP, opened_eq hw, val_one, ha, true_and]
  split
  · next h => exact ⟨fun _ => h, fun _ => rfl⟩
  · next h => exact ⟨nofun, fun g => absurd g h⟩
theorem cand_eq {a t : Nat} (h : R.candP cs a = some t) : t = 2 * (a / R.kap) := by
  simp only [Par.candP] at h
  split at h <;> cases h
  rfl
theorem lay_live : (R.lay cs).live = R.live cs := rfl
theorem lay_word : (R.lay cs).word = R.opened cs := rfl
theorem late_congr (h1 : cs'.getD 1 .nil = cs.getD 1 .nil) (h5 : cs'.getD 5 .nil = cs.getD 5 .nil) (h9 : cs'.getD 9 .nil = cs.getD 9 .nil) :
    R.candP cs' = R.candP cs ∧ ∀ b u, R.outP cs' b u = R.outP cs b u := by
  have a : R.live cs' = R.live cs := funext fun x => by unfold Par.live Par.pDraw; rw [h1]
  have c : R.opened cs' = R.opened cs := funext fun x => funext fun y => by simp only [Par.opened, h9]
  have d : Par.uSum cs' = Par.uSum cs := funext fun x => by simp only [Par.uSum, h5]
  have e : R.candP cs' = R.candP cs := funext fun x => by simp only [Par.candP, c]
  refine ⟨e, fun b u => ?_⟩
  simp only [Par.outP, Packed.Layout.ncA, Packed.Layout.tdA, lay_live, lay_word, a, c, d, e]
theorem com_append {tr l : List Reply} {n : Nat} (h : n < tr.length) : ((tr ++ l).map (·.com)).getD n .nil = (tr.map (·.com)).getD n .nil := by
  rw [List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h), ← List.getD_eq_getElem?_getD]
theorem out_p (b : Nat → FP) (u : Nat → Fq) {a m : Nat} (ha : a < R.K) (hK : R.K ≤ 32) (hm : m < 3464) : (R.outP cs b u).p (E2E.base a + m) =
    if m < 2816 then evA b ((R.lay cs).ncA (R.task.crd a m).1 (R.task.crd a m).2)
    else b (oU R.task + (648 * a + (m - 2816))) + Par.uSum cs (648 * a + (m - 2816)) := by
  simp only [Par.outP, E2E.base, E2E.xb]
  rw [if_neg (by omega), if_neg (by omega), show (2816 + 3710 * a + m - 2816) / 3710 = a by omega, show (2816 + 3710 * a + m - 2816) % 3710 = m by omega,
    if_pos hm, if_neg (by omega)]
  rfl
theorem out_t (b : Nat → FP) (u : Nat → Fq) {t m : Nat} (ht : t < 80) (hm : m < 246) : (R.outP cs b u).p (E2E.base t + 3464 + m) =
    match R.candP cs t with
    | none => 0
    | some c => evA b ((R.lay cs).tdA (2 * R.task.G + 123 * c + m) (t % R.kap)) := by
  simp only [Par.outP, E2E.base, E2E.xb]
  rw [if_neg (by omega), if_neg (by omega), show (2816 + 3710 * t + 3464 + m - 2816) / 3710 = t by omega,
    show (2816 + 3710 * t + 3464 + m - 2816) % 3710 = 3464 + m by omega, if_neg (by omega), Nat.add_sub_cancel_left]
  rfl
theorem out_x (b : Nat → FP) (u : Nat → Fq) {n : Nat} (hn : n < nExt R.K R.S.length) (hS : R.S.length ≤ 128) :
    (R.outP cs b u).p (E2E.xb + 8192 * (n / xs R) + n % xs R) = b (oX R.task + n) := by
  have s0 : 0 < xs R := by unfold xs; omega
  have s1 : n % xs R < xs R := Nat.mod_lt _ s0
  have s2 : n / xs R < nPh := (Nat.div_lt_iff_lt_mul s0).2 hn
  have s3 : xs R = 10 + 60 * R.S.length := rfl
  have e1 : (E2E.xb + 8192 * (n / xs R) + n % xs R - E2E.xb) / 8192 = n / xs R := by omega
  have e2 : (E2E.xb + 8192 * (n / xs R) + n % xs R - E2E.xb) % 8192 = n % xs R := by omega
  have x0 : E2E.xb = 411520 := rfl
  simp only [Par.outP]
  rw [if_neg (by omega), if_pos (by omega), if_pos (by simp only [Par.inX, e1, e2, decide_eq_true_eq]; omega), Par.xNo, e1, e2, ← s3, Nat.div_add_mod]
theorem out_q (b : Nat → FP) (u : Nat → Fq) {a m : Nat} (ha : a < R.K) (hm : m < 2816) : (R.outP cs b u).q (2816 * a + m) =
    u (2816 * R.live cs a + m) := by
  simp only [Par.outP]
  rw [show (2816 * a + m) / 2816 = a by omega, show (2816 * a + m) % 2816 = m by omega, if_pos ha]
end
theorem moveZ {p : Nat} [FermatPrime p] {s n : Nat} (f : Nat → Zp p) {sx : Vec} (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (b a m c : Nat) (e : m = s * n)
    (hb : b + m ≤ sx.size) (h : c ≠ 0 → b + m ≤ a ∧ Wd s sx a n f) (h0 : c = 0 → ∀ k, k < n → f k = 0) :
    j_pmove.Does O [b, a, m, c] [sx] fun _ out => But (Ico b (b + m)) sx (out 0) ∧ Wd s (out 0) b n f :=
  (moveN O f bs ss b a m c e hb h).mono fun _ _ g => ⟨g.1, g.2.congr fun k hk => by
    split
    · next d => exact (h0 d k hk).symm
    · rfl⟩
theorem stN {s x : Vec} {o : Nat} {f : Nat → FP} (h : IsV x 256 f) (hs : o + 2048 ≤ s.size) : j_st.Does O [] [slice s o 2048, x] fun _ out =>
    (out 0).size = 2048 ∧ Bnd (out 0) 256 ∧ Wd 8 (out 0) 0 256 f := st_spec O Md.P h (size_slice hs) (by decide)
theorem pout_gen {sx z lv cd : Vec} {K X e : Nat} {zp : Nat → FP} {zn zt : Nat → Nat → FP} {zx : Nat → FP} {zq : Nat → Fq} (bs : Bnd sx 256)
    (ss : sx.size < 2 ^ 40) (sz : z.size = 64) (bz : Bnd z (2 ^ 41)) (g3 : rd z 3 = K) (hK : K ≤ 32) (g2 : 0 < rd z 2) (g2' : rd z 2 ≤ 63) (g8 : rd z 8 ≤ 42)
    (g60 : rd z 60 = X) (hX : X ≤ 184560) (he : 30720 + 38976 * K + 1968 * 80 + 8 * X ≤ e)
    (e0 : e ≤ sx.size) (e1 : e ≤ rd z 36) (e2 : e ≤ rd z 37) (e3 : e ≤ rd z 44) (e4 : e ≤ rd z 46) (h1 : lv.size = 32) (h2 : ∀ a, a < K → rd lv a < 64)
    (h3 : cd.size = 80) (h4 : Bnd cd 256) (h0 : W8 sx (rd z 36 + 8 * rd z 28) 2816 zp) (hx : W8 sx (rd z 36 + 8 * (rd z 29 + 648 * K)) X zx)
    (hn : ∀ t, t < 80 → rd cd t = 0 → ∀ m, m < 246 → zt t m = 0)
    (ht : ∀ t, t < 80 → rd cd t ≠ 0 → W8 sx (rd z 46 + 8 * (248 * rd z 8 * (t % rd z 2) + 2 * rd z 8 + 246 * (t / rd z 2))) 246 (zt t))
    (hs : ∀ a, a < K → (∀ s, But (Ico 8192 e) sx s → ∀ i (x : Vec), i < 11 → x.size = 256 →
        j_ppolyx.Does O [11 * a + i] [x, s, z] fun _ out => IsV (out 0) 256 fun j => zn a (256 * i + j)) ∧
      W8 sx (rd z 44 + 5184 * a) 648 (fun k => zn a (2816 + k)) ∧ W4 sx (rd z 37 + 11264 * rd lv a) 2816 fun k => zq (2816 * a + k)) :
    j_pout.Does O [] [sx, z, lv, cd] fun _ out => But (Ico 8192 e) sx (out 0) ∧ W8 (out 0) 8192 2816 zp ∧
      (∀ a, a < K → W8 (out 0) (30720 + 27712 * a) 3464 (zn a)) ∧ W4 (out 0) (30720 + 27712 * K) (2816 * K) zq ∧
      (∀ t, t < 80 → W8 (out 0) (30720 + 38976 * K + 1968 * t) 246 (zt t)) ∧ W8 (out 0) (30720 + 38976 * K + 157440) X zx := by
  have b0 := h0.1
  have bx := hx.1
  have b3 : rd z 3 ≤ 32 := by omega
  vc_start
  vc
  vc_call moveZ O (s := 8) (n := 2816) zp bs ss _ _ _ _ (by omega) (by omega) (fun _ => ⟨by omega, h0⟩) fun d => absurd d (by decide)
  have k0 := h_j_pmove
  vc_for But (Ico 8192 e) sx_0 sx ∧ W8 sx 8192 2816 zp ∧ (∀ n, n < a → W8 sx (30720 + 27712 * n) 3464 (zn n)) ∧ W4 sx (30720 + 27712 * K) (2816 * a) zq
  · exact ⟨but_mono k0.1 fun y hy => by unfold Ico at *; omega, k0.2, fun _ h => absurd h (by omega), by have := k0.1.size; omega,
      fun _ hi => absurd hi (by omega)⟩
  · have a0 : a < K := by omega
    have a9 := h2 a a0
    have ba : a < 32 := by omega
    clear k0 h_j_pmove
    vc
    vc_for But (Ico 8192 e) sx_0 sx ∧ W8 sx 8192 2816 zp ∧ (∀ n, n < a → W8 sx (30720 + 27712 * n) 3464 (zn n)) ∧
      W4 sx (30720 + 27712 * K) (2816 * a) zq ∧ W8 sx (30720 + 27712 * a) (256 * i) (zn a)
    · exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2, w8_nil (by have := inv.1.size; omega)⟩
    · have si := inv.1.size
      vc_call (fun (v : Vec) (hv : v.size = 256) => (hs a a0).1 _ inv.1 i v hi_i hv)
      vc_call stN O h_j_ppolyx (by omega)
      have k0 := h_j_st
      vc
      have k1 := but_splice (o := o + 2048 * i) inv.1.bnd k0.2.1 (by omega)
      rw [k0.1] at k1
      have k2 := k0.2.2.splice (a := sx) (u := o + 2048 * i) (by omega)
      rw [Nat.add_zero] at k2
      rw [show 256 * (i + 1) = 256 * i + 256 by omega]
      exact ⟨but_trans inv.1 k1 fun y hy => by unfold Ico at *; omega, wd_but (s := 8) inv.2.1 k1 fun y h1 h2 => by unfold Ico; omega,
        fun n hn => wd_but (s := 8) (inv.2.2.1 n hn) k1 fun y h1 h2 => by unfold Ico; omega,
        wd_but (s := 4) inv.2.2.2.1 k1 fun y h1 h2 => by unfold Ico; omega,
        wd_ext (s := 8) inv.2.2.2.2 k1 k2 (by omega) fun k _ => rfl⟩
      all_goals omega
    · have si := inv.1.size
      vc_call moveZ O (s := 8) (n := 648) (fun k => zn a (2816 + k)) inv.1.bnd (by omega) _ _ _ _ (by omega) (by omega)
        (fun d => ⟨by omega, wd_but (s := 8) (hs a a0).2.1 inv.1 fun x h1 h2 => by unfold Ico; omega⟩) fun d => absurd d (by decide)
      have k1 := h_j_pmove
      have d1 := but_trans inv.1 k1.1 (q'' := Ico 8192 e) fun y hy => by unfold Ico at *; omega
      have w1 := wd_ext (s := 8) inv.2.2.2.2 k1.1 k1.2 (by omega) fun k hk => rfl
      have s1 := d1.size
      vc_call moveZ O (s := 4) (n := 2816) (fun k => zq (2816 * a + k)) d1.bnd (by omega) _ _ _ _ (by omega) (by omega)
        (fun d => ⟨by omega, wd_but (s := 4) (hs a a0).2.2 d1 fun x h1 h2 => by unfold Ico; omega⟩) fun d => absurd d (by decide)
      have k3 := h_j_pmove
      vc
      refine ⟨but_trans d1 k3.1 fun y hy => by unfold Ico at *; omega,
        wd_but (s := 8) (wd_but (s := 8) inv.2.1 k1.1 fun y h1 h2 => by unfold Ico; omega) k3.1 fun y h1 h2 => by unfold Ico; omega, fun n hn => ?_, ?_⟩
      · by_cases c : n = a
        · subst c; exact wd_but (s := 8) w1 k3.1 fun y h1 h2 => by unfold Ico; omega
        · exact wd_but (s := 8) (wd_but (s := 8) (inv.2.2.1 n (by omega)) k1.1 fun y h1 h2 => by unfold Ico; omega) k3.1 fun y h1 h2 => by unfold Ico; omega
      · rw [show 2816 * (a + 1) = 2816 * a + 2816 by omega]
        exact wd_ext (s := 4) (wd_but (s := 4) inv.2.2.2.1 k1.1 fun y h1 h2 => by unfold Ico; omega) k3.1 k3.2 (by omega) fun k hk => rfl
      all_goals omega
    all_goals omega
  · try rw [g3] at inv
    have i1 := inv
    clear inv
    vc_for But (Ico 8192 e) sx_0 sx ∧ W8 sx 8192 2816 zp ∧ (∀ n, n < K → W8 sx (30720 + 27712 * n) 3464 (zn n)) ∧
      W4 sx (30720 + 27712 * K) (2816 * K) zq ∧ ∀ n, n < t → W8 sx (30720 + 38976 * K + 1968 * n) 246 (zt n)
    · exact ⟨i1.1, i1.2.1, i1.2.2.1, i1.2.2.2, fun _ h => absurd h (by omega)⟩
    · have si := inv.1.size
      have c2 : t % rd z 2 ≤ 63 := by have := Nat.mod_lt t g2; omega
      have c3 : t / rd z 2 ≤ 80 := Nat.le_trans (Nat.div_le_self ..) (by omega)
      have c4 := h4 t
      vc_call moveZ O (s := 8) (n := 246) (zt t) inv.1.bnd (by omega) _ _ _ _ (by omega) (by omega)
        (fun d => ⟨by omega, wd_but (s := 8) (ht t hi_t d) inv.1 fun x h1 h2 => by unfold Ico; omega⟩) fun d k hk => hn t hi_t d _ hk
      have k2 := h_j_pmove
      vc
      refine ⟨but_trans inv.1 k2.1 fun y hy => by unfold Ico at *; omega, wd_but (s := 8) inv.2.1 k2.1 fun y h1 h2 => by unfold Ico; omega,
        fun n hn => wd_but (s := 8) (inv.2.2.1 n hn) k2.1 fun y h1 h2 => by unfold Ico; omega,
        wd_but (s := 4) inv.2.2.2.1 k2.1 fun y h1 h2 => by unfold Ico; omega, fun n hn => ?_⟩
      by_cases c : n = t
      · subst c; rw [← hu]; exact k2.2
      · exact wd_but (s := 8) (inv.2.2.2.2 n (by omega)) k2.1 fun y h1 h2 => by unfold Ico; omega
      all_goals omega
    · have si := inv.1.size
      vc_call moveZ O (s := 8) (n := X) zx inv.1.bnd (by omega) _ _ _ _ (by omega) (by omega)
        (fun d => ⟨by omega, wd_but (s := 8) hx inv.1 fun x h1 h2 => by unfold Ico; omega⟩) fun d => absurd d (by decide)
      have k2 := h_j_pmove
      vc
      refine ⟨but_trans inv.1 k2.1 fun y hy => by unfold Ico at *; omega, wd_but (s := 8) inv.2.1 k2.1 fun y h1 h2 => by unfold Ico; omega,
        fun n hn => wd_but (s := 8) (inv.2.2.1 n hn) k2.1 fun y h1 h2 => by unfold Ico; omega,
        wd_but (s := 4) inv.2.2.2.1 k2.1 fun y h1 h2 => by unfold Ico; omega,
        fun n hn => wd_but (s := 8) (inv.2.2.2.2 n hn) k2.1 fun y h1 h2 => by unfold Ico; omega, ?_⟩
      rw [← hu]; exact k2.2
      all_goals omega
end Threshold.JPf.Pk
