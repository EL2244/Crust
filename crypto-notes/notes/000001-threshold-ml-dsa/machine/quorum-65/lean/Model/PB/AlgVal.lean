import Model.PB.AlgSto
import Model.PB.AlgExt
namespace E2E.PB.Alg
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (toq ofInts)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo tab

theorem lsum_range_eq {R : Type} [CommRing R] (n : Nat) (f : Nat → R) : MM.lsum (List.range n) f = Sig.sumTo n f := by
  induction n with
  | zero => rw [Sig.sumTo_zero]; rfl
  | succ n ih => rw [lsum_range_succ, Sig.sumTo_succ, ih]
theorem toL_eq (a : Sig.NP Int) : toL a = Sig.NP.map (Sig.NP.isHom_intCast (S := FP)) a :=
  Sig.NP.ext_coeff fun j hj => by rw [toL, Sig.NP.coeff_ofCoeffs _ hj]; rfl
theorem toL_polys (x : Nat → Int) (i : Nat) : toL (polys x i) = .ofCoeffs fun j => (x (256 * i + j) : FP) :=
  ofCoeffs_congr fun j hj => by rw [polys, Sig.NP.coeff_ofCoeffs _ hj]
theorem polyP_eq {v : Nat → FP} {o i : Nat} {x : Nat → Int} (h : ∀ j, j < 256 → v (o + 256 * i + j) = (x (256 * i + j) : FP)) :
    polyP v o i = toL (polys x i) := (ofCoeffs_congr h).trans (toL_polys x i).symm
theorem polyQ_eq {v : Nat → Fq} {o i : Nat} {x : Nat → Int} (h : ∀ j, j < 256 → v (o + 256 * i + j) = (x (256 * i + j) : Fq)) :
    polyQ v o i = polysQ x i := ofCoeffs_congr h
theorem polysQ_congr {x y : Nat → Int} {i : Nat} (h : ∀ j, j < 256 → x (256 * i + j) = y (256 * i + j)) : polysQ x i = polysQ y i :=
  ofCoeffs_congr (u := fun j => (x (256 * i + j) : Fq)) (v := fun j => (y (256 * i + j) : Fq)) fun j hj => by rw [h j hj]
theorem polyQ_congr {u v : Nat → Fq} {o i : Nat} (h : ∀ j, j < 256 → u (o + 256 * i + j) = v (o + 256 * i + j)) :
    polyQ u o i = polyQ v o i := ofCoeffs_congr h
theorem abar_congr (A : Mat) {x y : Nat → Sig.Assemble.Rq} (h : ∀ i, i < 11 → x i = y i) {r : Nat} (hr : r < 6) :
    abar A x r = abar A y r := by
  unfold abar Sig.Assemble.matVec
  rw [h (5 + r) (by omega), Sig.sumTo_congr fun l hl => by rw [h l (by omega)]]
theorem gam_conj (s : Nat → Int) : (rowL.Gam s).conj = rowL.Gam s := by
  unfold Lighter.Row.Gam Lighter.Level.auto
  rw [Sig.NP.conj_sumTo]
  exact Sig.sumTo_congr fun i _ => by rw [Sig.NP.conj_mul, Sig.NP.conj_C, Sig.mul_conj_selfconj]
theorem expo_eq (s x : Nat → Int) (c : Sig.NP Int) : rowL.expo s x c =
    -(Sig.NP.ip c (Sig.sumTo 11 fun i => polys x i * (polys s i).conj) + (c * c.conj).coeff 0 * (rowL.Gam s).coeff 0 +
      2 * Sig.sum127 (c * c.conj) (rowL.Gam s)) := by
  have h := Sig.NP.ip_selfconj (Sig.mul_conj_selfconj c) (gam_conj s)
  rw [Sig.NP.mul_conj_128] at h
  show -Sig.NP.ip c (Sig.sumTo 11 fun i => polys x i * (polys s i).conj) - Sig.NP.ip (c * c.conj) (rowL.Gam s) = _
  rw [h]; unfold Sig.sum127; grind
theorem expo_cast (s x : Nat → Int) (c : Sig.NP Int) : ((rowL.expo s x c : Int) : FP) =
    -(Sig.NP.ip (toL c) (Sig.sumTo 11 fun i => toL (polys x i) * (toL (polys s i)).conj) +
      (toL (c * c.conj)).coeff 0 * (((rowL.Gam s).coeff 0 : Int) : FP) + 2 * Sig.sum127 (toL (c * c.conj)) (toL (rowL.Gam s))) := by
  have H := Sig.NP.isHom_intCast (S := FP)
  have a := Sig.NP.map_ip H c (Sig.sumTo 11 fun i => polys x i * (polys s i).conj)
  have b := Sig.map_sum127 H (c * c.conj) (rowL.Gam s)
  have m : Sig.NP.map H (Sig.sumTo 11 fun i => polys x i * (polys s i).conj) =
      Sig.sumTo 11 fun i => Sig.NP.map H (polys x i) * (Sig.NP.map H (polys s i)).conj := by
    rw [(Sig.NP.isHom_map H).map_sumTo]; exact Sig.sumTo_congr fun i _ => (Sig.NP.isHom_map H).map_mul _ _
  rw [m] at a
  simp only [toL_eq]
  rw [expo_eq, Ring.intCast_neg, Ring.intCast_add, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul,
    show (((2 : Int)) : FP) = 2 from Ring.intCast_ofNat 2, ← a, ← b]
  rfl
theorem sumTo_one {n j0 : Nat} (f : Nat → FP) (h0 : j0 < n) (h : ∀ j, j < n → j ≠ j0 → f j = 0) : Sig.sumTo n f = f j0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Sig.sumTo_succ]
    by_cases e : j0 = n
    · subst e; rw [Sig.sumTo_eq_zero fun j hj => h j (by omega) (by omega)]; grind
    · rw [ih (by omega) fun j hj => h j (by omega), h n (by omega) (Ne.symm e)]; grind
theorem admits_cell (v : Int) (r : Nat) : rowL.Admits v (2 ^ 27 * (r / 2 ^ 27) : Nat) ↔ rowL.Admits v r := by
  have g : ∀ a b : Int, a / @Nat.cast Int instNatCastInt 134217728 = b / @Nat.cast Int instNatCastInt 134217728 →
      (rowL.Admits v a ↔ rowL.Admits v b) := fun a b h => by unfold Lighter.Row.Admits; simp only [h]
  refine g _ _ ?_
  show @Nat.cast Int instNatCastInt (2 ^ 27 * (r / 2 ^ 27)) / _ = @Nat.cast Int instNatCastInt r / _
  omega

section
variable (E : Env) (k : FKey)
theorem hidK_s (w : Nat → Int) {n : Nat} (h : n < 2816) : (hidK k w).p n = (k.s n : FP) := by
  simp only [hidK, hk]; rw [if_pos (by omega), if_pos h]
theorem hid_seed' (w : Nat → Int) (b : Sec) : form E (hidK k w) b .seed = ⟨tab 12 fun _ => 0, []⟩ := by
  simp only [form]
  refine vec_ext (tab_congr fun n hn => ?_) rfl
  simp only [hidK]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
theorem hid_tz' (w : Nat → Int) (b : Sec) (d : Vec) : form E (hidK k w) b (.tz k.rho d) = ⟨[], tOf (E.xa k.rho) k.s⟩ := by
  simp only [form, tOf]
  refine vec_ext rfl (tab_congr fun n hn => ?_)
  rw [abar_congr _ (x := polyQ (hidK k w).q 0) (y := polysQ k.s) (r := n / 256) (fun i hi => polyQ_eq fun j hj => by
    simp only [hidK, Nat.zero_add]; rw [if_pos (by omega)]) (by omega)]
theorem rowV_cast {F : Type} [Field F] (V : List (List Int)) (l : Nat) (s : Nat → Int)
    (x : Nat → F) (hx : ∀ n, n < 2816 → x n = (s n : F)) (y : Int) :
    rowV V x l + (y : F) = ((Sig.sumTo 2816 (fun n => (V.getD l []).getD n 0 * s n) + y : Int) : F) := by
  rw [Ring.intCast_add, Sig.intCast_sumTo, rowV, lsum_range_eq]
  exact congrArg (· + (y : F)) (Sig.sumTo_congr fun n hn => by rw [Ring.intCast_mul, hx n hn])
theorem hid_tee' (w : Nat → Int) (b : Sec) (V : List (List Int)) :
    form E (hidK k w) b (.tee V) = ⟨[testSum k.s 0 - 1, testSum k.s 1 - 1] ++ tab 86 (fun l => (d2Of k w V l : FP)),
      tab 86 fun l => (d2Of k w V l : Fq)⟩ := by
  have bit : ∀ n, n < 2 → (hidK k w).p (4480 + n) = testSum k.s n - 1 := fun n hn => by
    simp only [hidK]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  simp only [form]
  refine vec_ext (congr (congrArg _ ((tab_congr bit).trans (by unfold tab; rfl))) (tab_congr fun l hl => ?_)) (tab_congr fun l hl => ?_)
  · have e : (hidK k w).p (4494 + l) = (w (2816 + l) : FP) := by
      simp only [hidK]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [e, rowV_cast V l k.s _ fun n hn => hidK_s k w hn]
    simp only [d2Of, hl, if_true]
  · have e : (hidK k w).q (2816 + l) = (w (2816 + l) : Fq) := by
      simp only [hidK]; rw [if_neg (by omega), if_pos (by omega)]
    rw [e, rowV_cast V l k.s _ fun n hn => by simp only [hidK]; rw [if_pos hn]]
    simp only [d2Of, hl, if_true]
theorem iv_sub (p : Prop) [Decidable p] : (Sig.iv p : FP) - 1 = 0 ↔ p := by
  unfold Sig.iv; split
  · exact ⟨fun _ => ‹_›, fun _ => by grind⟩
  · exact ⟨fun h => by grind, fun h => absurd h ‹_›⟩

variable (B : HBat) (live ins : Nat → Bool)
theorem hidB_q {a : Nat} (ha : a < B.K) {m : Nat} (hm : m < 2816) :
    (hidB k B.f B.K live ins B.xk B.d).q (2816 * a + m) = (B.yb a m : Fq) := by
  simp only [hidB, newB]
  rw [show (2816 * a + m) / 2816 = a by omega, show (2816 * a + m) % 2816 = m by omega, if_pos ha]
  show (0 : Fq) + (B.yb a m : Fq) = _
  grind
theorem hid_load' : form E (hidB k B.f B.K live ins B.xk B.d) (hk k) (.load k.rho B.K) = ⟨tab 2816 fun _ => 0, wsOf E k B⟩ := by
  simp only [form, wsOf]
  refine vec_ext (tab_congr fun n hn => ?_) (flat_congr fun a ha => tab_congr fun n hn => ?_)
  · simp only [hk, hidB, hn, if_true]; grind
  · rw [abar_congr _ (y := polysQ (B.yb a)) (fun i hi => polyQ_eq fun j hj => by
      rw [Nat.add_assoc, hidB_q k B live ins (List.mem_range.1 ha) (by omega)]) (by omega)]
    rfl
theorem hid_ex' {m : Nat} (h : ins (xb + m) = true) : (hidB k B.f B.K live ins B.xk B.d).p (xb + m) = (B.d.ex m : FP) := by
  simp only [hidB, newB]
  rw [if_neg (by unfold xb; omega), if_neg (by unfold xb; omega), if_pos (by omega), if_pos h, Nat.add_sub_cancel_left]
  rfl
theorem hidB_x {a : Nat} (ha : a < B.K) (ha' : a < 100) {m : Nat} (hm : m < 3464) : (hidB k B.f B.K live ins B.xk B.d).p (base a + m) =
    if m < 2816 then (B.d.nonce a m : FP) else Sig.sumTo 11 fun i => slotL (m - 2816) (fun j => (B.d.nonce a (256 * i + j) : FP)) *
      slotL ((648 - (m - 2816)) % 648) fun j => ((flip k B.d).sh (256 * i + j) : FP) := by
  simp only [hidB, newB, base]
  rw [show (2816 + 3710 * a + m - 2816) / 3710 = a by omega, show (2816 + 3710 * a + m - 2816) % 3710 = m by omega,
    if_neg (by omega), if_neg (by omega), if_neg (by unfold xb; omega), if_pos hm, if_neg (by omega)]
  rfl
theorem hidB_t {t : Nat} (ht : t < 200) (hl : live (t / 2) = true) {m : Nat} (h2 : m < 123) :
    (hidB k B.f B.K live ins B.xk B.d).p (side t + m) =
      if m = 0 then (((B.d.nonceKit (t / 2)).kept (t % 2) : Int) : FP) else Sig.iv ((B.d.nonceKit (t / 2)).cell (t % 2) (m - 1)) := by
  simp only [hidB, newB, side, base]
  rw [show (2816 + 3710 * (t / 2) + 3464 + 123 * (t % 2) + m - 2816) / 3710 = t / 2 by omega,
    show (2816 + 3710 * (t / 2) + 3464 + 123 * (t % 2) + m - 2816) % 3710 = 3464 + 123 * (t % 2) + m by omega,
    if_neg (by omega), if_neg (by omega), if_neg (by unfold xb; omega), if_neg (by omega), if_neg (by simp [hl]),
    show (3464 + 123 * (t % 2) + m - 3464) % 123 = m by omega, show (3464 + 123 * (t % 2) + m - 3464) / 123 = t % 2 by omega]
  rfl
theorem hid_uShare {a : Nat} (ha : a < B.K) (ha' : a < 100) :
    uShare (hidB k B.f B.K live ins B.xk B.d) ((tab 2816 fun n => (B.d.sh n : FP)).getD · 0) a =
      Sig.sumTo 11 fun i => toL (polys (B.d.nonce a) i) * (toL (polys k.s i)).conj := by
  have e1 : unslot (fun t => (hidB k B.f B.K live ins B.xk B.d).p (base a + 2816 + t)) =
      Sig.sumTo 11 fun i => Sig.NP.ofCoeffs (fun j => (B.d.nonce a (256 * i + j) : FP)) *
        (Sig.NP.ofCoeffs fun j => ((flip k B.d).sh (256 * i + j) : FP)).conj := by
    rw [← unslot_slots 11 (fun i j => (B.d.nonce a (256 * i + j) : FP)) fun i j => ((flip k B.d).sh (256 * i + j) : FP)]
    exact unslot_congr fun t ht => by
      rw [Nat.add_assoc, hidB_x k B live ins ha ha' (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  unfold uShare
  rw [e1, ← Sig.sumTo_add]
  refine Sig.sumTo_congr fun i hi => ?_
  have x1 : polyP (hidB k B.f B.K live ins B.xk B.d).p (base a) i = toL (polys (B.d.nonce a) i) := polyP_eq fun j hj => by
    rw [Nat.add_assoc, hidB_x k B live ins ha ha' (by omega), if_pos (by omega)]
  have x2 : toL (polys k.s i) = (Sig.NP.ofCoeffs fun j => ((flip k B.d).sh (256 * i + j) : FP)) +
      polyP ((tab 2816 fun n => (B.d.sh n : FP)).getD · 0) 0 i := Sig.NP.ext_coeff fun j hj => by
    rw [cf_add, toL_polys, polyP, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj, tab_getD,
      if_pos (by omega)]
    simp only [flip, Nat.zero_add]; rw [cast_flip]; grind
  rw [x1, x2, Sig.NP.conj_add, ← toL_polys]
  grind
theorem hid_vShare {a t : Nat} (ha : a < B.K) (ha' : a < 100) (ht : t < 200) (hl : live (t / 2) = true) (c : Sig.NP Int) :
    vShare (hidB k B.f B.K live ins B.xk B.d) (hk k).p ((tab 2816 fun n => (B.d.sh n : FP)).getD · 0) a t c = B.v k a t c := by
  have e3 : ∀ j, j < 128 → (polyP (hk k).p 2816 0).coeff j = (toL (rowL.Gam k.s)).coeff j := fun j hj => by
    rw [polyP, Sig.NP.coeff_ofCoeffs _ (by omega), toL, Sig.NP.coeff_ofCoeffs _ (by omega)]
    simp only [hk]
    rw [if_neg (by omega), if_pos (by omega), show 2816 + 256 * 0 + j - 2816 = j by omega]
  have e0 : (hk k).p 2816 = (((rowL.Gam k.s).coeff 0 : Int) : FP) := rfl
  have e4 := hidB_t k B live ins ht hl (m := 0) (by omega)
  rw [Nat.add_zero, if_pos rfl] at e4
  simp only [vShare]
  rw [hid_uShare k B live ins ha ha', sum127_congr _ e3, e0, e4, HBat.v, Ring.intCast_add, expo_cast]
  grind
theorem hid_v' (I : List Nat) (L : List (Nat × Nat × Sig.NP Int))
    (hL : ∀ x ∈ L, x.1 < B.K ∧ x.1 < 100 ∧ x.2.1 < 200 ∧ live (x.2.1 / 2) = true) :
    form E (hidB k B.f B.K live ins B.xk B.d) (hk k) (.v (tab 2816 fun n => (B.d.sh n : FP)) I L) =
      ⟨L.map fun x => B.v k x.1 x.2.1 x.2.2, []⟩ := by
  simp only [form]
  exact vec_ext (List.map_congr_left fun x hx =>
    hid_vShare k B live ins (hL x hx).1 (hL x hx).2.1 (hL x hx).2.2.1 (hL x hx).2.2.2 x.2.2) rfl
theorem hid_b' {a t : Nat} (c : Sig.NP Int) (ht : t < 200 ∧ live (t / 2) = true) (hr : (B.d.nonceKit (t / 2)).r (t % 2) < 16291530649) :
    bShare (hidB k B.f B.K live ins B.xk B.d) (t, B.v k a t c) = B.bit k a t c := by
  have cell : ∀ j, j < 122 → (hidB k B.f B.K live ins B.xk B.d).p (side t + 1 + j) = Sig.iv ((B.d.nonceKit (t / 2)).cell (t % 2) j) :=
    fun j hj => by rw [Nat.add_assoc, hidB_t k B live ins ht.1 ht.2 (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have lt : (B.d.nonceKit (t / 2)).r (t % 2) / 2 ^ 27 < 122 := by omega
  unfold bShare HBat.bit
  rw [sumTo_one _ lt fun j hj ne => by
    simp only []
    rw [cell j hj]
    split
    · exact if_neg fun z => ne z.2.symm
    · rfl]
  simp only []
  rw [cell _ lt]
  have ad := admits_cell (B.v k a t c).val ((B.d.nonceKit (t / 2)).r (t % 2))
  unfold Sig.iv KitDraw.cell
  by_cases x : rowL.Admits (B.v k a t c).val ((B.d.nonceKit (t / 2)).r (t % 2))
  · rw [if_pos (ad.2 x)]; simp only [x, and_true]
  · rw [if_neg fun z => x (ad.1 z), if_neg fun z => x z.2]
theorem hid_z' {a : Nat} (ha : a < B.K) (c : Sig.NP Int) :
    zShare (hidB k B.f B.K live ins B.xk B.d) (hk k) a c = tab 1280 (B.z k a c) := by
  unfold zShare
  refine tab_congr fun n hn => ?_
  rw [hidB_q k B live ins ha (by omega), polyQ_eq (x := k.s) fun j hj => by
    simp only [hk, Nat.zero_add]; rw [if_pos (by omega)]]
  rfl
omit k B live ins in
theorem vis_forms' (K : Nat) (yk : Nat → Fq) (st : Nat → Nat) (b : Sec) (hb : ∀ n, b.p n = 0) :
    (∀ ρ, form E (visB K yk st) b (.load ρ K) = ⟨tab 2816 fun n => (st n : FP), (List.range K).flatMap fun a => tab 1536 fun m =>
      (abar (E.xa ρ) (polyQ yk (2816 * a)) (m / 256)).coeff (m % 256)⟩) ∧
    (∀ I M, form E (visB K yk st) b (.psi I M) = ⟨tab 10 fun _ => 0, []⟩) ∧
    (∀ s I L, form E (visB K yk st) b (.v s I L) = ⟨L.map fun _ => 0, []⟩) ∧ ∀ x, bShare (visB K yk st) x = 0 := by
  have z : ∀ n, 2816 ≤ n → (visB K yk st).p n = 0 := fun n hn => by simp only [visB]; rw [if_neg (by omega)]
  refine ⟨fun ρ => ?_, fun I M => ?_, fun s I L => ?_, fun x => ?_⟩
  · simp only [form]
    refine vec_ext (tab_congr fun n hn => by simp only [visB, hb, hn, if_true]; grind) (flat_congr fun a ha => tab_congr fun n hn => ?_)
    rw [abar_congr _ (x := polyQ (visB K yk st).q (2816 * a)) (y := polyQ yk (2816 * a)) (r := n / 256)
      (fun i hi => polyQ_congr fun j hj => by
      simp only [visB]; rw [show (2816 * a + 256 * i + j) / 2816 = a by omega, if_pos (List.mem_range.1 ha)]) (by omega)]
  · simp only [form]
    exact vec_ext (tab_congr fun n hn => by simp only [visB]; rw [if_neg (by unfold xb; omega)]) rfl
  · simp only [form]
    refine vec_ext (List.map_congr_left fun x _ => ?_) rfl
    have e : vShare (visB K yk st) b.p (s.getD · 0) x.1 x.2.1 x.2.2 = vShare .zero (fun _ => 0) (s.getD · 0) x.1 x.2.1 x.2.2 := by
      rw [show b.p = fun _ => 0 from funext hb]
      exact vShare_congr _ _ _ _ _ (z _ (by unfold side base; omega)) fun m _ => z _ (by unfold base; omega)
    have h := vShare_lc .zero .zero (fun _ => 0) (fun _ => 0) (s.getD · 0) 1 1 x.1 x.2.1 x.2.2
    rw [show lc .zero .zero 1 1 = .zero from
        sec_ext (fun n => by simp only [Sec.zero, lc]; grind) fun n => by simp only [Sec.zero, lc]; grind,
      show (fun _ : Nat => (0 : FP) + 0 * 1) = fun _ => 0 from funext fun _ => by grind] at h
    rw [e]; grind
  · exact Sig.sumTo_eq_zero fun j _ => by
      split
      · exact z _ (by unfold side base; omega)
      · rfl
end

theorem polyP_congr {u v : Nat → FP} {o i : Nat} (h : ∀ j, j < 256 → u (o + 256 * i + j) = v (o + 256 * i + j)) :
    polyP u o i = polyP v o i := ofCoeffs_congr h
theorem form_low' (E : Env) {o o' : Sec} (key : Sec) (hp : ∀ n, n < pv → o.p n = o'.p n) (hq : o.q = o'.q) (w : What) (hw : w.flat)
    (hl : w.low) : form E o key w = form E o' key w := by
  have hp' : ∀ n, n < 673664 → o.p n = o'.p n := hp
  cases w with
  | seed => simp only [form]; exact vec_ext (tab_congr fun n hn => hp' _ (by omega)) rfl
  | tz ρ d => simp only [form, hq]
  | tee V =>
    simp only [form, hq]
    refine vec_ext (congr (congrArg _ (tab_congr fun n hn => hp' _ (by omega))) (tab_congr fun l hl => ?_)) rfl
    rw [hp' _ (by omega)]
    unfold rowV
    rw [MM.lsum_congr fun n hn => by rw [hp' n (by have := List.mem_range.1 hn; omega)]]
  | load ρ K => simp only [form, hq]; exact vec_ext (tab_congr fun n hn => by rw [hp' _ (by omega)]) rfl
  | psi I M =>
    have : phNo I < 32 := hl
    simp only [form]; exact vec_ext (tab_congr fun n hn => hp' _ (by unfold xb; omega)) rfl
  | v st I L =>
    simp only [form]
    refine vec_ext (List.map_congr_left fun x hx => ?_) rfl
    obtain ⟨h1, h2⟩ := hl x hx
    exact vShare_congr _ _ _ _ _ (hp' _ (by unfold side base; omega)) fun m hm => hp' _ (by unfold base; omega)
  | row => cases hw
  | chk => cases hw
  | key => cases hw

end E2E.PB.Alg
