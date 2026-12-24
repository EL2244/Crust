import Faest.QProof.IcmPermFirst
/-! A2 when all queries `new` come before the cipher calls: the bound. -/
namespace Faest.QI.Perm
open Prog hiding pure bind
open Ideal Ctx MuA
open MuC (keys G cutG rare)
variable {C : Ctx} {H : Fn C.P.M} {d : Nat} {α : Type} {p c qs n b K : Nat}
variable {A : C.QAdv C.MuSig d α} {k : α → C.QAdv C.MuSig d Bool}

structure First (A : C.QAdv C.MuSig d α) (k : α → C.QAdv C.MuSig d Bool) (p c qs n b K : Nat) : Prop where
  none : A.Calls 0 0
  new : A.Asks C.isNew qs
  good : A.Asks (C.badNew n) 0
  short : A.Asks (C.longNew b) 0
  rest : ∀ a, (k a).Calls p c ∧ (k a).Asks C.isNew 0
  b_le : b ≤ 2 ^ 50
  K_pos : 1 ≤ K

theorem First.hyp (h : First A k p c qs n b K) (hs : Spread C K H) : Hyp C H (A.bind k) p c qs n b K := by
  have w {P : MuQ C → Bool} (e : ∀ q, P (.ro q) = false) (a) : (k a).Asks P 0 :=
    qb_weaken (fun q hq => by
      cases q with
      | ask q => cases q with
        | ro q => exact absurd ((e q).symm.trans hq) (by decide)
        | new => rfl
      | call => exact hq
      | super => exact hq) (h.rest a).2
  exact ⟨⟨h.none.1.bind0 fun a => (h.rest a).1.1, h.none.2.bind0 fun a => (h.rest a).1.2⟩,
    QProg.AtMost.bind (n' := 0) h.new fun a => (h.rest a).2, h.good.bind0 (w fun _ => rfl), h.short.bind0 (w fun _ => rfl),
    h.b_le, h.K_pos, hs⟩

theorem firstA (h : First A k p c qs n b K) (hs : Spread C K H) :
    Close (icm fun E => valF C H (C.muReal E) (A.bind k) E) (icm (valS C H (hRes C H) (A.bind k)))
      (2.02 * (K * qs * b / 2 ^ 128 : Rat) * (qs * b) / 2 ^ C.P.lam) := by
  have hK : (0 : Rat) ≤ 1.01 * K := by have := cast_nn K; grind
  have e1 : nn (fun _ : C.Ciph => qinit d) ≤ 1 := expect_le _ fun _ => qn_qinit
  have c1 := (consts qs b K 0 0 C.P.lam).1
  rw [Nat.zero_add, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_add] at c1
  have a0 := mul_nn (cast_nn qs) (hit_nn (κ := C.P.lam) (n := 128) (b := b) (ρ := qs * b) hK)
  rw [← c1]
  generalize hx : icm (fun E => valF C H (C.muReal E) (A.bind k) E) = x
  generalize hy : icm (valS C H (hRes C H) (A.bind k)) = y
  have key (t : Rat) (ht : 0 < t) : x ≤ y + t + qs * hit C.P.lam 128 b (qs * b) (1.01 * K) ∧
      y ≤ x + t + qs * hit C.P.lam 128 b (qs * b) (1.01 * K) := by
    have q0 := cast_nn qs
    obtain ⟨u, u0, hu⟩ : ∃ u : Rat, 0 < u ∧ u * (qs + 1) = t :=
      ⟨t / (qs + 1), div_pos' ht (by grind), Rat.div_mul_cancel (by grind)⟩
    have := walk0 (steps_lin (ρ := qs * b) hK (v := 1 / (4 * u)) (t := u) (one_div_pos (by grind)) u0
      (Rat.div_mul_cancel (by grind))) hs h.b_le (fun a => (h.rest a).2) A qs [] h.none h.new h.short (by simp)
    have l1 := this.1 fun _ => qinit d
    have l2 := this.2 fun _ => qinit d
    simp only [pot_const, show ((0 : Nat) : Rat) = 0 from rfl, Rat.mul_zero, Rat.zero_mul, Rat.add_zero] at l1 l2
    change icm (fun E => valF C H (C.muReal E) (A.bind k) E) ≤ icm (valS C H (hRes C H) (A.bind k)) + _ at l1
    change icm (valS C H (hRes C H) (A.bind k)) ≤ icm (fun E => valF C H (C.muReal E) (A.bind k) E) + _ at l2
    rw [hx, hy] at l1 l2
    generalize hit C.P.lam 128 b (qs * b) (1.01 * K) = a at *
    have b1 := mul_le_l e1 (show 0 ≤ qs * (a + u) by have := mul_nn q0 (Rat.le_of_lt u0); grind)
    constructor <;> grind
  generalize qs * hit C.P.lam 128 b (qs * b) (1.01 * K) = a at *
  have f {x y : Rat} (k : ∀ t > 0, x ≤ y + t + a) : x - y ≤ a := by
    have := best (r := 0) (rr := 0) (x := x) (y := y) (h := a) Rat.le_refl (by decide +kernel) fun t ht => by
      have := k t ht; grind
    grind
  exact ⟨f fun t ht => (key t ht).1, f fun t ht => (key t ht).2⟩

theorem firstC (h : First A k p c qs n b K) (hs : Spread C K H) {E} (hE : Valid E) :
    let θ : Rat := K * qs * b / 2 ^ 128
    Close (valS C H (hOut C H) (A.bind k) E) (valF C H C.muPerm (A.bind k) E)
      ((1 + min 1 (qs * b * θ) + qs * b * θ ^ 2) * ((32 * p * p + 4 * c) / 2 ^ C.P.lam)) := by
  intro θ
  have hh := h.hyp hs
  have e1 : valS C H (hOut C H) (A.bind k) E = (keys C.P.lam (C.P.tau * qs)).expect
      fun v => runC H (hHist C H) (G E v) (G E v) (A.bind k) [] (qinit d) Kb :=
    presample (H := H) E (A.bind k) qs (C.P.tau * qs) [] [] (qinit d) hh.new hh.good (Nat.le_refl _) rfl
  have e2 : valF C H C.muPerm (A.bind k) E = _ := (forget E (A.bind k) [] _ hh.good).symm
  simp only [runC_bind, fun v K => blind (H := H) (h := hHist C H) (G E v) (ans E) K A [] (qinit d) h.none] at e1 e2
  rw [← runC_expect] at e1
  have w0 : (0 : Rat) ≤ (32 * p * p + 4 * c) / 2 ^ C.P.lam :=
    quot_nn (by have := mul_nn (cast_nn p) (cast_nn p); have := cast_nn c; grind) _
  have leaf (a s χ) : Close ((keys C.P.lam (C.P.tau * qs)).expect fun v => runC H (hHist C H) (G E v) (G E v) (k a) s χ Kb)
      (runC H (hHist C H) (ans E) (ans E) (k a) s χ Kb) ((32 * p * p + 4 * c) / 2 ^ C.P.lam *
        (qnorm χ + ind (Big 1 s) * qnorm χ + MuD.Pot b K 3 s 0 * qnorm χ)) := by
    obtain ⟨m, m1, m2⟩ := exists_max (b := b) (K := K) s
    have e : ∀ v, runC H (hHist C H) (G E v) (G E v) (k a) s χ Kb =
        runC H (hHist C H) (cutG m E v) (cutG m E v) (k a) s χ Kb := fun v =>
      still (by simp only [cutG, m1, ite_false]) (fun _ => rfl) (fun _ => rfl) _ _ (h.rest a).2
    simp only [e]
    obtain ⟨o1, o2⟩ := o2h (H := H) (h := hHist C H) (rare hE m (C.P.tau * qs)) (h.rest a).1 s χ
    have b1 := mul_le_l (mul_le_r m2 (qnorm_nonneg χ)) w0
    have ε0 : (0 : Rat) ≤ 2 * m / 2 ^ C.P.lam := quot_nn (mul_nn (by decide) (cast_nn m)) _
    have e4 : (32 * p * p + 4 * c) / 2 ^ C.P.lam * (m * qnorm χ) =
      (16 * (2 * m / 2 ^ C.P.lam) * p * p + 2 * (2 * m / 2 ^ C.P.lam) * c) * qnorm χ := by simp only [Rat.div_def]; grind
    have h1 := mul_nn (mul_nn ε0 (cast_nn p)) (cast_nn p)
    have h2 := mul_nn ε0 (cast_nn c)
    generalize (2 * m / 2 ^ C.P.lam : Rat) = ε at *
    have b2 := mul_le_r (show (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) ≤ 16 * ε * p * p + 2 * ε * c by
      split <;> grind) (qnorm_nonneg χ)
    generalize MuD.Pot b K 3 s 0 = P at *
    generalize (32 * p * p + 4 * c : Rat) / 2 ^ C.P.lam = w at *
    generalize (if c = 0 then 8 * ε * p * p else 16 * ε * p * p + 2 * ε * c) * qnorm χ = z at *
    constructor <;> grind
  have hb : b ≤ 2 ^ 128 := Nat.le_trans h.b_le (Nat.pow_le_pow_right (by decide) (by decide))
  have pot (m) : runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ s χ => MuD.Pot b K (m + 1) s 0 * qnorm χ) ≤
      2 * qs * b * θ ^ m / (fact (m + 1) : Rat) :=
    Rat.le_trans (run_pot hs hb _ _ A qs [] _ h.new h.good h.short) (Rat.le_trans
      (mul_le_l qn_qinit (MuD.Pot_nonneg ..)) (by rw [Rat.mul_one]; exact pot_init h.K_pos m))
  have n1 : runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ _ χ => qnorm χ) ≤ 1 :=
    Rat.le_trans (runC_le_mul (c := 1) (by decide) (fun _ _ _ => by rw [Rat.one_mul]; exact Rat.le_refl) ..)
      (by rw [Rat.one_mul]; exact qn_qinit)
  have n2 : runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ s χ => ind (Big 1 s) * qnorm χ) ≤ min 1 (qs * b * θ) := by
    have x := Rat.le_trans (runC_mono (fun _ s χ => mul_le_r (MuD.big_le (b := b) (K := K) (m := 1) (s := s) 0)
      (qnorm_nonneg χ)) ..) (pot 1)
    have y := Rat.le_trans (runC_mono (K := fun _ s χ => ind (Big 1 s) * qnorm χ) (fun _ s χ => by
      have := mul_le_r (ind_le_one (Big 1 s)) (qnorm_nonneg χ); rwa [Rat.one_mul] at this) ..) n1
    rw [show (fact (1 + 1) : Rat) = 2 by decide +kernel] at x
    generalize runC H (hHist C H) (ans E) (ans E) A [] (qinit d) _ = z at *
    rw [Rat.min_def]; split <;> grind
  have n3 := pot 2
  rw [show (fact (2 + 1) : Rat) = 6 by decide +kernel] at n3
  have t0 := mul_nn (mul_nn (cast_nn qs) (cast_nn b)) (pow_two_nonneg θ)
  have m1 := runC_mono (H := H) (h := hHist C H) (Gc := ans E) (Gq := ans E)
    (fun a s χ => Rat.sub_right_le_iff_le_add.1 (leaf a s χ).1) A [] (qinit d)
  have m2 := runC_mono (H := H) (h := hHist C H) (Gc := ans E) (Gq := ans E)
    (fun a s χ => Rat.sub_right_le_iff_le_add.1 (leaf a s χ).2) A [] (qinit d)
  rw [runC_add, runC_mul_left, runC_add, runC_add, ← e1, ← e2] at m1 m2
  have := mul_le_l (show runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ _ χ => qnorm χ) +
    runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ s χ => ind (Big 1 s) * qnorm χ) +
    runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ s χ => MuD.Pot b K (2 + 1) s 0 * qnorm χ) ≤
      1 + min 1 (qs * b * θ) + qs * b * θ ^ 2 by
        generalize runC H (hHist C H) (ans E) (ans E) A [] (qinit d) (fun _ s χ => MuD.Pot b K (2 + 1) s 0 * qnorm χ) = z at n3 ⊢
        generalize min 1 (qs * b * θ) = y at n2 ⊢
        clear m1 m2 leaf pot e1 e2
        grind) w0
  rw [Rat.mul_comm]
  exact ⟨Rat.sub_right_le_iff_le_add.2 (Rat.le_trans m1 (Rat.add_le_add_right.2 this)),
    Rat.sub_right_le_iff_le_add.2 (Rat.le_trans m2 (Rat.add_le_add_right.2 this))⟩

theorem first_num {l T : Nat} (hl : l ≤ 256) (hT : T ≤ 2 ^ 10) (hq : qs ≤ 2 ^ 64) (hb : b ≤ T) :
    let θ : Rat := l * qs * b / 2 ^ 128
    qs * b * θ ^ 2 ≤ 1 / 64 ∧ 3.02 * qs * b * θ ≤ 2 ^ 30 := by
  intro θ
  have v0 := mul_nn (cast_nn qs) (cast_nn b)
  have v1 : (qs : Rat) * b ≤ 2 ^ 74 := by
    have : qs * b ≤ 2 ^ 64 * 2 ^ 10 := Nat.mul_le_mul hq (Nat.le_trans hb hT)
    have : qs * b ≤ 2 ^ 74 := this
    exact_mod_cast this
  have l1 : (l : Rat) ≤ 256 := by exact_mod_cast hl
  have θ0 : 0 ≤ θ := quot_nn (mul_nn (mul_nn (cast_nn _) (cast_nn _)) (cast_nn _)) _
  have θ1 : θ ≤ 1 / 2 ^ 46 := by
    have := mul_le_mul' l1 v1 v0 (by decide)
    simp only [θ]; grind
  have a := mul_le_mul' v1 θ1 θ0 (by grind)
  have c := mul_le_mul' a θ1 θ0 (by grind)
  generalize θ = x at *
  constructor <;> grind

theorem sizes (s T w) : let C := faest s T w; C.P.lam ≤ 256 ∧ C.P.tau * C.muBlocks ≤ 2 ^ 10 := by
  show let C := faest s (Levels.T0 _) false; C.P.lam ≤ 256 ∧ C.P.tau * C.muBlocks ≤ 2 ^ 10
  clear T; cases s <;> decide +kernel

end Faest.QI.Perm

namespace Faest
open QI QI.Perm

theorem qIdealMUFirst : QIdealMUFirst := by
  intro s T w d α A k p c qs n b K h0 hq hn hb hk h50 hK
  have hP : Ctx.ParamsOK (faest s T w).P := s.paramsOK
  have hT : (faest s T w).P.lam ≤ 256 ∧ (faest s T w).P.tau * (faest s T w).muBlocks ≤ 2 ^ 10 := sizes s T w
  generalize faest s T w = C at *
  intro θ M e
  have h : First A k p c qs n b K := ⟨h0, hq, hn, hb, hk, h50, hK⟩
  have p0 := MuA.mul_nn (cast_nn p) (cast_nn p)
  have c0 := cast_nn c
  have θ0 : 0 ≤ θ := quot_nn (MuA.mul_nn (MuA.mul_nn (cast_nn _) (cast_nn _)) (cast_nn _)) _
  have v0 := MuA.mul_nn (cast_nn qs) (cast_nn b)
  have t1 := MuA.mul_nn v0 θ0
  have t2 := MuA.mul_nn v0 (pow_two_nonneg θ)
  have m0 : 0 ≤ min 1 (qs * b * θ) ∧ min 1 (qs * b * θ) ≤ 1 := by rw [Rat.min_def]; split <;> grind
  have M0 : 0 ≤ M := by simp only [M]; grind
  refine ⟨?_, fun hl h64 hb => ?_⟩
  · have four : (qs : Rat) * b * b / 2 ^ (C.P.lam + 128) ≤ qs * b * θ / 2 ^ C.P.lam := by
      have : qs * b * b ≤ qs * b * (K * qs * b) := by
        rcases Nat.eq_zero_or_pos qs with z | z
        · simp [z]
        · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos hK z))
      have : (qs : Rat) * b * b ≤ qs * b * (K * qs * b) := by exact_mod_cast this
      have := MuA.mul_le_r this (inv_nn (Levels.two C.P.lam))
      rw [show (2 : Rat) ^ (C.P.lam + 128) = 2 ^ C.P.lam * 2 ^ 128 by grind]
      simp only [θ, Rat.div_def, Rat.inv_mul_rev] at *; grind
    have f (H) (hH : Spread C K H) : Close (icm fun E => valF C H (C.muReal E) (A.bind k) E)
        (icm fun E => valF C H C.muPerm (A.bind k) E) (e / 2 ^ C.P.lam) := by
      obtain ⟨a1, a2⟩ := firstA h hH
      obtain ⟨b1, b2⟩ := icm_close fun E hE => permB (h.hyp hH) (E := E) hE
      obtain ⟨c1, c2⟩ := icm_close fun E hE => firstC h hH (E := E) hE
      have s : e / 2 ^ C.P.lam = M * ((32 * p * p + 4 * c) / 2 ^ C.P.lam) + 2.02 * θ * (qs * b) / 2 ^ C.P.lam +
          qs * b * θ / 2 ^ C.P.lam := by simp only [e, Rat.div_def]; grind
      rw [s]
      change icm (valS C H (Perm.hRes C H) _) - icm (valS C H (Perm.hOut C H) _) ≤ _ at b1
      change icm (valS C H (Perm.hOut C H) _) - icm (valS C H (Perm.hRes C H) _) ≤ _ at b2
      change icm (valS C H (Perm.hOut C H) _) - _ ≤ M * _ at c1
      change _ - icm (valS C H (Perm.hOut C H) _) ≤ M * _ at c2
      change _ ≤ 2.02 * θ * _ / _ at a1 a2
      generalize M * ((32 * p * p + 4 * c) / 2 ^ C.P.lam) = x at *
      generalize 2.02 * θ * (qs * b) / 2 ^ C.P.lam = y at *
      generalize (qs : Rat) * b * θ / 2 ^ C.P.lam = z at *
      generalize (qs : Rat) * b * b / 2 ^ (C.P.lam + 128) = z' at *
      constructor <;> grind
    have e0 : 0 ≤ e / 2 ^ C.P.lam := quot_nn (by
      have := MuA.mul_nn M0 p0; have := MuA.mul_nn M0 c0; simp only [e]; generalize M = M' at *; grind) _
    have u := lift_le (B := A.bind k) hP C.muReal (fun _ => C.muPerm) (w := 1) (by decide) e0
      fun H hH => by have := (f H hH).1; grind
    have v := lift_le (B := A.bind k) hP (fun _ => C.muPerm) C.muReal (w := 1) (by decide) e0
      fun H hH => by have := (f H hH).2; grind
    constructor <;> grind
  · subst hl
    obtain ⟨n1, n2⟩ := first_num hT.1 hT.2 h64 hb
    change _ * θ ^ 2 ≤ _ at n1
    change _ * θ ≤ _ at n2
    have M1 : M ≤ 2 + 1 / 64 := by simp only [M]; grind
    have := MuA.mul_le_r M1 p0
    have := MuA.mul_le_r M1 c0
    simp only [e]; generalize M = M' at *; grind

end Faest
