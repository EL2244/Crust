import Model.QL.ReB
/-! Fresh values at drawn points. -/
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
namespace Re
variable {X Y Q A : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y} (S : Re X Q A) {uY : List Y}

def fA (c1 c2 : Rat) (a m : Nat) : Rat := m * (c1 + c2 * (4 * a))
theorem fA_nonneg {c1 c2 : Rat} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (a m : Nat) : 0 ≤ fA c1 c2 a m :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg h1 (Rat.mul_nonneg h2 (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)))
theorem f_call (c1 c2 : Rat) (a m : Nat) (N D : Rat) : fA c1 c2 a m * N + eB c2 m * (D + 4 * N) = fA c1 c2 (a + 1) m * N + eB c2 m * D := by
  unfold fA eB
  rw [Rat.natCast_add a 1]
  simp only [Rat.natCast_ofNat]
  grind
theorem f_draw {c1 c2 : Rat} (h2 : 0 ≤ c2) (a m : Nat) {N D x y : Rat} (hN : 0 ≤ N)
    (h : x ≤ y + (fA c1 c2 a m * N + eB c2 m * D + c1 * N) + c2 * D) : x ≤ y + (fA c1 c2 a (m + 1) * N + eB c2 (m + 1) * D) := by
  unfold fA eB at *
  rw [Rat.natCast_add m 1]
  have p := Rat.mul_nonneg (Rat.mul_nonneg h2 (Rat.natCast_nonneg (a := a))) hN
  simp only [Rat.natCast_ofNat]
  grind
theorem ar5 {x y z e l l' s : Rat} (h1 : x ≤ y + e) (h2 : y ≤ z + (l + s)) (h3 : l ≤ l') : x ≤ z + s + (e + l') := by grind
theorem ar6 {x z s c e : Rat} (h1 : x ≤ z + s + e) (h2 : s ≤ c) : x ≤ z + e + c := by grind
theorem ar7 {s p N c : Rat} (h : s ≤ (0 : Nat) * p * N + c) : s ≤ c := by
  simp only [Rat.natCast_ofNat] at h
  grind

attribute [local irreducible] Rv Po tabs Nf Df fA eB Dist.E lsum fresh in
theorem hybrid {η p : Rat} {L : Nat} (hη : 0 < η) (hp0 : 0 ≤ p) (hY : Full uY) (hL : ∀ q a, (S.pts q a).length ≤ L)
    (hp : ∀ q x, (S.D q).Pr (fun a => decide (x ∈ S.pts q a)) ≤ p) {zs : List X} (hn : zs.Nodup) (T : RA R Q A) :
    ∀ (Ψ : Fam R) (a m : Nat), T.Budget isH 1 a → T.Budget isD 0 m → CC S zs T →
    (tabs uY R.y0 zs).E (fun h => S.Rv h T (Ψ h)) ≤ (tabs uY R.y0 zs).E (fun h => S.Po uY h T [] (Ψ h)) +
      (fA (L * η) ((1 + η⁻¹) * p) a m * Nf uY zs Ψ + eB ((1 + η⁻¹) * p) m * Df uY zs Ψ) := by
  have η0 : 0 ≤ η := Rat.le_of_lt hη
  have i0 : 0 ≤ 1 + η⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' η0)
  have h1 : 0 ≤ (L : Rat) * η := Rat.mul_nonneg Rat.natCast_nonneg η0
  have h2 : 0 ≤ (1 + η⁻¹) * p := Rat.mul_nonneg i0 hp0
  have e0 : ∀ a m (Ψ : Fam R), 0 ≤ fA (L * η) ((1 + η⁻¹) * p) a m * Nf uY zs Ψ + eB ((1 + η⁻¹) * p) m * Df uY zs Ψ := fun a m Ψ =>
    Rat.add_nonneg (Rat.mul_nonneg (fA_nonneg h1 h2 ..) (Nf_nonneg _)) (Rat.mul_nonneg (eB_nonneg h2 _) (Df_nonneg _))
  have one : ∀ (x : X) (Ψ : Fam R), lsum uY (fun y => Df uY zs (cut (fun h => h x) y Ψ)) ≤ Df uY zs Ψ + 4 * Nf uY zs Ψ := fun x Ψ => by
    have := Df_cut hY.nodup (fun h => h x) hY hn [x] (fun h z y hz => setAt_ne _ _ fun e => hz (by simp [e])) Ψ
    rwa [show (4 : Rat) * (([x].length : Nat) : Rat) = 4 by simp] at this
  induction T with
  | ret f =>
    intro Ψ a m _ _ _
    simp only [ret_RP S uY _ f []]
    exact ar4 (e0 a m Ψ)
  | coin d k ih =>
    intro Ψ a m ha hm hc
    simp only [Rv_coin, Po_coin]
    exact mixE _ d (e0 a m Ψ) fun b hb => ih b Ψ a m (ha b hb) (hm b hb) (hc b hb)
  | meas M k ih =>
    intro Ψ a m ha hm hc
    simp only [Rv_meas, Po_meas, E_lsum]
    exact sumLe M.l (fA_nonneg h1 h2 ..) (eB_nonneg h2 _)
      (fun o ho => ih o (fun h => R.app (M.M o) (Ψ h)) a m (ha o) (hm o) (hc o ho)) (Nf_meas M Ψ) (Df_meas M Ψ)
  | qry u k ih =>
    intro Ψ a m ha hm hc
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have := ha.1; omega⟩
    have b := ih (fun h => R.orc (over (u ++ []) h) (Ψ h)) a m ha.2 hm.2 hc
    have c := Rat.mul_le_mul_of_nonneg_left (Df_qry (tb := fun h => over (u ++ []) h) hY hn
      (fun h x y z hz => over_set_ne _ h y hz) Ψ) (eB_nonneg h2 m)
    rw [Nf_qry] at b
    simp only [Rv_qry, Po_qry]
    rw [← f_call]
    exact Rat.le_trans b (Rat.add_le_add_left.2 (Rat.add_le_add_left.2 c))
  | ask q k ih =>
    intro Ψ a m ha hm hc
    cases q with
    | inl x =>
      obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by have : 1 ≤ a := ha.1; omega⟩
      simp only [Rv_hash, Po_hash, over_nil]
      rw [E_cut hY.nodup (fun h => h x) (fun _ => hY.all _) _ (fun y h v => S.Rv h (k (.inl y)) v) (fun _ _ => Rv_zero ..) Ψ,
        E_cut hY.nodup (fun h => h x) (fun _ => hY.all _) _ (fun y h v => S.Po uY h (k (.inl y)) [] v) (fun _ _ => Po_zero ..) Ψ, ← f_call]
      exact sumLe uY (fA_nonneg h1 h2 ..) (eB_nonneg h2 _) (fun y _ => ih _ _ a m (ha.2 _) (hm.2 _) (hc y))
        (Nf_cut hY.nodup _ Ψ) (one x Ψ)
    | inr q =>
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have : 1 ≤ m := hm.1; omega⟩
      simp only [Rv_draw, Po_draw']
      rw [E_comm (tabs uY R.y0 zs), E_comm (tabs uY R.y0 zs)]
      have N0 := Nf_nonneg (uY := uY) (zs := zs) Ψ
      have w1 := E_le_add (S.D q) (Rat.add_nonneg (e0 a m Ψ) (Rat.mul_nonneg h1 N0))
        (f := fun b => (tabs uY R.y0 zs).E fun h => S.Rv h (k (.inr b)) (Ψ h))
        (f' := fun b => ((tabs uY R.y0 zs).E fun h => (fresh uY (S.pts q b)).E fun r => S.Po uY (over r.2 h) (k (.inr b)) [] (Ψ h)) +
          (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ S.pts q b)) * Dx uY zs z Ψ) fun b hb => by
        have u := pick_fam hY hn hη (fun _ => false) (Po_quad S uY hη (k (.inr b))) [] (S.pts q b) (hc b hb).1 (fun _ _ => rfl) Ψ
        simp only [over_nil] at u
        unfold fresh
        exact ar5 (ih _ Ψ a m (ha.2 _) (hm.2 _) (hc b hb).2) u
          (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (hL q b)) η0) N0)
      rw [E_add] at w1
      have w2 := mean_w (uY := uY) (zs := zs) (S.D q) (S.pts q) (hp q) i0 ([] : Table X Y) Ψ
      simp only [lsum_nil, Rat.zero_mul, Rat.zero_add, List.length_nil] at w2
      exact f_draw h2 a m N0 (ar6 w1 (ar7 w2))
theorem ar8 {x y z c1 c2 n m w : Rat} (h1 : x ≤ y + m * (c1 + c2 * n)) (h2 : y ≤ z + m * w) : x ≤ z + m * (c1 + c2 * n + w) := by grind
end Re

open Re in
theorem re : StmtRe := by
  intro X Y Q A _ _ R S uY η p L hη hp0 hY hL hp T n m hH hD
  obtain ⟨z1, c1⟩ := Re.exists_CC S uY hY T
  obtain ⟨z2, -, -, m2, c2⟩ := exists_cov hY (S.realG T) z1
  obtain ⟨zs, hn, hpt, m3, c3⟩ := exists_cov hY (S.stopG uY T) z2
  rw [val_eq hY hn hpt _ (c2.mono m3), val_eq hY hn hpt _ c3]
  have h := Re.hybrid S hη hp0 hY hL hp hn T (fun _ => R.v0) n m hH hD (Re.CC.mono S (fun x hx => m3 x (m2 x hx)) c1)
  rw [Nf_v0 hY, Df_const, Rat.mul_one, Rat.mul_zero, Rat.add_zero] at h
  have k := E_le_add (tabs uY R.y0 zs) (e := m * (((L * m : Nat) : Rat) * p))
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg hp0)) fun g _ => by
      have := over_stop S uY hp0 hL hp g (L * m) T [] R.v0 m hD (by simp)
      rwa [Reg.nrm_v0, Rat.mul_one] at this
  simp only [over_nil]
  exact Re.ar8 (x := (tabs uY R.y0 zs).E fun h => S.Rv h T R.v0) (z := (tabs uY R.y0 zs).E fun h => S.So uY h T [] R.v0)
    (by unfold Re.fA at h; exact h) k

end Skel.Q
