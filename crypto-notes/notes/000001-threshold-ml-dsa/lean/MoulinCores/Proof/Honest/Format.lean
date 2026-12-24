import MoulinCores.Statement.Honest
import Common.Tools.Verify

/-! # The error of the cells, and the format of a signature -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
namespace Honest

theorem sum_val_split (Γ : ℕ) (i : Place) (d : List (Vec 6 Fq)) :
    (d.sum i : Fq) = ((Γ * (d.map fun x => (x i).val / Γ).sum + (d.map fun x => (x i).val % Γ).sum : ℕ) : Fq) := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have := Nat.div_add_mod (x i).val Γ
    simp only [List.sum_cons, List.map_cons, Pi.add_apply, ih]
    rw [← ZMod.natCast_zmod_val (x i)]
    conv_lhs => rw [← this]
    push_cast; rw [ZMod.natCast_zmod_val]; ring

theorem cells_bounds (Γ m : ℕ) (hΓ : 0 < Γ) (hm : m * Γ = q - 1) (i : Place) (d : List (Vec 6 Fq)) :
    (d.map fun x => (x i).val / Γ).sum ≤ d.length * m ∧ (d.map fun x => (x i).val % Γ).sum ≤ d.length * Γ := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have h1 : (x i).val / Γ ≤ m := by
      have := (x i).val_lt
      exact Nat.div_le_of_le_mul (by rw [mul_comm, hm]; simp only [q] at *; omega)
    have h2 := (Nat.mod_lt (x i).val hΓ).le
    simp only [List.sum_cons, List.map_cons, List.length_cons, add_mul, one_mul]
    omega

theorem cell_arith {Γ m g T cells rem J₀ : ℤ} {a : ℤ} (hΓ : 0 < Γ) (hT : 0 ≤ T) (hg : 0 < g) (hgm : g ≤ m) (h32 : 32 ≤ m) (ha : 16 * a = m)
    (hc : cells ≤ T * m) (hr0 : 0 ≤ rem) (hr : rem ≤ T * Γ) (hJ : 2 * J₀ ≤ 2 * cells + a + T + g) (hJ' : 2 * cells + a + T + g < 2 * J₀ + 2 * g)
    {k : ℤ} (hk0 : 0 ≤ k) (hk : k * m ≤ J₀) :
    |Γ * (2 * cells + a - 2 * J₀) + 2 * rem - 2 * k| ≤ Γ * (T + g) + 3 * T + 2 := by
  have hk2 : 2 * k ≤ 3 * T + 2 := by
    by_contra h
    have : (3 * T + 3) * m ≤ 2 * k * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  have u : Γ * (2 * cells + a - 2 * J₀) ≤ Γ * (g - T) := mul_le_mul_of_nonneg_left (by omega) hΓ.le
  have l : Γ * (-(T + g)) ≤ Γ * (2 * cells + a - 2 * J₀) := mul_le_mul_of_nonneg_left (by omega) hΓ.le
  rw [abs_le]; constructor <;> nlinarith

theorem cells_le (p : Profile) (d : List (Vec 6 Fq)) : p.OnGrid (p.total d) ∧ (5 ≤ p.r → p.r ≤ 13 → d.length ≤ p.T →
    2 * size (centred (d.sum - p.moved (p.total d) + 261888)) ≤ p.cellError) := by
  have hg : 2 ^ (p.r - p.r₂) ∣ 2 ^ p.r := pow_dvd_pow 2 (Nat.sub_le _ _)
  refine ⟨fun i => ⟨Nat.mod_lt _ (by positivity), (Nat.dvd_mod_iff hg).2 (dvd_mul_left _ _)⟩, fun h5 h13 hT => ?_⟩
  set Γ := (q - 1) / 2 ^ p.r with hΓ
  have hm : 2 ^ p.r * Γ = q - 1 := Nat.mul_div_cancel' ((pow_dvd_pow 2 h13).trans (by norm_num))
  have hΓ0 : 0 < Γ := by
    rcases Nat.eq_zero_or_pos Γ with h | h
    · rw [h] at hm; simp at hm
    · exact h
  have h16 : 16 * 2 ^ (p.r - 4) = 2 ^ p.r := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have h32 : 32 ≤ 2 ^ p.r := (show 32 = 2 ^ 5 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) h5
  have key (i : Place) : 2 * (centred (d.sum - p.moved (p.total d) + 261888) i).natAbs ≤ p.cellError := by
    obtain ⟨hc, hr⟩ := cells_bounds Γ (2 ^ p.r) hΓ0 hm i d
    set cells := (d.map fun x => (x i).val / Γ).sum with hcells
    set rem := (d.map fun x => (x i).val % Γ).sum with hrem
    set g := 2 ^ (p.r - p.r₂) with hgd
    have hg0 : 0 < g := by positivity
    set n := 2 * cells + 2 ^ (p.r - 4) + p.T + g with hn
    set J₀ := n / (2 * g) * g with hJ₀
    have j1 : 2 * J₀ ≤ n := by have := Nat.div_mul_le_self n (2 * g); rw [hJ₀]; nlinarith
    have j2 : n < 2 * J₀ + 2 * g := by
      have := Nat.lt_div_mul_add (a := n) (show 0 < 2 * g by omega); rw [hJ₀]; nlinarith
    set k := J₀ / 2 ^ p.r with hk
    have hkm := Nat.div_add_mod J₀ (2 ^ p.r)
    have hb := cell_arith (Γ := Γ) (m := (2 ^ p.r : ℕ)) (g := g) (T := p.T) (cells := cells) (rem := rem) (J₀ := J₀) (a := (2 ^ (p.r - 4) : ℕ))
      (k := k) (by exact_mod_cast hΓ0) (by positivity) (by exact_mod_cast hg0) (by exact_mod_cast Nat.le_of_dvd (by positivity) hg)
      (by exact_mod_cast h32) (by exact_mod_cast h16) (by exact_mod_cast hc.trans (Nat.mul_le_mul_right _ hT)) (by positivity) (by exact_mod_cast hr.trans (Nat.mul_le_mul_right _ hT))
      (by exact_mod_cast j1) (by exact_mod_cast j2) (by positivity) (by exact_mod_cast Nat.div_mul_le_self _ _)
    have ha : (Γ : ℤ) * (2 ^ (p.r - 4) : ℕ) = 523776 := by
      have : 16 * (Γ * 2 ^ (p.r - 4)) = 16 * 523776 := by rw [mul_left_comm, h16, mul_comm, hm]; rfl
      exact_mod_cast (by omega : Γ * 2 ^ (p.r - 4) = 523776)
    set E : ℤ := Γ * cells + rem - Γ * J₀ - k + 261888 with hE
    have he : (d.sum - p.moved (p.total d) + 261888) i = (E : Fq) := by
      have h1 : p.moved (p.total d) i = ((Γ * (J₀ % 2 ^ p.r) : ℕ) : Fq) := rfl
      have h2 : Γ * J₀ = k * (q - 1) + Γ * (J₀ % 2 ^ p.r) := by
        rw [← hm, hk]; conv_lhs => rw [← hkm]
        ring
      have h3 : ((q - 1 : ℕ) : Fq) = -1 := by decide
      have h4 : ((Γ * (J₀ % 2 ^ p.r) : ℕ) : Fq) = Γ * J₀ + k := by
        have := congrArg (Nat.cast : ℕ → Fq) h2
        rw [Nat.cast_add, Nat.cast_mul k, h3, Nat.cast_mul] at this
        rw [this]; ring
      rw [Pi.add_apply, Pi.sub_apply, h1, h4, sum_val_split Γ i d, ← hcells, ← hrem, hE, Pi.ofNat_apply]
      push_cast; ring
    have h2E : 2 * E = Γ * (2 * cells + (2 ^ (p.r - 4) : ℕ) - 2 * J₀) + 2 * rem - 2 * k := by rw [hE]; linear_combination -ha
    have hle : (centred (d.sum - p.moved (p.total d) + 261888) i).natAbs ≤ E.natAbs := by
      exact size_le_of_int he le_rfl
    have : (2 * E.natAbs : ℤ) ≤ p.cellError := by
      rw [Profile.cellError, ← hΓ, ← hgd, Int.natCast_natAbs, ← abs_two, ← abs_mul, h2E]; push_cast at hb ⊢; exact hb
    exact (fun (a b c : ℕ) (_ : a ≤ b) (_ : (2 * b : ℤ) ≤ c) => (by omega : 2 * a ≤ c)) _ _ _ hle this
  have : size (centred (d.sum - p.moved (p.total d) + 261888)) ≤ p.cellError / 2 := size_le_iff.2 fun i =>
    (Nat.le_div_iff_mul_le two_pos).2 ((mul_comm _ _).trans_le (key i))
  omega

end Honest
theorem cells : Cells := fun p d => ⟨(Honest.cells_le p d).1, fun a b c => (Honest.cells_le p d).2 a b c.le⟩

namespace Honest
theorem sixteen_inv : (16 : Fq) * 16⁻¹ = 1 := ZMod.mul_inv_of_unit _ (IsUnit.of_mul_eq_one (7856641 : Fq) (by decide))

/-- A sixteenth of a point on the circle of `16 q` lies in the arc. -/
theorem arc_point {m ψ : Fq} {U w : ZMod 16} (hψ : ψ = 16 * m + U.val) (hw : w = U - ψ.val) :
    ∃ t : ℤ, 0 ≤ t ∧ t ≤ 523776 ∧ m = 523776 * (w.val : Fq) + t := by
  have d : (16 : ℤ) ∣ (w.val : ℤ) + ψ.val - U.val := by
    have : (((w.val : ℤ) + ψ.val - U.val : ℤ) : ZMod 16) = 0 := by push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id]; rw [hw]; simp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1 this
  obtain ⟨t, ht⟩ := d
  have h1 := w.val_lt; have h2 := U.val_lt; have h3 : ψ.val < 8380417 := ψ.val_lt
  refine ⟨t, by omega, by omega, ?_⟩
  have h4 : ((w.val : Fq) + ψ - U.val) = 16 * t := by
    have := congrArg (Int.cast : ℤ → Fq) ht
    push_cast at this; rwa [ZMod.natCast_zmod_val ψ] at this
  have h5 : (16 : Fq) * m = 16 * (523776 * (w.val : Fq) + t) := by linear_combination -hψ + h4 - (w.val : Fq) * q_zero
  linear_combination (16 : Fq)⁻¹ * h5 - (m - (523776 * (w.val : Fq) + t)) * sixteen_inv

theorem point_split (A : Mat) (s y : Pair) (c : Chal) (e : Vec 6 Fq) :
    A.app (modq (y.1 + scale c s.1)) - scale c (scaleUp (high (Common.image A s))) = (Common.image A y - scale c (modq s.2) - e) +
      modq (centred (e + 261888) - y.2 + scale c (low (Common.image A s))) - 261888 := by
  rw [verifier_point, modq_add, modq_add, modq_sub, modq_centred, modq_scale, modq_scale, app_add, app_scale]
  generalize scale c (modq (low (Common.image A s))) = u
  rw [Common.image, Common.image, scale_add]
  generalize A.app (modq y.1) = a, scale c (A.app (modq s.1)) = b, scale c (modq s.2) = b', modq y.2 = y', (261888 : Vec 6 Fq) = g
  abel
theorem w1At_signature (k : Public) (ct : Bytes) (o : Out) (w : High) (z : Vec 5 Fq) :
    w1At k.pk (signature k ct (sampleInBall o) w z) o = fun i =>
      useHint (highBits (k.1.2.app z - scale (sampleInBall o) (scaleUp (high k.2))) i ≠ w i)
        ((k.1.2.app z - scale (sampleInBall o) (scaleUp (high k.2))) i) := by
  rw [w1At_eq]; simp only [signature, Public.pk, PK.of]

end Honest
open Honest in
theorem completes : Completes := by
  intro H key msg w y U e ψ ct c σ hψ hw hz he hh
  have near : size (centred ((key.1.2.app σ.z - scale c (scaleUp (high key.pub.2))) - fun i => 523776 * ((w i).val : Fq))) < 523776 := by
    refine (size_lt_iff (by norm_num)).2 fun i => ?_
    obtain ⟨t, t0, t1, ht⟩ := arc_point (congrFun hψ i) (hw i)
    have hδ := (size_lt_iff (by norm_num)).1 he i
    set δ := (centred (e + 261888) - y.2 + scale c (low key.pub.2) : Vec 6 ℤ) i with hδ'
    have e1 : key.1.2.app σ.z - scale c (scaleUp (high key.pub.2)) =
        (image key.1.2 y - scale c (modq key.2.2) - e) + modq (centred (e + 261888) - y.2 + scale c (low key.pub.2)) - 261888 :=
      point_split key.1.2 key.2 y c e
    refine lt_of_le_of_lt (size_le_of_int (e := t - 261888 + δ) (B := 523775) ?_ (by omega)) (by norm_num)
    rw [Pi.sub_apply, e1, Pi.sub_apply, Pi.add_apply, ht]
    simp only [modq, ← hδ', Pi.ofNat_apply]
    push_cast; ring
  have hw1 : w1At key.pub.pk σ (H σ.ct) = w := (w1At_signature key.pub ct (H ct) w σ.z).trans (useHint_of_near near)
  have hv := verify_fixed (Q := Bytes) (R := fun _ => Out) H key.pub.pk msg σ
  rw [hw1] at hv
  unfold Valid accepts
  rw [hv]
  exact congrArg Prog.ret (eq_true ⟨⟨hz, rfl⟩, hh⟩)

end MoulinCores
