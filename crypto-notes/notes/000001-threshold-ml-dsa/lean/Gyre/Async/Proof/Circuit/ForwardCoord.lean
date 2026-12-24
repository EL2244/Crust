import Gyre.Async.Proof.Arith.RingLin
import Gyre.Async.Proof.Arith.Signs
import Gyre.Async.Proof.Circuit.ForwardRound
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common

noncomputable section
namespace Gyre.Async.Circuit.Accepted
open Classical Finset

theorem psi_val {xi psi : Fq} {e : ℤ} (h : psi = xi + 8 * (e : Fq)) (e0 : -196 ≤ e) (e1 : e ≤ 196)
    (lo : 8 * 196 ≤ psi.val) (hi : psi.val < q - 8 * 196) : (psi.val : ℤ) = xi.val + 8 * e := by
  have hx : (xi.val : ℤ) = psi.val - 8 * e := by
    refine val_of_int ?_ (by omega) (by unfold q at hi; omega)
    push_cast; rw [ZMod.natCast_zmod_val, h]; ring
  omega

theorem psi'_val {d x psi' W : Fq} {u w : ZMod 16} {s V : ℤ} (hx : x = psi' + 16 * (s : Fq)) (s0 : -196 ≤ s)
    (s1 : s ≤ 196) (hw : w = u - (lift d x : ℤ)) (hW : psi' = 16 * (W + 261880) + (u.val : Fq))
    (hV : V = ((psi'.val + w.val) / 16 : ℕ) - 261880) (lo : -261683 ≤ V) (hi : V ≤ 261682) :
    psi' = 16 * ((V : Fq) + 261880) + (u.val : Fq) - (w.val : Fq) ∧ W = 523776 * (w.val : Fq) + V := by
  have ho := off_range d
  have hu : u.val < 16 := ZMod.val_lt u
  have hw16 : w.val < 16 := ZMod.val_lt w
  have hl : lift d x = psi'.val + 16 * s :=
    lift_eq (by rw [hx]; push_cast; rw [ZMod.natCast_zmod_val]) (by omega) (by unfold q; omega)
  have hm : ((u.val : ℤ) - (psi'.val + 16 * s)) % 16 = w.val := by
    rw [← Regularity.cast16, hw, hl]; simp
  have e : (psi'.val : ℤ) = 16 * (V + 261880) + u.val - w.val := by omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  exact ⟨e', by linear_combination 523776 * hW - 523776 * e' + (W - V) * q_zero⟩

theorem low_add (t : Vec 6 Fq) : t - (fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) = low t := by
  funext i
  have h0 : (0 : ℤ) ≤ (t i).val := Int.natCast_nonneg _
  have hh : (Arith.high (t i) : ℤ) * 8192 = (t i).val - modpm (t i).val 8192 := by (rewrite [Arith.high_fun]; beta_reduce; unfold modpm); split_ifs <;> omega
  have h2 := congrArg (Int.cast : ℤ → Fq) hh
  push_cast at h2
  rw [ZMod.natCast_zmod_val] at h2
  rw [Pi.sub_apply, low_form]
  linear_combination -h2

theorem low_short (t : Vec 6 Fq) : infNorm (low t) ≤ 4096 := low_add t ▸ Signs.low_norm t

theorem rounded_key (A : Arith.Mat) (z : Vec 5 Fq) (c : Fin 256 → Fq) (t : Vec 6 Fq) :
    (A.app z - Arith.scale c fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) = A.app z - Arith.scale c t + Arith.scale c (low t) := by
  rw [← low_add, scale_sub]; abel

def vOf (view : View) (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261880

variable {A : Arith.Mat} {s1 lam xi : Vec 5 Fq} {s2 d lam' : Vec 6 Fq} {u : Vec 6 (ZMod 16)} {c : Fin 256 → Fq}

theorem near (h2 : infNorm (Arith.scale c s2) ≤ 196)
    (ok : accepts (A.app s1 + s2) c (viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c)) (k : Fin (6 * 256)) :
    let v := viewOf A (A.app s1 + s2) s1 d (A.app lam - lam') xi u c
    v.2.2 k = 16 * ((vOf v k : Fq) + 261880) + ((u k).val : Fq) - ((v.1 k).val : Fq) ∧
    (A.app (yOf xi - lam) - Arith.scale c s2) k + lam' k = 523776 * ((v.1 k).val : Fq) + vOf v k := by
  intro v
  obtain ⟨s, s0, s1', hs⟩ := Signs.short_int h2 k
  refine psi'_val (d := d k) (x := xOf A xi (A.app lam - lam') u k) (s := s) ?_ s0 s1' rfl ?_ rfl (ok.2.1 k).1
    (ok.2.1 k).2
  · simp only [v, viewOf, add_sub_cancel_left, Pi.sub_apply, Pi.smul_apply, hs]
    rw [nsmul_eq_mul]; push_cast; ring
  · simp only [v, viewOf, xOf, const, add_sub_cancel_left, app_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply]
    simp only [nsmul_eq_mul, zsmul_eq_mul]; push_cast; ring

theorem z_val {t : Vec 6 Fq} {v : View} (h1 : infNorm (Arith.scale c s1) ≤ 196) (hv : v.2.1 = xi + 8 • Arith.scale c s1)
    (ok : accepts t c v) (i : Fin (5 * 256)) :
    (yOf xi - lam + Arith.scale c s1) i = (((v.2.1 i).val / 8 : ℕ) : Fq) - 523776 - lam i ∧
      (v.2.1 i).val % 8 = (xi i).val % 8 := by
  obtain ⟨e, e0, e1, he⟩ := Signs.short_int h1 i
  have hp : v.2.1 i = xi i + 8 * (e : Fq) := by simp [hv, he]
  have h := psi_val hp e0 e1 (ok.1 i).1 (ok.1 i).2
  refine ⟨?_, by omega⟩
  rw [Signs.floor_shift hp e0 e1 (ok.1 i).1 (ok.1 i).2]
  simp only [yOf, Pi.add_apply, Pi.sub_apply, he]
  ring

end Gyre.Async.Circuit.Accepted
