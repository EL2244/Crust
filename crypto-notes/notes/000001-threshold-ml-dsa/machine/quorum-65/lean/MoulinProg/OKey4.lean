import MoulinProg.OKey2A
import MoulinProg.OLoad
/-! The share of the opened vector of round 26. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
variable {p : Nat} [FermatPrime p]
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
open KeyP

theorem tz_spec {o : Ops} (T : Tied O o) {v sx rho : Vec} {z k : Sec} {ρ : Rho} {d : E2E.Vec} (hv : v.size = 1536) (hs : W4 sx 44832 2902 z.q)
    (bs : Bnd sx 256) (hr : rho.toList = rhoBytes ρ) :
    j_tz.Does O [] [v, sx, rho] fun _ out => IsV (out 0) 1536 ((form o.E z k (.tz ρ d)).q.getD · 0) := by
  have w1 : Wd 4 (slice sx 44832 11264) 0 2816 z.q := (wcut (w4_iff.1 hs) 0 2816 _ _ (by decide) rfl rfl).congr fun i _ => by rw [Nat.zero_add]
  have sz : 56440 ≤ sx.size := hs.1
  have sr : rho.size = 32 := by rw [size_of_toList hr, rhoBytes, tabL]
  vc_start
  vc_step 1
  have hA : IsA A (o.E.xa ρ) := by rw [← T.xa, ← hr]; exact h_expandA
  vc_call ld4_spec O Md.q size_zeros w1 bs.slice (by decide)
  have hu : IsV u (256 * 11) fun n => z.q (0 + n) := h_j_ld4.congr fun n _ => by rw [Nat.zero_add]
  vc_call j_narrow.spec O _ _ (by rw [size_zeros, hu.size]) (hu.bnd.mono (by decide))
  vc_call ol_abar O size_zeros hA (ol_coefs (k := 11) hu)
  have hw := ol_isV h_abar
  have sw := hw.size
  vc_call j_widen.spec O _ _ (by omega)
  vc
  exact hw.congr fun n hn => by simp only [form]; rw [tabD _ _ hn]
theorem movet_spec {o : Ops} (T : Tied O o) {t px rho : Vec} {x : List Fq} {ρ : Rho} {e : E2E.Vec} (ht : IsV t 1536 (x.getD · 0))
    (h : W8 px 32 2902 e.sec.p ∧ W4 px 23248 2902 e.sec.q) (bp : Bnd px 256) (hr : rho.toList = rhoBytes ρ) :
    j_movet.Does O [] [t, px, rho] fun _ out => IsV (out 0) 1536 ((moveT (o.E.xa ρ) x (dOf e)).getD · 0) := by
  have sr : rho.size = 32 := by rw [size_of_toList hr, rhoBytes, tabL]
  have st := ht.size
  vc_start
  vc_step 1
  have hA : IsA A (o.E.xa ρ) := by rw [← T.xa, ← hr]; exact h_expandA
  vc_call shift_spec O size_zeros h bp
  have hu : IsV d (256 * 11) fun n => dOf e (0 + n) := h_j_shift.congr fun n _ => by rw [Nat.zero_add, dOf]
  have sd := hu.size
  vc_call j_narrow.spec O _ _ (by rw [size_zeros, hu.size]) (hu.bnd.mono (by decide))
  vc_call ol_abar O size_zeros hA (ol_coefs (k := 11) hu)
  have hw := ol_isV h_abar
  have sw := hw.size
  vc_call j_widen.spec O _ _ (by rw [size_slice (by omega)]; omega)
  vc_call vadd_spec O Md.q ht (by first | exact hw | (rw [slice_splice_same (by omega) (by omega)]; exact hw))
  vc
  exact h_j_vadd.congr fun n hn => by rw [moveT, tabD _ _ hn]
end Threshold.JPf
