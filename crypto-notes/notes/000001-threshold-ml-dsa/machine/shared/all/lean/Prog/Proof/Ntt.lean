import Prog.Proof.Arith
import Prog.Code.Ntt
import Prog.Math.NttBlock
/-! Contracts of the transform. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem zetas.size : zetas.data.size = 256 := by decide +kernel
theorem zetas.eq (k : Nat) (h : k < 256) : rd zetas.data k = Pm.zeta k := by
  have all : ∀ k, k < 256 → rd zetas.data k = Sig.powMod 1753 (Sig.Stock.brv8 k) 8380417 % 8380417 := by decide +kernel
  rw [all k h, Pm.zeta, Sig.ZP.pow_eq_powMod, Sig.ZP.val_ofNat]; rfl
theorem zetas.bnd : Bnd zetas.data 8380417 := Bnd.of_lt (by decide) fun k hk => by
  rw [zetas.eq k (zetas.size ▸ hk)]; exact Pm.zeta_lt k

section
variable {a : Vec} {F W : Nat → Nat} {s h j x y : Nat}
/-- One butterfly, written in either order. -/
theorem fly_hi_lo (sz : a.size = 256) (hb : Bnd a 8380417) (e : Pm.Mid (rd a) F W s h j) (h1 : s ≤ j) (h2 : j < s + h)
    (h3 : s + 2 * h ≤ 256) (hx : x = F (j + h)) (hy : y = F j) (bx : x < 8380417) (by' : y < 8380417) :
    Bnd (wr (wr a (j + h) x) j y) 8380417 ∧ Pm.Mid (rd (wr (wr a (j + h) x) j y)) F W s h (j + 1) :=
  ⟨(hb.wr bx).wr by', e.step h1 h2 (by rw [rd_wr_same (by rw [size_wr]; omega), hy])
    (by rw [rd_wr_ne (by omega), rd_wr_same (by omega), hx]) fun i c1 c2 => by rw [rd_wr_ne c1, rd_wr_ne c2]⟩
theorem fly_lo_hi (sz : a.size = 256) (hb : Bnd a 8380417) (e : Pm.Mid (rd a) F W s h j) (h1 : s ≤ j) (h2 : j < s + h)
    (h3 : s + 2 * h ≤ 256) (hx : x = F (j + h)) (hy : y = F j) (bx : x < 8380417) (by' : y < 8380417) :
    Bnd (wr (wr a j y) (j + h) x) 8380417 ∧ Pm.Mid (rd (wr (wr a j y) (j + h) x)) F W s h (j + 1) :=
  ⟨(hb.wr by').wr bx, e.step h1 h2 (by rw [rd_wr_ne (by omega), rd_wr_same (by omega), hy])
    (by rw [rd_wr_same (by rw [size_wr]; omega), hx]) fun i c1 c2 => by rw [rd_wr_ne c2, rd_wr_ne c1]⟩
end

theorem ntt_layers (a : Vec) (w : Nat → Nat) (sa : a.size = 256) (ba : Bnd a 8380417) (hw : ∀ i, i < 256 → rd a i = w i) :
    ntt.Does O [] [a] fun _ out => Is (out 0) 256 (Pm.ntt w) := by
  vc_start
  vc_for Bnd a 8380417 ∧ ∀ i, i < 256 → rd a i = Pm.fwdTo w l i
  · exact ⟨ba, hw⟩
  · vc
    vc_for Bnd a 8380417 ∧ Pm.Upto (rd a) (Pm.fwdTo w (l + 1)) (Pm.fwdTo w l) (2 * h * b)
    · exact ⟨inv.1, Pm.Upto.start inv.2 (Nat.mul_zero _)⟩
    · have sh := Pm.fwd_shape hi_l (hnb ▸ hi_b)
      rw [← hh, ← hnb] at sh
      vc
      rw [← hs] at sh
      vc_for Bnd a 8380417 ∧ Pm.Mid (rd a) (Pm.fwdTo w (l + 1)) (Pm.fwdTo w l) s h j
      · exact ⟨inv.1, (hs ▸ inv.2).mid⟩
      · have old := inv.2.old lo_j hi_j sh.1
        have at' := Pm.fwd_at (b := b) (j := j) hi_l (Pm.fwdTo w l) (by rw [← hh, ← hs]; exact lo_j) (by rw [← hh, ← hs]; exact hi_j)
        rw [← hh, ← hnb, ← zetas.eq _ sh.2, ← hz] at at'
        vc
        refine fly_hi_lo sz_a inv.1 inv.2 lo_j hi_j sh.1 ?_ ?_ (by omega) (by omega)
        · rw [h_subq, h_mulq, hu, old.1, old.2, Pm.fwdTo, ← hh, at'.2]
        · rw [h_addq, h_mulq, hu, old.1, old.2, Pm.fwdTo, ← hh, at'.1]
      · vc
        exact ⟨inv.1, inv.2.upto (by rw [hs, Nat.mul_succ])⟩
    · vc
      exact ⟨inv.1, inv.2.done (by rw [hh, hnb]; exact Pm.fwd_all hi_l)⟩
  · vc; exact ⟨by assumption, inv.2⟩

theorem intt_layers (a : Vec) (w : Nat → Nat) (sa : a.size = 256) (ba : Bnd a 8380417) (hw : ∀ i, i < 256 → rd a i = w i) :
    intt.Does O [] [a] fun _ out => Is (out 0) 256 (Pm.intt w) := by
  vc_start
  vc_for Bnd a 8380417 ∧ ∀ i, i < 256 → rd a i = Pm.invTo w l i
  · exact ⟨ba, hw⟩
  · have al := Pm.inv_all hi_l
    vc
    vc_for Bnd a 8380417 ∧ Pm.Upto (rd a) (Pm.invTo w (l + 1)) (Pm.invTo w l) (2 * h * b)
    · exact ⟨inv.1, Pm.Upto.start inv.2 (Nat.mul_zero _)⟩
    · have sh := Pm.inv_shape hi_l hi_b
      rw [← htop, ← hh] at sh
      have bt : top - b < 256 := by have := Nat.div_le_self 256 (2 ^ l); omega
      vc
      rw [← hs] at sh
      vc_for Bnd a 8380417 ∧ Pm.Mid (rd a) (Pm.invTo w (l + 1)) (Pm.invTo w l) s h j
      · exact ⟨inv.1, (hs ▸ inv.2).mid⟩
      · have old := inv.2.old lo_j hi_j sh.1
        have at' := Pm.inv_at (b := b) (j := j) hi_l (Pm.invTo w l) (by rw [← hh, ← hs]; exact lo_j) (by rw [← hh, ← hs]; exact hi_j)
        rw [← htop, ← zetas.eq _ bt, ← hz] at at'
        vc
        refine fly_lo_hi sz_a inv.1 inv.2 lo_j hi_j sh.1 ?_ ?_ (by omega) (by omega)
        · rw [h_mulq, h_subq, ht, hv, old.1, old.2, Pm.invTo, hh, at'.2]
        · rw [h_addq, ht, hv, old.1, old.2, Pm.invTo, hh, at'.1]
      · vc
        exact ⟨inv.1, inv.2.upto (by rw [hs, Nat.mul_succ])⟩
    · vc
      exact ⟨inv.1, inv.2.done (by rw [hh]; exact al.1)⟩
    all_goals exact Nat.zero_le _
  · have last := inv.2
    vc_for Bnd a 8380417 ∧ Pm.Upto (rd a) (Pm.intt w) (Pm.invTo w 8) j
    · exact ⟨inv.1, Pm.Upto.start last rfl⟩
    · have old : rd a j = Pm.invTo w 8 j := by rw [inv.2 j hi_j, if_neg (Nat.lt_irrefl _)]
      vc
      refine ⟨inv.1.wr (by omega), fun i hi => ?_⟩
      by_cases c : i = j
      · rw [c, rd_wr_same (by omega), if_pos (by omega), h_mulq, old, Pm.intt]
      · rw [rd_wr_ne c, inv.2 i hi]; split
        · rw [if_pos (by omega)]
        · rw [if_neg (by omega)]
    · vc; exact ⟨by assumption, inv.2.done rfl⟩

theorem poly_of_coefs {a : Vec} {p : Nat → Rq} (h : Coefs a 1 p) : Pm.poly (rd a) = p 0 := Pm.poly_of_coef fun j hj => by
  have e : rd a j = (coef (p (j / 256)) (j % 256)).toNat := h.2 j hj
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at e
  rw [e, Int.toNat_of_nonneg (Sig.Assemble.coef_range (p 0) j).1]
theorem unhat_of_hats {a : Vec} {p : Nat → Rq} (h : Hats a 1 p) : Pm.unhat (rd a) = p 0 := Pm.unhat_of fun j hj => by
  have e : rd a j = Pm.hat (p (j / 256)) (j % 256) := h.2 j hj
  rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj] at e
  rw [e, Nat.mod_eq_of_lt (Pm.hat_lt ..)]
theorem hats_of_ntt {a b : Vec} {p : Nat → Rq} (h : Coefs a 1 p) (e : Is b 256 (Pm.ntt (rd a))) : Hats b 1 p :=
  ⟨e.1, fun k hk => by
    have hk' : k < 256 := hk
    show rd b k = Pm.hat (p (k / 256)) (k % 256)
    rw [e.2 k hk', Pm.ntt_eq _ hk', poly_of_coefs h, Nat.div_eq_of_lt hk', Nat.mod_eq_of_lt hk']⟩
theorem coefs_of_intt {a b : Vec} {p : Nat → Rq} (h : Hats a 1 p) (e : Is b 256 (Pm.intt (rd a))) : Coefs b 1 p :=
  ⟨e.1, fun k hk => by
    have hk' : k < 256 := hk
    have t := Pm.intt_eq (rd a) (fun i _ => Nat.le_of_lt (h.bnd i)) hk'
    show rd b k = (coef (p (k / 256)) (k % 256)).toNat
    rw [e.2 k hk', Nat.div_eq_of_lt hk', Nat.mod_eq_of_lt hk', ← unhat_of_hats h, ← t, Int.toNat_natCast]⟩

theorem ntt.spec (a : Vec) (p : Nat → Rq) (h : Coefs a 1 p) : ntt.Does O [] [a] fun _ out => Hats (out 0) 1 p := by
  have sa : a.size = 256 := by have := h.size; omega
  have hw : ∀ i, i < 256 → rd a i = rd a i := fun _ _ => Eq.refl _
  have m : ∀ (r : Nat) (out : Nat → Vec), Is (out 0) 256 (Pm.ntt (rd a)) → Hats (out 0) 1 p := fun _ _ e => hats_of_ntt h e
  exact @Proc.Does.mono O ntt [] [a] _ _ (@ntt_layers O a (rd a) sa (Coefs.bnd h) hw) m
theorem intt.spec (a : Vec) (p : Nat → Rq) (h : Hats a 1 p) : intt.Does O [] [a] fun _ out => Coefs (out 0) 1 p := by
  have sa : a.size = 256 := by have := h.size; omega
  have hw : ∀ i, i < 256 → rd a i = rd a i := fun _ _ => Eq.refl _
  have m : ∀ (r : Nat) (out : Nat → Vec), Is (out 0) 256 (Pm.intt (rd a)) → Coefs (out 0) 1 p := fun _ _ e => coefs_of_intt h e
  exact @Proc.Does.mono O intt [] [a] _ _ (@intt_layers O a (rd a) sa (Hats.bnd h) hw) m
end Threshold.Code
