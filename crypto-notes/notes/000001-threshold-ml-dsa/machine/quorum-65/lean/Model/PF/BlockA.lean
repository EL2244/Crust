import Model.PF.Smooth
import Model.PF.Filter
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
open Sig.Assemble (toq Rq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat dtLaw eLaw condOn condPass flatW draws prodF

theorem roundP_add (N k : Int) : Sig.Lift.roundP (N + 16476570255361 * k) = Sig.Lift.roundP N + k := by
  unfold Sig.Lift.roundP; omega
theorem cmod_congr {a b : Int} (h : a % 16476570255361 = b % 16476570255361) :
    Sig.cmod a 16476570255361 = Sig.cmod b 16476570255361 := by
  unfold Sig.cmod; rw [h]
theorem zbar_mod (f : Nat) (x xk Z e : Nat → Int) (us : Nat → Nat → Nat) (n : Nat) (d : Int)
    (hZ : Z n = 8380417 * lam n * x n + 16476570255361 * d + e n) :
    zbar f xk Z us n % 8380417 = (lifted f (fun m => x m - xk m) (e, us) n + d) % 8380417 := by
  unfold zbar lifted Sig.Lift.Round Sig.Lift.lifted Sig.Lift.residue
  dsimp only
  have h1 : Z n - 8380417 * lam n * xk n = 8380417 * (lam n * (x n - xk n)) + 16476570255361 * d + e n := by rw [hZ]; grind
  rw [h1]
  generalize lam n * (x n - xk n) = a
  have h2 : 8380417 * a + 16476570255361 * d + e n
      = (8380417 * (a % 16476570255361) + e n) + 16476570255361 * (d + 8380417 * (a / 16476570255361)) := by omega
  rw [h2, roundP_add, cmod_congr (a := -(8380417 * (a % 16476570255361) + e n + 16476570255361 * (d + 8380417 * (a / 16476570255361))))
    (b := -(8380417 * (a % 16476570255361)) - e n) (by omega)]
  generalize Sig.Lift.roundP _ = r
  generalize (_ + _ - _) / (16476570255361 : Int) = c
  omega

theorem toq_polys (s : Nat → Int) (i : Nat) : toq (polys s i) = polysQ s i :=
  Sig.NP.ext_coeff fun j hj => by
    unfold toq polys polysQ Sig.Assemble.ofInts
    rw [Sig.NP.map_coeff, Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]
theorem coeff_mul_q (c : Sig.NP Int) (s : Nat → Int) (i j : Nat) :
    (toq c * polysQ s i).coeff j = (((c * polys s i).coeff j : Int) : Fq) := by
  rw [← toq_polys]
  have : toq (c * polys s i) = toq c * toq (polys s i) := (Sig.NP.isHom_map Sig.NP.isHom_intCast).map_mul _ _
  rw [← this]; rfl
theorem cast_shift {a b c : Int} (h : a % 8380417 = (b + c) % 8380417) : (a : Fq) = (b : Fq) + (c : Fq) := by
  rw [← Ring.intCast_add]; exact (Sig.ZP.intCast_eq_iff _ _).2 h
section
variable {zb y s : Nat → Int} {c : Sig.NP Int}
  (h : ∀ n, n < 2816 → zb n % 8380417 = (y n + (c * polys s (n / 256)).coeff (n % 256)) % 8380417)
include h
theorem resp_eq {n : Nat} (hn : n < 2816) : (zb n : Fq) = (y n : Fq) + (toq c * polysQ s (n / 256)).coeff (n % 256) := by
  rw [coeff_mul_q]; exact cast_shift (h n hn)
theorem polys_shift {i : Nat} (hi : i < 11) : polysQ zb i = polysQ y i + toq c * polysQ s i :=
  Sig.NP.ext_coeff fun j hj => by
    have e := resp_eq h (n := 256 * i + j) (by omega)
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega] at e
    show _ = (polysQ y i).coeff j + (toq c * polysQ s i).coeff j
    unfold polysQ Sig.Assemble.ofInts at *
    rw [Sig.NP.coeff_ofCoeffs _ hj, Sig.NP.coeff_ofCoeffs _ hj]; exact e
theorem abar_shift (A : Mat) {i : Nat} (hi : i < 6) :
    abar A (polysQ zb) i - toq c * abar A (polysQ s) i = abar A (polysQ y) i := by
  unfold abar Sig.Assemble.matVec
  simp only [Sig.sumTo]
  rw [polys_shift h (i := 0) (by omega), polys_shift h (i := 1) (by omega), polys_shift h (i := 2) (by omega),
    polys_shift h (i := 3) (by omega), polys_shift h (i := 4) (by omega), polys_shift h (i := 5 + i) (by omega)]
  grind
end
theorem tab_getD {α : Type} {n m : Nat} (g : Nat → α) (z : α) (h : m < n) : (tab n g).getD m z = g m := by
  unfold tab; simp [List.getD_eq_getElem?_getD, h]
theorem polyQ_tOf (A : Mat) (s : Nat → Int) {i : Nat} (hi : i < 6) : polyQ ((tOf A s).getD · 0) 0 i = abar A (polysQ s) i :=
  Sig.NP.ext_coeff fun j hj => by
    unfold polyQ tOf
    rw [Sig.NP.coeff_ofCoeffs _ hj]
    dsimp only
    rw [tab_getD _ _ (by omega), show (0 + 256 * i + j) / 256 = i by omega, show (0 + 256 * i + j) % 256 = j by omega]
theorem wAcc_eq (E : Env) (k : FKey) (y' : Y) {zb y : Nat → Int}
    (h : ∀ n, n < 2816 → zb n % 8380417 = (y n + (E.chal y' * polys k.s (n / 256)).coeff (n % 256)) % 8380417) :
    wAcc E (k.key' E) y' zb = wOfA (E.xa k.rho) y := by
  funext n
  have hn := n.isLt
  unfold wAcc wOfA FKey.key'
  dsimp only
  rw [polyQ_tOf _ _ (by omega), abar_shift h _ (by omega)]

theorem mask_law (T : Int) (G : FP0 → Nat → Rat) :
    (unifT FP0).E (fun v => G v ((v.val - T) % 16476570255361).toNat)
      = (unifNat 16476570255361).E fun r => G ((T + r : Int) : FP0) r := by
  have e1 := unifT_shift 16476570255361 (T : FP0) fun v => G v ((v.val - T) % 16476570255361).toNat
  have e2 := unifNat_Zp 16476570255361 fun a => G (a + (T : FP0)) a.val
  refine e1.symm.trans (Eq.trans (E_congr _ fun a => ?_) (e2.symm.trans (E_congr_supp fun r hr => ?_)))
  · have h1 : (a + (T : FP0)).val = (a.val + (T : FP0).val) % 16476570255361 := Sig.ZP.val_add a (T : FP0)
    have h2 : (((T : FP0).val : Nat) : Int) = T % 16476570255361 := Sig.ZP.val_intCast (p := 16476570255361) T
    have h3 : a.val < 16476570255361 := a.val_lt
    have h4 : ((((a + (T : FP0)).val : Int) - T) % 16476570255361).toNat = a.val := by
      omega
    rw [h4]
  · have h1 := unifNat_supp hr
    have h2 : (nat r : FP0).val = r := Nat.mod_eq_of_lt h1
    have h3 : (nat r : FP0) = ((r : Int) : FP0) := by rw [Ring.intCast_natCast]; rfl
    show G (nat r + (T : FP0)) (nat r : FP0).val = _
    rw [h2, h3, ← Ring.intCast_add, Int.add_comm]

theorem condOn_const {α β : Type} [DecidableEq β] {d : Dist α} (hd : d.mass = 1) (c r : β) :
    Eqv (condOn d (fun _ => c) r) d := fun g => by
  by_cases e : c = r
  · have h : d.Pr (fun _ => decide (c = r)) = 1 := by unfold Pr; simp only [e, decide_true, ind_true]; exact hd
    rw [E_condOn d _ r (by rw [h]; decide), h]
    simp [e, inv_one']
  · have h : d.Pr (fun _ => decide (c = r)) = 0 := by unfold Pr; simp only [e, decide_false, ind_false]; exact E_zero _
    simp only [condOn, h, dite_true]
theorem DY_eq (E : Env) (k : FKey) (h : I0 × ((Nat → Int) × (Nat → Nat)) × (Fin 4 → Option Unit)) (j : Fin 4)
    (g : (Nat → Int) → Rat) : ((k.att E).DY h j).E g = (dtLaw h.1.f).E fun d =>
      g (lifted h.1.f (fun m => h.2.1.1 (2816 * j + m) - (ofFin (h.1.1 j) 0 m).val) d) := by
  simp only [Lit.toAtt, FKey.lit, E_map]
  exact condOn_const (dtLaw_mass _) _ _ _
theorem f_range (i : I0) : 1 ≤ i.f ∧ i.f ≤ 63 := by
  have := i.2.2.1.isLt
  unfold I0.f; omega

def coreE (s : Nat → Sig.NP Int) (f : Nat) (c : Sig.NP Int) (x : Nat → Int) (En : Nat) : Dist (Nat × Option (Nat → Int)) :=
  (unifNat 16476570255361).bind fun v => (eLaw f).map fun e =>
    (v, if Sig.Accept.acceptBit Sig.small v (((v : Int) - Sig.sixSigmaTheta (Sig.part 5 20) c (polys x) s - En) % 16476570255361) = 1 then
      some fun n => if n < 2816 then 8380417 * lam n * x n + 16476570255361 * (c * s (n / 256)).coeff (n % 256) + e n else 0
    else none)
theorem core1_eq (s : Nat → Sig.NP Int) (f : Nat) (c : Sig.NP Int) (x : Nat → Int) :
    core1 s f c x = noiseLaw.bind (coreE s f c x) := rfl
theorem core1_mass (s : Nat → Sig.NP Int) (f : Nat) (c : Sig.NP Int) (x : Nat → Int) : (core1 s f c x).mass = 1 :=
  mass_bind noiseLaw_mass fun _ => mass_bind unifP_mass fun _ => (mass_map _ _).trans (eLaw_mass f)

theorem pubs_uY (E : Env) (k : Key) (tr : Y) : (pubs E k tr).uY = univ Y := by simp only [pubs]
theorem pubs_pass (E : Env) (k : Key) (tr : Y) : (pubs E k tr).pass = E.pass := by simp only [pubs]
theorem pubs_tr (E : Env) (k : Key) (tr : Y) : (pubs E k tr).tr = tr := by simp only [pubs]
theorem att_DV (E : Env) (k : FKey) : (k.att E).DV = unifT FP0 := by simp only [Lit.toAtt, FKey.lit]

theorem att_wOf (E : Env) (k : FKey) (y : Nat → Int) : (k.att E).wOf y = wOfA (E.xa k.rho) y := by
  funext n; simp only [Lit.toAtt, FKey.lit, wOfA]

theorem entry_dom {F : Rat} (hF : 1 ≤ F) (E : Env) (k : FKey) (tr : Y)
    (hS : ∀ f, 1 ≤ f → f ≤ 63 → ∀ X, Dom F ((eLaw f).map (liftView (E.xa k.rho) X)) flatView)
    (h : I0 × ((Nat → Int) × (Nat → Nat)) × (Fin 4 → Option Unit)) (j : Fin 4) :
    Dom F ((k.att E).cmp1 (pubs E (k.key' E) tr) h j (.fresh : Stage (Nat → Int) Y FP0) none)
      ((condPass (univ Y) E.pass).bind fun y =>
        (coreE (polys k.s) h.1.f (E.chal y) (fun n => h.2.1.1 (2816 * j + n)) (h.2.1.2 j)).bind (post1 E (k.key' E) h.1 j y)) := by
  intro g hg
  rw [Att.E_cmp1_fresh, DY_eq, E_comm, E_bind, ← E_mul_left, pubs_uY, pubs_pass]
  refine E_mono _ fun y => ?_
  rw [E_comm]
  rw [att_DV, ← unifNat_Zp 16476570255361]
  unfold coreE
  simp only [E_bind, E_map]
  rw [← E_mul_left]
  refine E_mono_supp fun v hv => ?_
  have h1 : v < 16476570255361 := unifNat_supp hv
  have h2 : (nat v : FP0).val = v := Nat.mod_eq_of_lt h1
  have hrel : ∀ yb, (k.att E).rel h j yb y (nat v) =
      if Sig.Accept.acceptBit Sig.small v (((v : Int) - Sig.sixSigmaTheta (Sig.part 5 20) (E.chal y)
          (polys fun n => h.2.1.1 (2816 * j + n)) (polys k.s) - h.2.1.2 j) % 16476570255361) = 1 then
        some fun n : Fin 1280 => (yb n : Fq) + (toq (E.chal y) * polysQ k.s (n / 256)).coeff (n % 256) else none := fun yb => by
    simp only [Lit.toAtt, FKey.lit, id]
    rw [h2]
    have a : (k.tested E h.2.1 j y + ((((v : Int) - k.tested E h.2.1 j y) % 16476570255361).toNat : Nat)) % 16476570255361 = v := by omega
    have b : (((((v : Int) - k.tested E h.2.1 j y) % 16476570255361).toNat : Nat) : Int) =
        ((v : Int) - Sig.sixSigmaTheta (Sig.part 5 20) (E.chal y) (polys fun n => h.2.1.1 (2816 * j + n)) (polys k.s) - h.2.1.2 j)
          % 16476570255361 := by unfold FKey.tested; omega
    rw [a, b]
  simp only [hrel, att_wOf]
  split
  ·
    simp only [post1, E_map]
    have e : (dtLaw h.1.f).E (fun d => g (.fresh (wOfA (E.xa k.rho) (lifted h.1.f (fun m => h.2.1.1 (2816 * j + m) - (ofFin (h.1.1 j) 0 m).val) d))
        y (nat v) (some fun n => ((lifted h.1.f (fun m => h.2.1.1 (2816 * j + m) - (ofFin (h.1.1 j) 0 m).val) d n : Int) : Fq) +
          (toq (E.chal y) * polysQ k.s (n / 256)).coeff (n % 256))))
        = (eLaw h.1.f).E fun e => (usLaw h.1.f).E fun us =>
          let zb := zbar h.1.f (fun m => (ofFin (h.1.1 j) 0 m).val) (fun n => if n < 2816 then 8380417 * lam n * h.2.1.1 (2816 * j + n) +
            16476570255361 * (E.chal y * polys k.s (n / 256)).coeff (n % 256) + e n else 0) us
          g (.fresh (wAcc E (k.key' E) y zb) y (nat v) (some fun n => (zb n : Fq))) := by
      unfold dtLaw usLaw
      simp only [E_bind, E_map]
      refine E_congr _ fun e => E_congr _ fun us => ?_
      have hz := fun n (hn : n < 2816) => zbar_mod h.1.f (fun n => h.2.1.1 (2816 * j + n)) (fun m => (ofFin (h.1.1 j) 0 m).val)
        (fun n => if n < 2816 then 8380417 * lam n * h.2.1.1 (2816 * j + n) +
            16476570255361 * (E.chal y * polys k.s (n / 256)).coeff (n % 256) + e n else 0) e us n
        ((E.chal y * polys k.s (n / 256)).coeff (n % 256)) (by simp only [hn, if_true])
      rw [wAcc_eq E k y hz, funext fun n : Fin 1280 => resp_eq hz (n := n.val) (by have := n.isLt; omega)]
    refine Rat.le_trans (le_of_eq' e) ?_
    have := Rat.mul_le_mul_of_nonneg_right hF (E_nonneg (eLaw h.1.f) fun e => E_nonneg (usLaw h.1.f) fun us =>
      hg (let zb := zbar h.1.f (fun m => (ofFin (h.1.1 j) 0 m).val) (fun n => if n < 2816 then 8380417 * lam n * h.2.1.1 (2816 * j + n) +
            16476570255361 * (E.chal y * polys k.s (n / 256)).coeff (n % 256) + e n else 0) us
          .fresh (wAcc E (k.key' E) y zb) y (nat v) (some fun n => (zb n : Fq))))
    rw [Rat.one_mul] at this
    exact this
  ·
    simp only [post1, E_map]
    rw [E_one (eLaw_mass _)]
    have := w_dom (fun m => h.2.1.1 (2816 * j + m) - (ofFin (h.1.1 j) 0 m).val) (hS _ (f_range h.1).1 (f_range h.1).2 _)
      (fun w => g (.fresh w y (nat v) none)) fun _ => hg _
    rw [E_map] at this
    exact this

end E2E.PF
