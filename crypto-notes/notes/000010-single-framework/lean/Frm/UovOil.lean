import Frm.UovShort
import Frm.UovCond
import Frm.SelDef
import Frm.EvJoin
namespace Frm
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Key Arith
open Frm.Lss (msum)
open Frm.Ov (cond)
set_option linter.unusedSectionVars false
attribute [local instance 5000] Classical.propDecidable

/-- A scheme with an oil space: the public map P from V to vectors indexed by J, vinegar values in Vn, oil coordinates in U. -/
structure Oil (K Key Pk Sa Vn U V J : Type) where
  gen : Dist Key
  pub : Key → Pk
  salt : Dist Sa
  P : Pk → V → J → K
  vin : Vn → V
  oil : Key → U → V

namespace Oil
variable {K Key Pk Sa Vn U V J Pt In : Type} [CommRing K] [Mod K U] [Mod K V]
/-- The polar form P(a + b) − P(a) − P(b). -/
def polar (P : V → J → K) (a b : V) : J → K := fun j => P (a + b) j - P a j - P b j
variable (S : Oil K Key Pk Sa Vn U V J)
/-- P is quadratic (its polar form is bilinear) and vanishes on the oil space, the image of a linear map. -/
structure Ok : Prop where
  quad : ∀ p a b c (r : K) j, polar (S.P p) a (b + Mod.smul r c) j = polar (S.P p) a b j + r * polar (S.P p) a c j
  lin : ∀ k x y (r : K), S.oil k (x + Mod.smul r y) = S.oil k x + Mod.smul r (S.oil k y)
  vanish : ∀ k y j, S.P (S.pub k) (S.oil k y) j = 0
/-- The matrix of the linear system for the vector v, as a map. -/
def A (k : Key) (v : V) (y : U) : J → K := polar (S.P (S.pub k)) v (S.oil k y)
/-- The system has full row rank. -/
def Full (k : Key) (v : V) : Prop := ∀ t, ∃ y, S.A k v y = t
/-- The verifier. -/
noncomputable def vf (p : Pk ⊕ List Pt) (m : In) (σ : Sa × V) : Prog (In × Sa) (J → K) Bool := match p with
  | .inl pk => .ask (m, σ.1) fun t => .ret (decide (S.P pk σ.2 = t))
  | .inr _ => .ret false

variable [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
/-- **The signer**: a salt, the target t = H(m, salt), vinegar values resampled until the rank is full (Ov.retry_iff), and a
uniform solution of P(v + O y) = t. The key is the last part of a record. -/
noncomputable def alg (Pt In : Type) : Alg (MX Sa (J → V) V Key) (Pk ⊕ List Pt) In (Sa × V) (In × Sa) (J → K) where
  gen := S.gen.map fun k => (0, 0, 0, k)
  pub x := .inl (S.pub x.2.2.2)
  eval x m := let k := x.2.2.2
    .coin S.salt fun s => .ask (m, s) fun t => .coin (cond fun v => S.Full k (S.vin v)) fun v =>
      .coin (cond fun y => S.P (S.pub k) (S.vin v + S.oil k y) = t) fun y => .ret (s, S.vin v + S.oil k y)

/-- The columns col k v of a right inverse A⁺ of each system of full rank. -/
def Inv (col : Key → V → J → U) : Prop := ∀ k v, S.Full k v → ∀ i j, S.A k v (col k v i) j = if j = i then 1 else 0
/-- A matrix, given by its columns, applied to t. -/
def app {W : Type} [Mod K W] (M : J → W) (t : J → K) : W := msum K (univ J) fun i => Mod.smul (t i) (M i)
/-- The abstract signer with (v, y₀) uniform among the vectors of full rank and in the kernel, and M = O A⁺. -/
noncomputable def mayo (col : Key → V → J → U) : Mayo Sa (J → V) (J → K) U V Key Pk (J → K) where
  gen := S.gen.map fun k => (0, 0, 0, k)
  pub x := S.pub x.2.2.2
  P := S.P
  draw x := (cond fun v => S.Full x.2.2.2 (S.vin v)).bind fun v =>
    (cond fun y => S.A x.2.2.2 (S.vin v) y = fun _ => 0).map fun y => (S.vin v, y)
  pinv x v := app (col x.2.2.2 v)
  mat x v i := S.oil x.2.2.2 (col x.2.2.2 v i)
  salt := S.salt
  tgt t := t
  app := app
  oil := S.oil

variable {S} (h : S.Ok)

section lin
variable {W W' : Type} [Mod K W] [Mod K W'] {f : W → W'} (hf : ∀ x y (r : K), f (x + Mod.smul r y) = f x + Mod.smul r (f y))
include hf
theorem lin_add (x y : W) : f (x + y) = f x + f y := by have := hf x y 1; rwa [Mod.one_smul, Mod.one_smul] at this
theorem lin_zero : f 0 = 0 := add_cancel K (c := f 0) (by rw [← lin_add hf, Mod.zero_add (K := K), Mod.zero_add (K := K)])
theorem lin_app (M : J → W) (t : J → K) : f (app M t) = app (fun i => f (M i)) t := by
  unfold app
  induction univ J with
  | nil => exact lin_zero hf
  | cons i l ih => rw [Lss.msum_cons, Lss.msum_cons, Mod.add_comm (K := K), hf, ih, Mod.add_comm (K := K)]
omit hf in
theorem app_sub (M : J → W) (t t' : J → K) : app M (sub K t t') = sub K (app M t) (app M t') := by
  unfold app sub
  rw [Lss.smul_msum, ← Lss.msum_add]
  exact Lss.msum_congr fun i _ => (Mod.add_smul (t i) (-1 * t' i) _).trans (by rw [Mod.mul_smul])
omit hf in
theorem app_unit (t : J → K) : app (fun i j => if j = i then (1 : K) else 0) t = t := funext fun j => by
  have e : ∀ l : List J, msum K l (fun i => Mod.smul (t i) fun j => if j = i then (1 : K) else 0) j =
      Arith.lsum l fun i => t i * if j = i then 1 else 0 := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => rw [Arith.lsum_cons, ← ih]; rfl
  refine (e _).trans ((lsum_single nodup_univ (mem_univ j) fun b _ n => ?_).trans ?_)
  · rw [if_neg (Ne.symm n)]; grind
  · rw [if_pos rfl]; grind
end lin

section
include h
theorem A_lin (k v) (x y : U) (r : K) : S.A k v (x + Mod.smul r y) = S.A k v x + Mod.smul r (S.A k v y) :=
  funext fun j => by unfold A; rw [h.lin]; exact h.quad ..
/-- With the vinegar values fixed, the equations of the verifier are linear in the oil coordinates. -/
theorem P_oil (k v y j) : S.P (S.pub k) (v + S.oil k y) j = S.P (S.pub k) v j + S.A k v y j := by
  have := h.vanish k y j
  unfold A polar; grind
end
include h
theorem A_inv {col} (hc : S.Inv col) {k v} (f : S.Full k v) (t : J → K) : S.A k v (app (col k v) t) = t := by
  rw [lin_app (A_lin h k v), show (fun i => S.A k v (col k v i)) = _ from funext fun i => funext (hc k v f i), app_unit]
theorem mayo_ok (col) : (S.mayo col).Ok K where
  app_l a b r t := by
    show app _ t = app a t + Mod.smul r (app b t)
    unfold app
    rw [Lss.smul_msum, ← Lss.msum_add]
    refine Lss.msum_congr fun i _ => (Mod.smul_add (t i) (a i) (Mod.smul r (b i))).trans ?_
    rw [← Mod.mul_smul, ← Mod.mul_smul, show t i * r = r * t i by grind]
  oil_r o := lin_add (h.lin o)
  pinv_r _ _ := app_sub _
  mat _ _ t := (lin_app (h.lin _) _ t).symm

/-- A uniform element of the kernel plus A⁺(t − P(v)) is a uniform solution. -/
theorem solution {col} (hc : S.Inv col) {k v} (f : S.Full k v) (t : J → K) (G : U → Rat) :
    (cond fun y => S.A k v y = fun _ => 0).E (fun y => G (app (col k v) (sub K t (S.P (S.pub k) v)) + y)) =
      (cond fun y => S.P (S.pub k) (v + S.oil k y) = t).E G := by
  refine Ov.cond_bij (fun y => app (col k v) (sub K t (S.P (S.pub k) v)) + y) (fun y => sub K y (app (col k v) (sub K t (S.P (S.pub k) v))))
    (fun a => by rw [Mod.add_comm (K := K), add_sub]) (fun b => add_sub' _ _) (fun y => ?_) G
  have e : ∀ j, S.P (S.pub k) (v + S.oil k (app (col k v) (sub K t (S.P (S.pub k) v)) + y)) j = t j + S.A k v y j := fun j => by
    rw [P_oil h, lin_add (A_lin h k v), A_inv h hc f]
    show _ + (t j + -1 * S.P (S.pub k) v j + _) = _
    grind
  exact ⟨fun a => funext fun j => by rw [e, a]; grind, fun a => funext fun j => by have := e j; rw [a] at this; grind⟩

/-- **The abstract signer of this instance is the signer.** -/
theorem signer_eq {col} (hc : S.Inv col) (uY x) (m : In) (τ) :
    Eqv ((((S.mayo col).alg K (Pt := Pt)).eval x m).run (lazy uY) τ) (((S.alg Pt In).eval x m).run (lazy uY) τ) := fun G => by
  simp only [Mayo.alg, alg, mayo, E_coin, E_ask, E_ret, E_bind, E_map]
  exact E_congr _ fun s => E_congr _ fun y => E_congr_supp fun v hv =>
    solution h hc (Ov.supp_cond hv :) y.1 fun u => G ((s, S.vin v + S.oil x.2.2.2 u), y.2)
theorem outSim {col} (hc : S.Inv col) (uY) : OutSim ((S.mayo col).prog K (Pt := Pt) (In := In)) (S.alg Pt In) ((S.mayo col).slot K)
    Sum.inr some 2 uY (Mayo.sim K) 0 where
  key _ _ _ _ _ e := nomatch e
  slot k a g W m τ hk e := (((S.mayo col).outSim K (mayo_ok h col) uY).slot k a g W m τ hk e).congr (Eqv.refl _) fun G => by
    rw [E_run_bind, E_run_bind]; exact signer_eq h hc uY k m τ _

/-- **Linear systems**: the ideal execution on slots (salt, O A⁺, v + O(y₀ − A⁺ P(v))) realizes the signer, with no error. -/
theorem oil_realizes {col} (hc : S.Inv col) (P : Pol Pt) (n : Nat) {uY : List (J → K)} (hY : uY ≠ []) :
    Realizes 0 (ideal ((S.mayo col).prog K) P 0 uY (stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))
      (simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K)) ((S.alg Pt In).res P true uY) :=
  (sim_realizes P 0 n hY Rat.le_refl ((S.mayo col).shape K) (outSim h hc uY)).mono (by grind)
/-- **A forgery on any MPC layer for linear maps** is an EUF-CMA forgery against the signer and the verifier, up to δ. -/
theorem oil_cma {δ : Rat} {A' C' : Type} {col} (hc : S.Inv col) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List (J → K)}
    (hY : uY ≠ []) {R : Res (BH Pt (Lab Nat In) (MX Sa (J → V) V Key) (Sa × V)) (BB (Pk ⊕ List Pt) (Sa × V)) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (stdSrc (S.alg Pt In).gen (S.alg Pt In).pub ((S.mayo col).slot K) Sum.inr n))) (T) :
    forge P true S.vf (scheme ((S.mayo col).prog K) P uY R) T ≤ cma (S.alg Pt In) S.vf uY (Ev.toCma
      (((((σ.left _ _).right _ _).comp (simRun ((S.mayo col).prog K) P (linBox K P.cor Q) _ _)).comp
        (simStd ((S.mayo col).prog K) P Sum.inr some n (Mayo.sim K))).absorb T)) + δ := by
  have := Ev.engine_cma P (linBox K P.cor Q) rfl (lin_reads _ _) n hY Rat.le_refl ((S.mayo col).shape K) (outSim h hc uY) hR S.vf T
  rwa [Rat.mul_zero, Rat.add_zero] at this

theorem solvable {k v} (f : S.Full k v) (t) : ∃ y, S.P (S.pub k) (v + S.oil k y) = t :=
  let ⟨y, e⟩ := f fun j => t j - S.P (S.pub k) v j
  ⟨y, funext fun j => by rw [P_oil h, e]; grind⟩
/-- **Correctness**: if some vinegar values give full rank, the signer answers and the verifier accepts, with probability 1. -/
theorem verifies (hs : S.salt.mass = 1) {uY : List (J → K)} (hY : uY ≠ []) (x) (f : ∃ v, S.Full x.2.2.2 (S.vin v)) (m : In) (τ) :
    ((((S.alg Pt In).eval x m).bind (S.vf ((S.alg Pt In).pub x) m)).run (lazy uY) τ).E (fun r => ind r.1) = 1 := by
  simp only [alg, Prog.bind, E_coin, E_ask, vf, E_ret]
  refine (E_congr _ fun s => ?_).trans hs
  refine (E_congr_supp fun y hy => ?_).trans (lazy_mass hY τ (m, s))
  refine (E_congr_supp fun v hv => ?_).trans (Ov.cond_mass f)
  refine (E_congr_supp fun u hu => ?_).trans (Ov.cond_mass (solvable h (Ov.supp_cond hv :) y.1))
  rw [E_lazy_some (Run.lazy_ext hy).1, decide_eq_true (Ov.supp_cond hu)]; rfl
theorem slot_mass (hs : S.salt.mass = 1) (col x) (f : ∃ v, S.Full x.2.2.2 (S.vin v)) : ((S.mayo col).slot K x).mass = 1 := by
  simp only [Mayo.slot, mayo, mass, E_bind, E_map]
  exact (E_congr _ fun s => (E_congr _ fun v => Ov.cond_mass (p := fun y => S.A x.2.2.2 (S.vin v) y = fun _ => 0) ⟨0, lin_zero (A_lin h _ _)⟩).trans (Ov.cond_mass f)).trans hs

/-- **A slot must serve one input**: the values opened for two targets on one slot differ by a non-zero vector of the oil space. -/
theorem reuse {col} (hc : S.Inv col) (k) {x} (hx : ((S.mayo col).slot K k).Supp x) {t t' : J → K} (ne : t ≠ t') :
    ∃ y, sub K (x.2.2.1 + app x.2.1 t) (x.2.2.1 + app x.2.1 t') = S.oil k.2.2.2 y ∧ S.oil k.2.2.2 y ≠ 0 := by
  obtain ⟨s, -, hx⟩ := supp_bind hx
  obtain ⟨d, hd, rfl⟩ := supp_map hx
  obtain ⟨v, hv, hd⟩ := supp_bind hd
  obtain ⟨y, -, rfl⟩ := supp_map hd
  have hv := Ov.supp_cond hv
  refine ⟨app (col k.2.2.2 (S.vin v)) (sub K t t'), ?_, fun e => ne (funext fun j => ?_)⟩
  · have e : ∀ a b c : V, sub K (a + b) (a + c) = sub K b c := fun a b c => add_cancel K (c := a + c) (by
      rw [sub_add, Mod.add_comm (K := K) a c, ← Mod.add_assoc (K := K), sub_add, Mod.add_comm (K := K)])
    rw [lin_app (h.lin _), app_sub, e]; rfl
  · have a := congrFun (A_inv h hc hv (sub K t t')) j
    have z := congrFun (lin_zero (A_lin h k.2.2.2 (S.vin v))) j
    unfold A at a z
    rw [lin_zero (h.lin _)] at z
    rw [e, z] at a
    have a : (0 : K) = t j + -1 * t' j := a
    grind
end Oil
end Frm
