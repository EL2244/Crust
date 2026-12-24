import Gyre.Async.Proof.Keys.CircGood
import Gyre.Async.Proof.Keys.FieldWit
import Gyre.Async.Proof.Signing.SignsBind
import Gyre.Async.Proof.Signing.SignsCtlRun
import Gyre.Async.Proof.Signing.SignsDef
import Gyre.Async.Proof.Signing.SignsVal
/-! # Shared parts of the witnesses over the field `K48`

This module holds the parts of the witnesses that fix a field or the party counts. It restates them over `K48`, a
field that contains the fields of degree 12 and degree 48 over `F_q`. The witness modules hide their own versions of
these names and open this namespace instead. -/
open Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Gyre.Async.Base Gyre.Async.Game Classical
/-- The power basis of `K48` over `F_q`. -/
def basis48 : PowerBasis Fq K48 := Field.powerBasisOfFiniteOfSeparable Fq K48
end Gyre.Async.Wit48
namespace Gyre.Async.Wit48
open Gyre.Async.Arith Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game

/-- The setup for the witnesses. It has four parties, 0 to 3, at positions 1 to 4. Party 3 is corrupt, and its position is
revealed. -/
def textSetup : Base.Setup K48 :=
  ⟨basis48, ⟨[0, 1, 2, 3], 1, 3⟩, fun p => decide (p = 3), 1, 1, 1, fun _ => [], fun _ _ _ => [4]⟩

end Gyre.Async.Wit48

namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game

abbrev U := V K48
/-- The table of values over `U`. A stream place whose point is `.a r` at index `i` gets `row W i r`, mapped from `F_q`
into `U`. Every other place gets 0. -/
def tab (W : ℕ → Fq) : Place U → U
  | .stream _ _ i _ _ (.point (.a r)) => algebraMap Fq U (row W i r)
  | _ => 0
end Gyre.Async.Wit48

namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game

theorem part_com (r : U) (c : Fin 256) : com.part 0 256 r (c.castLE (by norm_num)) =
    ∑ j : Fin 14, (2 : Fq) ^ j.val • r (finProdFinEquiv (j, c)) := by
  have hc : 0 + c.val < 6 * 256 := by omega
  have e1 := app_map (LinearMap.applyₗ (R := Fq) (M₂ := K48) r) com
    (fun i => (LinearMap.proj (i : Fin 3584) : U →ₗ[Fq] K48)) ⟨0 + c, hc⟩
  simp only [LinearMap.applyₗ_apply_apply] at e1
  simp only [Com.part, LinearMap.pi_apply, Fin.val_castLE, c.2, if_true, nth, hc, dite_true]
  rw [e1, Com.app]
  have hd : (⟨0 + c, hc⟩ : Fin (6 * 256)).divNat = 0 := Fin.ext (by simp [Fin.divNat])
  have hm : (⟨0 + c, hc⟩ : Fin (6 * 256)).modNat = c := Fin.ext (by simp [Fin.modNat])
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd, hm, ringMul_const _ (2 ^ j.val) fun e => ?_]
  · rfl
  · by_cases hj : j.val = 0 <;> simp [hj, com]

theorem binds (r r' : U) (h : r * r = r) (h' : r' * r' = r') (e : com.part 0 256 r = com.part 0 256 r') : r = r' := by
  have bit : ∀ x : U, x * x = x → ∃ a : Fin 3584 → ℕ, (∀ i, a i ≤ 1) ∧ ∀ i, x i = a i := fun x hx => by
    refine ⟨fun i => if x i = 0 then 0 else 1, fun i => by dsimp only; split <;> omega, fun i => ?_⟩
    by_cases h0 : x i = 0
    · simp [h0]
    · simpa [h0] using mul_left_cancel₀ h0 ((congrFun hx i).trans (mul_one _).symm)
  obtain ⟨a, ha, ea⟩ := bit r h
  obtain ⟨b, hb, eb⟩ := bit r' h'
  funext i
  obtain ⟨⟨j, c⟩, rfl⟩ := (finProdFinEquiv (m := 14) (n := 256)).surjective i
  have e1 := congrFun e (c.castLE (by norm_num))
  rw [part_com, part_com] at e1
  have cast : ∀ (x : U) (a : Fin 3584 → ℕ), (∀ i, x i = a i) → ∑ j : Fin 14, (2 : Fq) ^ j.val • x (finProdFinEquiv (j, c)) =
      ((∑ j : Fin 14, 2 ^ j.val * a (finProdFinEquiv (j, c)) : ℕ) : K48) := fun x a ea => by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ea, Algebra.smul_def, map_pow, map_ofNat]
  have small : ∀ a : Fin 3584 → ℕ, (∀ i, a i ≤ 1) → ∑ j : Fin 14, 2 ^ j.val * a (finProdFinEquiv (j, c)) < q := fun a ha =>
    lt_of_le_of_lt (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ha _)) (by decide)
  rw [cast r a ea, cast r' b eb, CharP.natCast_eq_natCast K48 q] at e1
  have := bits_inj 14 _ _ (fun j => ha _) (fun j => hb _) (Nat.ModEq.eq_of_lt_of_lt e1 (small a ha) (small b hb))
  rw [ea, eb, congrFun this j]

theorem vec_zero {n : ℕ} : vec (L := K48) (0 : Fin n → Fq) = 0 := by
  funext c; simp [vec, nth]

end Gyre.Async.Wit48

namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game
open scoped ENNReal

instance : Fintype K48 := Fintype.ofFinite _
theorem card_big (r : Committee ℕ) : 1000 ≤ Fintype.card (field K48 (degree r)) := by
  have h := basesOf48_dim
  rw [Module.card_eq_pow_finrank (K := Fq), ZMod.card, (basesOf48 _).finrank]
  rcases degree_cases r with e | e <;> rw [e]
  · rw [h.1]; norm_num [q]
  · rw [h.2]; norm_num [q]
end Gyre.Async.Wit48

set_option linter.unusedSectionVars false
namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game
def entry (a4 a2 a3 : U) : U := nodes.interp [4, 2] (fun l => diag ((if l = 4 then a4 else a2) 0)) 3 - diag (a3 0)
def head (ks : List (List U)) (l : ℕ) : U := (Ctx.keyOf ks l).headD 0
def keysIn (v : Option (State ℕ U)) : List (List U) :=
  (v.bind fun σ => σ.procs.head?.bind (·.mem.findSome? fun | .dealt _ ks _ => some ks | _ => none)).getD []
def itemIn (v : Option (State ℕ U)) : List U := (v.bind fun σ => σ.procs.head?.bind
  (·.mem.findSome? fun | .made _ l (.deal _ _ it) => if l = 3 then some it else none | _ => none)).getD []
end Gyre.Async.Wit48

namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game
variable {H : Bytes → Common.Out}
attribute [local irreducible] prepare finish stepsOn passing signature Circuit.verify Circuit.accepts
section Fields
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {k : Key} {s : Sid ℕ (V L)} {η : Shape} {vals : List (Step × List (V L))}
  {r m : ℕ} {rd : Ready Sv}
theorem live_eq : (p.circ H k).live s η vals r = (p.ready H k s η vals r).isSome := rfl
theorem voids_eq : (p.circ H k).voids s η vals r = ((((p.scalars (valsAt vals (.w r))).take 308).any fun v => 16 ^ 5 ≤ v.val) ||
    decide (16 ≤ (((p.scalars (valsAt vals (.w r))).take 308).getD 307 0).val)) := rfl
theorem accepts_of (h : p.ready H k s η vals r = some rd) (ha : p.passes H k vals r rd.d) :
    (p.circ H k).accepts s η vals r = true := by
  simp only [Setup.circ, Plan.circ, Setup.base, h, Option.any_some, decide_eq_true_eq]
  exact ha
theorem result_of (h : p.ready H k s η vals r = some rd) {lam : List Fq}
    (e1 : (p.scalars (valsAt vals (.lam r))).take 640 = lam) (h1 : ∀ v ∈ lam, v.val < 1024 ^ 2)
    (h2 : PrH H (signature k.A k.t rd.d (p.enc m) (p.mu H k m) ((p.late vals r).getD 0 [])
      ((p.late vals r).getD 1 []) lam >>= Circuit.verify k.rho k.A k.t) = 1) :
    ((p.circ H k).result s η m vals r).isSome = true := by
  have e : (p.circ H k).result s η m vals r = (p.base H k).result s η m vals r := rfl
  subst e1
  rw [e, Setup.base]
  dsimp only
  rw [h, Option.bind_some]
  exact ite_isSome ⟨h1, h2⟩ _
end Fields
end Gyre.Async.Wit48

set_option linter.unusedSectionVars false
namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game
theorem engine_real {c : Ctx Fq U ℕ} (h1 : c.cor = fun q => decide (q = 3)) (h2 : c.I.N = 256) :
    Engine c (fun _ => c) .none (c.step .none) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => by simp only [ite_self]; rfl, h1, h2, .inl rfl⟩
end Gyre.Async.Wit48

namespace Gyre.Async.Wit48
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical Gyre.Async.Base Gyre.Async.Base.Wit Gyre.Async.Base.Ctl Gyre.Async.Game

theorem lifted_ne {l : List Fq} (h : l ≠ []) : (lifted l : List U) ≠ [] := by simpa [lifted] using h
end Gyre.Async.Wit48
