import Frm.AdExtAlg
import Frm.AdPadShamir
namespace Frm.Ad.Ext
section
open Classical Lean.Grind Arith Frm.Lss
open Frm.Mod (smul)
open Frm.Ad.Eng (Setup Coords)
variable {K F I X O Pt : Type} [Field K] [Field F] [FinT I] (B : Basis K F I) [Mod K X] [Mod K O]
theorem msum_at {ι : Type} (l : List ι) (f : ι → Over B X) (k : I) : msum F l f k = msum K l (f · k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (f i k + ·) ih
/-- The embedded elements of a spanning list span the extended values, with points in F. -/
theorem setup_over {pt inv : Pt → F} (hu : ∀ i, inv i * pt i = 1) (hd : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {bs : List X}
    (hb : ∀ x : X, ∃ κ : X → K, x = msum K bs fun b => smul (κ b) b) {xs : List (Over B X)} (hn : xs.Nodup) (hx : ∀ x, x ∈ xs) :
    Setup F pt inv xs (bs.map (emb K B)) := by
  refine ⟨hu, hd, hn, hx, fun x => ⟨fun b => B.un (fun k => choose (hb (x k)) (b B.i0)) * (B.un (unit B.i0))⁻¹, funext fun k => ?_⟩⟩
  have nz : B.un (unit B.i0) ≠ 0 := fun e => by
    have := congrFun (B.inj _ _ (e.trans (un_zero B).symm)) B.i0
    simp only [unit, if_true] at this; grind
  rw [show ∀ f : Over B X → Over B X, msum F (bs.map (emb K B)) f = msum F bs fun b => f (emb K B b) from fun _ => List.foldr_map, msum_at]
  refine (choose_spec (hb (x k))).trans (msum_congr fun b _ => ?_)
  have e : ∀ w : I → K, B.c (B.un w * (B.un (unit B.i0))⁻¹) k B.i0 = w k := fun w =>
    congrFun (B.inj (B.c (B.un w * (B.un (unit B.i0))⁻¹) · B.i0) w (by rw [col]; grind)) k
  refine Eq.symm ((msum_one nodup_univ (mem_univ B.i0) fun j n => ?_).trans ?_)
  · simp only [emb, n, if_false]; exact Lss.smul_zero _
  · simp only [emb, if_true, e]
/-- Coordinates over K give coordinates over F. -/
theorem coords_over {co : List (O → K)} (h : Coords K co fun _ => True) :
    Coords F (co.map fun c (y : Over B O) => B.un fun k => c (y k)) fun _ => True := by
  refine ⟨fun c hc a b r => ?_, fun a b _ _ e => funext fun k => h.sep _ _ trivial trivial fun c hc =>
    congrFun (B.inj _ _ (e _ (List.mem_map.2 ⟨c, hc, rfl⟩))) k⟩
  obtain ⟨c, m, rfl⟩ := List.mem_map.1 hc
  have z : c 0 = 0 := by have := h.lin c m 0 0 1; rw [Mod.one_smul, Key.add_zero K] at this; grind
  have s : ∀ (l : List I) (w : I → K) (y : O), c (y + msum K l fun j => smul (w j) (b j)) = c y + ksum l fun j => w j * c (b j) := fun l w => by
    induction l with
    | nil => intro y; show c (y + 0) = c y + 0; rw [Key.add_zero K]; grind
    | cons j l ih => intro y; rw [msum_cons, ← Mod.add_assoc (K := K), ih, h.lin c m, ksum_cons]; grind
  show B.un (fun k => c (a k + msum K (univ I) fun j => smul (B.c r k j) (b j))) = _
  simp only [s]; rw [B.add, B.mul]
end

open Lean.Grind Arith
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type} [Field K]

/-- t² − a t − b has no root in K. -/
class NoRoot (a b : K) : Prop where
  ne : ∀ x : K, x * x - a * x - b ≠ 0
/-- K[t] / (t² − a t − b). -/
@[ext (iff := false)] structure Quad (a b : K) where
  re : K
  im : K
namespace Quad
section
variable {K : Type} [CommRing K] {a b : K}
def mul (x y : Quad a b) : Quad a b := ⟨x.re * y.re + b * (x.im * y.im), x.re * y.im + x.im * y.re + a * (x.im * y.im)⟩
def pow (x : Quad a b) : Nat → Quad a b | 0 => ⟨1, 0⟩ | n + 1 => mul (pow x n) x
instance : CommRing (Quad a b) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  mul := mul
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  natCast := ⟨fun n => ⟨n, 0⟩⟩
  ofNat n := ⟨⟨OfNat.ofNat n, 0⟩⟩
  nsmul := ⟨fun n x => mul ⟨n, 0⟩ x⟩
  npow := ⟨pow⟩
  intCast := ⟨fun n => ⟨n, 0⟩⟩
  zsmul := ⟨fun n x => mul ⟨n, 0⟩ x⟩
  add_zero x := Quad.ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm x y := Quad.ext (Semiring.add_comm _ _) (Semiring.add_comm _ _)
  add_assoc x y z := Quad.ext (Semiring.add_assoc _ _ _) (Semiring.add_assoc _ _ _)
  mul_assoc x y z := by show mul (mul x y) z = mul x (mul y z); ext <;> simp only [mul] <;> grind
  mul_one x := by show mul x ⟨1, 0⟩ = x; ext <;> simp only [mul] <;> grind
  left_distrib x y z := by
    show mul x ⟨y.re + z.re, y.im + z.im⟩ = ⟨(mul x y).re + (mul x z).re, (mul x y).im + (mul x z).im⟩
    ext <;> simp only [mul] <;> grind
  zero_mul x := by show mul ⟨0, 0⟩ x = ⟨0, 0⟩; ext <;> simp only [mul] <;> grind
  mul_comm x y := by show mul x y = mul y x; ext <;> simp only [mul] <;> grind
  one_mul x := by show mul ⟨1, 0⟩ x = x; ext <;> simp only [mul] <;> grind
  mul_zero x := by show mul x ⟨0, 0⟩ = ⟨0, 0⟩; ext <;> simp only [mul] <;> grind
  right_distrib x y z := by
    show mul ⟨x.re + y.re, x.im + y.im⟩ z = ⟨(mul x z).re + (mul y z).re, (mul x z).im + (mul y z).im⟩
    ext <;> simp only [mul] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := Quad.ext (Semiring.ofNat_succ n) (Semiring.add_zero _).symm
  ofNat_eq_natCast n := Quad.ext (Semiring.ofNat_eq_natCast n) rfl
  neg_add_cancel x := Quad.ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg x y := Quad.ext (Ring.sub_eq_add_neg _ _) (Ring.sub_eq_add_neg _ _)
  neg_zsmul i x := by
    show mul ⟨((-i : Int) : K), 0⟩ x = ⟨-(mul ⟨(i : K), 0⟩ x).re, -(mul ⟨(i : K), 0⟩ x).im⟩
    rw [Ring.intCast_neg]; ext <;> simp only [mul] <;> grind
  zsmul_natCast_eq_nsmul n x := by show mul ⟨((n : Int) : K), 0⟩ x = mul ⟨(n : K), 0⟩ x; rw [Ring.intCast_natCast]
  intCast_ofNat n := Quad.ext (Ring.intCast_ofNat n) rfl
  intCast_neg i := Quad.ext (Ring.intCast_neg i) (by show (0 : K) = -0; grind)
end
variable {a b : K}
def norm (x : Quad a b) : K := x.re * x.re + a * (x.re * x.im) - b * (x.im * x.im)
def inv (x : Quad a b) : Quad a b := ⟨(x.re + a * x.im) * (norm x)⁻¹, -x.im * (norm x)⁻¹⟩
theorem norm_ne [h : NoRoot a b] {x : Quad a b} (n : x ≠ 0) : norm x ≠ 0 := fun e => by
  unfold norm at e
  by_cases z : x.im = 0
  · exact n (Quad.ext (by show x.re = 0; grind) z)
  · have := Field.mul_inv_cancel z
    exact h.ne (-x.re * x.im⁻¹) (by generalize x.im⁻¹ = t at this; grind)
theorem mul_inv [NoRoot a b] {x : Quad a b} (n : x ≠ 0) : x * inv x = 1 := by
  have := Field.mul_inv_cancel (norm_ne n)
  show mul x (inv x) = ⟨1, 0⟩
  ext <;> simp only [mul, inv] <;> generalize (norm x)⁻¹ = t at this <;> unfold norm at this <;> grind
theorem inv_zero : inv (0 : Quad a b) = 0 := Quad.ext (by show (0 + a * 0) * _ = (0 : K); grind) (by show -0 * _ = (0 : K); grind)
theorem one_ne : (0 : Quad a b) ≠ 1 := fun e => Field.zero_ne_one (congrArg re e)
theorem inv_inv [NoRoot a b] (x : Quad a b) : inv (inv x) = x := by
  by_cases n : x = 0
  · rw [n, inv_zero, inv_zero]
  · have e := mul_inv n
    have e' := mul_inv (x := inv x) fun z => one_ne (a := a) (b := b) (by rw [z] at e; grind)
    generalize inv (inv x) = u at e'; generalize inv x = t at e e'; grind
def zpow (x : Quad a b) : Int → Quad a b | .ofNat n => pow x n | .negSucc n => inv (pow x (n + 1))
instance [NoRoot a b] : Field (Quad a b) where
  inv := inv
  div x y := x * inv y
  zpow := ⟨zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := one_ne
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    show zpow x (-n) = inv (zpow x n)
    match n with
    | .ofNat 0 =>
      have := mul_inv (a := a) (b := b) (Ne.symm one_ne)
      rw [Semiring.one_mul] at this; exact this.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (inv_inv _).symm
/-- **Every quadratic extension has a basis**: 1 and t. -/
def basis (a b : K) [NoRoot a b] : Basis K (Quad a b) (Fin 2) where
  un v := ⟨v 0, v 1⟩
  c r k j := if k = 0 then (if j = 0 then r.re else b * r.im) else if j = 0 then r.im else r.re + a * r.im
  i0 := 0
  add _ _ := rfl
  inj u v e := funext fun k => match k with | 0 => congrArg re e | 1 => congrArg im e
  mul r v := Quad.ext (by show r.re * v 0 + (b * r.im * v 1 + 0) = r.re * v 0 + b * (r.im * v 1); grind)
    (by show r.im * v 0 + ((r.re + a * r.im) * v 1 + 0) = r.re * v 1 + r.im * v 0 + a * (r.im * v 1); grind)
end Quad

instance : NoRoot (0 : Zp 7) 3 := ⟨fun x => (by decide : ∀ y : Fin 7, (show Zp 7 from y) * (show Zp 7 from y) - 0 * (show Zp 7 from y) - 3 ≠ 0) x⟩
/-- **Ten parties over the field with 7 elements**: distinct nonzero points exist in the field with 49 elements. -/
theorem ten_points : ∃ pt inv : Fin 10 → Quad (0 : Zp 7) 3, (∀ i, inv i * pt i = 1) ∧ ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1 := by
  let pt : Fin 10 → Quad (0 : Zp 7) 3 := fun i => ⟨(⟨i % 5, by omega⟩ : Fin 7), (⟨i / 5 + 1, by omega⟩ : Fin 7)⟩
  have nz : ∀ i, pt i ≠ 0 := fun i e => by have := congrArg (fun x => x.im.val) e; exact absurd this (Nat.succ_ne_zero _)
  refine ⟨pt, fun i => (pt i)⁻¹, fun i => Field.inv_mul_cancel (nz i), fun i j n => ⟨(pt i - pt j)⁻¹, Field.inv_mul_cancel fun e => n ?_⟩⟩
  have e : pt i = pt j := by grind
  have h1 : i.val % 5 = j.val % 5 := congrArg (fun x => x.re.val) e
  have h2 : i.val / 5 + 1 = j.val / 5 + 1 := congrArg (fun x => x.im.val) e
  omega
/-- **The premises of ext_cma hold together** for ten parties, finite values with a spanning list and coordinates over the field with 7
elements. -/
theorem ext_premises {X O : Type} [Mod (Zp 7) X] [Mod (Zp 7) O] [FinT X] {bs : List X}
    (hb : ∀ x : X, ∃ κ : X → Zp 7, x = Lss.msum (Zp 7) bs fun b => Mod.smul (κ b) b) {co : List (O → Zp 7)}
    (hc : Eng.Coords (Zp 7) co fun _ => True) : let B := Quad.basis (0 : Zp 7) 3
    (∃ (pt inv : Fin 10 → Quad (0 : Zp 7) 3) (xs bs : List (Over B X)), Eng.Setup _ pt inv xs bs) ∧
      ∃ co : List (Over B O → Quad (0 : Zp 7) 3), Eng.Coords _ co fun _ => True :=
  let ⟨pt, inv, hu, hd⟩ := ten_points
  ⟨⟨pt, inv, univ (Fin 2 → X), _, setup_over _ hu hd hb (nodup_univ (α := Fin 2 → X)) fun x => mem_univ (α := Fin 2 → X) x⟩, _, coords_over _ hc⟩

end Frm.Ad.Ext
