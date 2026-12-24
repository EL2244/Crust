import Frm.UovInst
import Frm.ArrInst
namespace Frm
open Skel Classical Lean.Grind Frm.Std Frm.Key Arith
set_option linter.unusedSectionVars false

namespace Oil
section
variable {K Key Pk Sa Vn U V J In : Type} [CommRing K] [Mod K U] [Mod K V] [FinT Vn] [FinT U] [FinT J] [Mod K Sa] [Mod K Key]
  {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok)
include h
/-- In each valid configuration with depth two and without conditional release, the parties realize the signer. -/
theorem oil_pick {a : Arr.Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : Arr.World a) (n : Nat)
    (hd : a.cls.depthOne = false) {col} (hc : S.Inv col) (E : Arr.Env a K (MX Sa (J → V) V Key) (Sa × V)) {uY : List (J → K)}
    (hY : uY ≠ []) :
    Arr.Gives a hf w E ((S.mayo col).prog K) uY
      (stdSrc (S.alg (Fin a.N) In).gen (S.alg (Fin a.N) In).pub ((S.mayo col).slot K) Sum.inr n) 0
      (simStd ((S.mayo col).prog K) (Arr.target a w) Sum.inr some n (Mayo.sim K)) ((S.alg (Fin a.N) In).res (Arr.target a w) true uY) :=
  Arr.gives hv ⟨ho.symm, fun h => absurd (hd.symm.trans h) nofun, (S.mayo col).prog_lin K (mayo_ok h col), rfl⟩
    (oil_realizes h hc (Arr.target a w) n hY)
end

variable {K Sa : Type} [CommRing K] [FinT K] [Mod K Sa] {v o m κ : Nat}

/-- The system of oil and vinegar has the rows xᵀ((P⁽¹⁾ + P⁽¹⁾ᵀ) O + P⁽²⁾). -/
theorem uov_A (gen : Dist (UKey K v o m)) (salt : Dist Sa) (k x y j) : (uov gen salt).A k ((uov gen salt).vin x) y j =
    bil (fun i a => (sum (Fin v) fun l => (k.2.1 j i l + k.2.1 j l i) * k.1 l a) + k.2.2 j i a) x y := by
  let w : Fin v → K := fun i => sum (Fin o) fun a => k.1 i a * y a
  have e1 : bil (k.2.1 j) x w = bil (fun i a => sum (Fin v) fun l => k.2.1 j i l * k.1 l a) x y := (bil_sum_r ..).trans (by
    unfold bil sum
    rw [lsum_swap (univ (Fin v)) (univ (Fin o))]
    refine lsum_congr fun a _ => (lsum_mul ..).trans (lsum_congr fun i _ => ?_)
    rw [show ∀ s, x i * s * y a = x i * y a * s by grind, lsum_mul, lsum_mul]
    exact lsum_congr fun l _ => by grind)
  have e2 : bil (k.2.1 j) w x = bil (fun i a => sum (Fin v) fun l => k.2.1 j l i * k.1 l a) x y := (bil_sum_l ..).trans (by
    unfold bil sum
    rw [lsum_swap (univ (Fin v)) (univ (Fin o))]
    refine lsum_congr fun a _ => ?_
    rw [lsum_swap, lsum_mul]
    refine lsum_congr fun i _ => ?_
    rw [show ∀ s, x i * s * y a = x i * y a * s by grind, lsum_mul, lsum_mul]
    exact lsum_congr fun l _ => by grind)
  have e3 : bil (fun i a => (sum (Fin v) fun l => (k.2.1 j i l + k.2.1 j l i) * k.1 l a) + k.2.2 j i a) x y =
      bil (fun i a => sum (Fin v) fun l => k.2.1 j i l * k.1 l a) x y + 1 *
        (bil (fun i a => sum (Fin v) fun l => k.2.1 j l i * k.1 l a) x y + 1 * bil (k.2.2 j) x y) := by
    refine Eq.trans ?_ (congrArg (_ + 1 * ·) (lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => rfl))
    refine lsum_lc _ 1 fun a => lsum_lc _ 1 fun b => ?_
    dsimp only
    rw [show sum (Fin v) (fun l => (k.2.1 j a l + k.2.1 j l a) * k.1 l b) = sum (Fin v) (fun l => k.2.1 j a l * k.1 l b) +
      1 * sum (Fin v) fun l => k.2.1 j l a * k.1 l b from lsum_lc _ 1 fun l => by grind]
    grind
  have z : (fun a => (0 : K) + y a) = y := funext fun a => by grind
  have a1 := bil_l (k.2.1 j) (z := fun i => x i + w i) (x := x) (x' := w) 1 (fun i => by grind) fun i => x i + w i
  have a2 := fun u => bil_r (k.2.1 j) u (z := fun i => x i + w i) (y := x) (y' := w) 1 fun i => by grind
  have a3 := bil_l (k.2.2 j) (z := fun i => x i + w i) (x := x) (x' := w) 1 (fun i => by grind) y
  show bil (k.2.1 j) (fun i => x i + w i) (fun i => x i + w i) + bil (k.2.2 j) (fun i => x i + w i) (fun a => 0 + y a) +
      bil _ (fun a => 0 + y a) (fun a => 0 + y a) - (bil (k.2.1 j) x x + bil (k.2.2 j) x (fun _ => 0) + bil _ (fun _ => 0) fun _ => 0) -
      (bil (k.2.1 j) w w + bil (k.2.2 j) w y + bil _ y y) = _
  rw [z, a1, a2, a2, a3, bil_zero_r, bil_zero_r, e3, ← e1, ← e2]; grind

theorem lsum_one {I : Type} [FinT I] (a : I) {f : I → K} (h : ∀ b, b ≠ a → f b = 0) : sum I f = f a :=
  lsum_single nodup_univ (mem_univ a) fun b _ => h b
/-- A key with the oil space O: equation j is x₀ y_a if c j a holds. -/
noncomputable def key (O : Mat K (v + 1) o) (c : Fin m → Fin o → Prop) : UKey K (v + 1) o m :=
  (O, fun _ _ _ => 0, fun j i a => if i = 0 ∧ c j a then 1 else 0)
theorem key_A (gen salt O) (c : Fin m → Fin o → Prop) (x : Fin (v + 1) → K) (y j) :
    (uov (Sa := Sa) gen salt).A (key O c) ((uov gen salt).vin x) y j = x 0 * sum (Fin o) fun a => if c j a then y a else 0 := by
  rw [uov_A]
  have z : ∀ i a, (sum (Fin (v + 1)) fun l => ((key O c).2.1 j i l + (key O c).2.1 j l i) * (key O c).1 l a) = 0 :=
    fun i a => lsum_eq_zero fun l _ => show ((0 : K) + 0) * _ = 0 by grind
  simp only [z]
  refine (lsum_one 0 fun i n => lsum_eq_zero fun a _ => ?_).trans ((Arith.lsum_congr fun a _ => ?_).trans (lsum_mul ..).symm)
  · simp only [key, n, false_and, if_false]; grind
  · simp only [key, true_and]; split <;> grind
/-- **Witness for UOV**: every oil space belongs to a key with vinegar values of full rank. -/
theorem uov_full (gen salt) (O : Mat K (v + 1) m) :
    (uov (Sa := Sa) gen salt).Full (key O fun j a => a = j) ((uov gen salt).vin fun _ => 1) := fun t =>
  ⟨t, funext fun j => by rw [key_A, lsum_one j fun a n => by simp only [n, if_false]]; simp only [if_true]; grind⟩

/-- The system of the whipped map. -/
theorem whip_A {Key Pk Vn U V J : Type} [Mod K U] [Mod K V] [FinT J] {S : Oil K Key Pk Sa Vn U V J} (h : S.Ok) (E k)
    (x : Fin κ → V) (y j) : (S.whip κ E).A k x y j = sum (Fin κ) fun a => sum (Fin κ) fun b => sum J fun l => E a b j l *
      if a = b then S.A k (x a) (y a) l else if a < b then S.A k (x a) (y b) l + S.A k (x b) (y a) l else 0 := by
  have sub : ∀ {I : Type} [FinT I] (f g u : I → K), sum I f - sum I g - sum I u = sum I fun i => f i - g i - u i := fun f g u => by
    have := lsum_lc (univ _) (f := fun i => f i - g i) (g := u) (-1) (h := fun i => f i - g i - u i) fun i => by grind
    have := lsum_lc (univ _) (f := f) (g := g) (-1) (h := fun i => f i - g i) fun i => by grind
    unfold sum; grind
  simp only [A, polar, whip, sub]
  refine lsum_congr fun a _ => lsum_congr fun b _ => lsum_congr fun l _ => ?_
  have add : ∀ p a b c, polar (S.P p) a (b + c) l = polar (S.P p) a b l + polar (S.P p) a c l := fun p a b c => by
    have := h.quad p a b c 1 l; rw [Mod.one_smul] at this; grind
  have addl : ∀ p a b c, polar (S.P p) (a + b) c l = polar (S.P p) a c l + polar (S.P p) b c l := fun p a b c => by
    rw [polar_comm, add, polar_comm _ c a, polar_comm _ c b]
  have e := add (S.pub k) (x a + S.oil k (y a)) (x b) (S.oil k (y b))
  rw [addl _ _ _ (x b), addl _ _ _ (S.oil k (y b)), polar_comm _ (S.oil k (y a)) (x b)] at e
  simp only [polar] at e
  show _ * (if a = b then S.P _ (x a + S.oil k (y a)) l else if a < b then S.P _ (x a + S.oil k (y a) + (x b + S.oil k (y b))) l -
    S.P _ (x a + S.oil k (y a)) l - S.P _ (x b + S.oil k (y b)) l else 0) - _ - _ = _
  grind
/-- **Witness for MAYO**: one oil variable and m + 2 equations. No vinegar values give full rank for the map itself, and some do for
the whipped map on m + 2 copies, if the first columns of the matrices E_0b are the unit vectors, as for powers of a companion matrix. -/
theorem whip_full (h01 : (0 : K) ≠ 1) (gen salt) (O : Mat K (v + 1) 1) (E : Fin (m + 2) → Fin (m + 2) → Mat K (m + 2) (m + 2))
    (hE : ∀ b j, E 0 b j 0 = if j = b.rev then 1 else 0) : let S := uov (Sa := Sa) gen salt; let k := key O fun j _ => j = 0
    (∀ x, ¬ S.Full k (S.vin x)) ∧ ∃ x, (S.whip (m + 2) E).Full k ((S.whip (m + 2) E).vin x) := by
  intro S k
  have a : ∀ x y j, S.A k (S.vin x) y j = if j = 0 then x 0 * y 0 else 0 := fun x y j => by
    rw [key_A, lsum_one 0 fun b n => absurd (Subsingleton.elim b 0) n]; split <;> grind
  refine ⟨fun x f => ?_, fun c _ => if c = 0 then 1 else 0, fun t => ⟨fun b _ => t b.rev, funext fun j => ?_⟩⟩
  · obtain ⟨y, e⟩ := f fun _ => 1
    have := congrFun e 1
    rw [a, if_neg (by simp)] at this; exact h01 this
  · rw [whip_A (uov_ok gen salt)]
    simp only [whip, a]
    refine (lsum_one 0 fun c n => lsum_eq_zero fun b _ => lsum_eq_zero fun l _ => ?_).trans
      ((lsum_one j.rev fun b n => ?_).trans ?_)
    · have : c < b → b ≠ 0 := fun h e => by subst e; exact absurd h (Fin.not_lt_zero _)
      grind
    · refine (lsum_one 0 fun l n => by grind).trans ?_
      rw [hE, if_neg fun e => n (by rw [e, Fin.rev_rev])]; grind
    · refine (lsum_one 0 fun l n => by grind).trans ?_
      have : 0 ≠ j.rev → 0 < j.rev := fun n => Fin.pos_iff_ne_zero.2 n.symm
      rw [hE, Fin.rev_rev, if_pos rfl]; grind
end Oil
end Frm
