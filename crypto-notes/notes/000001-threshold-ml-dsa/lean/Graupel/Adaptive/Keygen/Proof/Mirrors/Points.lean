import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Deals
import Graupel.Keygen.Whole.Proof.Mirrors.Points
import Graupel.Keygen.Whole.Proof.Same
/-! # The points of the real party and of its stand-in

For a set C of fewer than T parties, a real point is the point of the stand-in, plus a share of the dealer in the form on
which each list is 0, plus a value that vanishes on C, adds nothing to a share and adds nothing to a list. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Mirror
open Classical Finset Function Common Polynomial
open Graupel.Keygen.Whole (Point View Public Lead Same follows through)
open Graupel.Keygen.Whole.Dealing
open Graupel.Keygen.Whole.Mirror (list_add primeQ_dvd)
open Graupel.Keygen.Checks (primeQ)
open Graupel.Reshare (basis point)
open Tamper (away)
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {T N : ℕ} {h : Party} {P : Public}

/-! ## Interpolation -/
theorem through_add (c c' : Point) (s s' : Party → Point) (i : Party) :
    through T N h (c + c') (fun j => s j + s' j) i = through T N h c s i + through T N h c' s' i := by
  unfold Keygen.Whole.through
  dsimp only
  rw [← sum_add_distrib]
  exact sum_congr rfl fun o _ => by cases o <;> exact smul_add ..
theorem through_sum {κ : Type} (S : Finset κ) (c : κ → Point) (s : κ → Party → Point) (i : Party) :
    through T N h (∑ k ∈ S, c k) (fun j => ∑ k ∈ S, s k j) i = ∑ k ∈ S, through T N h (c k) (s k) i := by
  unfold Keygen.Whole.through
  dsimp only
  rw [sum_comm]
  exact sum_congr rfl fun o _ => by cases o <;> exact smul_sum
/-- A polynomial of degree below T times a point passes through its own values. -/
theorem through_eval (fit : Fit T N h) (p : ZQ[X]) (low : p.natDegree < T) (c : Point) (i : Party) :
    through T N h (p.eval 0 • c) (fun j => p.eval (point j) • c) i = p.eval (point i) • c := by
  have := card_follows fit.2.1 fit.2.2.1 (fit.2.2.2.trans_le fit.2.1)
  refine (split (w := 0) nodes_apart _ p (by rw [card_insertNone]; omega) _ c ?_).trans (by simp)
  rintro (_ | j) <;> simp

/-! ## The form on which each list is 0 -/
variable (P) in
def unlistedMap : RQ →ₗ[ZQ] Point where
  toFun := unlisted P
  map_add' a b := Prod.ext (map_add coefficients a b) (funext fun l => funext fun c => by
    simp only [unlisted, map_add, Pi.add_apply, Prod.snd_add, mul_add, sum_add_distrib, neg_add])
  map_smul' a b := Prod.ext (map_smul coefficients a b) (funext fun l => funext fun c => by
    simp only [unlisted, map_smul, Pi.smul_apply, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_neg, mul_sum, mul_left_comm])
theorem list_unlisted {v : View} (hv : v.weights = P.weights) (y : RQ) : v.list (unlisted P y) = 0 := by
  funext l c
  have e (z : ZQ) : (z.val : ZMod (primeQ l)) = ZMod.castHom (primeQ_dvd l) (ZMod (primeQ l)) z := by
    rw [ZMod.castHom_apply, ZMod.natCast_val]
  simp only [View.list, unlisted, hv, e, map_neg, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val, add_neg_cancel, Pi.zero_apply]
theorem list_plus (v : View) (x y : Point) : v.list (x + y) = v.list x + v.list y := by
  funext l c
  have := list_add v 1 x y l c
  rw [one_smul] at this
  have one : ((1 : ZQ).val : ZMod (primeQ l)) = 1 := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := primeQ_dvd l), map_one]
  rw [this, one, one_mul]; rfl
theorem list_smul {v : View} {x : Point} (e : v.list x = 0) (a : ZQ) : v.list (a • x) = 0 := by
  funext l c
  have zero : v.list 0 l c = 0 := by simp [View.list]
  have := list_add v a x 0 l c
  rwa [add_zero, zero, e, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero] at this
/-- The shares of the dealer lie on a polynomial of degree below T. -/
theorem through_shares (fit : Fit T N h) {ok : Coefficients} {x : Party → RQ} (hx : x ∈ (sharing T ok).support) (i : Party) :
    through T N h (unlisted P (ringElement ok)) (fun j => unlisted P (x j)) i = unlisted P (x i) := by
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
  have e (j : Party) : unlisted P (ringElement ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k) =
      (1 : ZQ[X]).eval (point j) • unlisted P (ringElement ok) +
        ∑ k : Fin (T - 1), (X ^ (k.val + 1) : ZQ[X]).eval (point j) • unlisted P (a k) := by
    have := map_add (unlistedMap P) (ringElement ok) (∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k)
    simp only [map_sum, map_smul] at this
    simp only [eval_one, one_smul, eval_pow, eval_X]
    exact this
  have e0 : unlisted P (ringElement ok) = (1 : ZQ[X]).eval 0 • unlisted P (ringElement ok) +
      ∑ k : Fin (T - 1), (X ^ (k.val + 1) : ZQ[X]).eval 0 • unlisted P (a k) := by simp
  have two := fit.1
  simp only [e]
  refine (congrArg (through T N h · _ i) e0).trans ?_
  rw [through_add, through_sum, through_eval fit _ (by rw [natDegree_one]; omega)]
  exact congrArg _ (sum_congr rfl fun k _ => through_eval fit _ ((natDegree_X_pow_le _).trans_lt (by omega)) _ _)

theorem coefficients_element (v : Vec 60 ZQ) : coefficients (coefficientElement v) = v := by
  rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]

/-! ## The difference of the points -/
/-- The values D and D' that the two parties deal, the parts φ that the dealer holds, and the parts ε that vanish on C. -/
structure Shift (T N : ℕ) (h : Party) (P : Public) (C : Finset Party) (D D' : Point) (φ ε : Party → Point) : Prop where
  deals : ∀ i, through T N h (D - D') (fun j => φ j + ε j) i = φ i + ε i
  fallen : ∀ c ∈ C, ε c = 0
  shares : ∀ j, (ε j).1 = 0
  lists : ∀ v : View, v.weights = P.weights → ∀ j, v.list (φ j + ε j) = 0
/-- The value at 0 of the part that vanishes on C. -/
def gap (P : Public) (L L' : Lead) (ok : Coefficients) : Point := L.draw.dealt - L'.draw.dealt - unlisted P (ringElement ok)
variable {L L' : Lead} {ok : Coefficients} {C : Finset Party}
theorem shift (fit : Fit T N h) (hS : Same P L L') (hk : ∀ k, L.value (.ok k) = L'.value (.ok k) + ok k) (few : #C < T)
    {x : Party → RQ} (hx : x ∈ (sharing T ok).support) :
    Shift T N h P C L.draw.dealt L'.draw.dealt (unlisted P ∘ x) fun j => away C j • gap P L L' ok := by
  have hU := Keygen.Whole.sameUploads P L L' hS
  refine ⟨fun i => ?_, fun c hc => by rw [away_mem hc, zero_smul], fun j => ?_, fun v hv j => ?_⟩
  · have e : L.draw.dealt - L'.draw.dealt = unlisted P (ringElement ok) + (vanishing C).eval 0 • gap P L L' ok := by
      rw [eval_origin, one_smul, gap, add_sub_cancel]
    simp only [← eval_point, comp_apply]
    rw [e, through_add, through_shares fit hx, through_eval fit _ ((degree_le C).trans_lt few)]
  · have : (gap P L L' ok).1 = 0 := by
      have c : coefficients (ringElement ok) = fun k => (ok k : ZQ) := by
        rw [← ofCoefficients_cast, ← coefficientElement_eq]
        exact coefficients_element _
      funext k
      have := congrFun hU.2.2.1 (.ok k)
      rw [Pi.sub_apply, Pi.sub_apply, hk] at this
      show ((L.draw.mask (.ok k) : ℤ) : ZQ) - (L'.draw.mask (.ok k) : ℤ) - coefficients (ringElement ok) k = 0
      rw [c, show L.draw.mask (.ok k) = L'.draw.mask (.ok k) + ok k by omega, Int.cast_add]
      ring
    rw [Prod.smul_fst, this, smul_zero]
  · have same : v.list L.draw.dealt = v.list L'.draw.dealt := by
      funext l c; unfold View.list; rw [hv]; exact hU.2.2.2 l c
    have zero : v.list (gap P L L' ok) = 0 := by
      have a := list_plus v (gap P L L' ok) (unlisted P (ringElement ok))
      have b := list_plus v (gap P L L' ok + unlisted P (ringElement ok)) L'.draw.dealt
      rw [a, list_unlisted hv, add_zero, gap, sub_add_cancel, sub_add_cancel, same] at b
      exact right_eq_add.1 b
    rw [list_plus, comp_apply, list_unlisted hv, list_smul zero, add_zero]
variable {D D' : Point} {φ ε : Party → Point} (hs : Shift T N h P C D D' φ ε)
include hs
/-- The dealing keeps the difference, if the parties that have fallen lie in C. -/
theorem Shift.dealt {B : Finset Party} (sub : B ⊆ C) (n y : Party → Point) :
    through T N h D (fun j => if j ∈ B then n j - 0 else y j + (φ j + ε j)) =
      fun i => through T N h D' (fun j => if j ∈ B then n j - φ j else y j) i + (φ i + ε i) := by
  funext i
  rw [← hs.deals i, ← through_add, add_sub_cancel]
  refine congrArg (through T N h D · i) (funext fun j => ?_)
  split_ifs with m
  · rw [hs.fallen j (sub m), add_zero, sub_zero, sub_add_cancel]
  · rfl
end Graupel.Adaptive.Keygen.Mirror
