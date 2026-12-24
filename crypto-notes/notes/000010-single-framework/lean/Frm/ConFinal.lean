import Frm.ConRevKo
import Frm.ConShamir
namespace Frm.Con
open Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY}

/-- Lagrange weights at 0 for polynomials of degree at most d. -/
def Weights (pt : Pt → K) (d : Nat) (W : List Pt) (w : Pt → K) : Prop :=
  ksum W w = 1 ∧ ∀ j, j < d → ksum W (fun i => w i * pt i ^ (j + 1)) = 0
/-- The same equations for the action on X. -/
def WeightsOn (X : Type) [Mod K X] (pt : Pt → K) (d : Nat) (W : List Pt) (w : Pt → K) : Prop :=
  (∀ x : X, smul (ksum W w) x = x) ∧ ∀ j, j < d → ∀ x : X, smul (ksum W fun i => w i * pt i ^ (j + 1)) x = 0
theorem Weights.on {pt : Pt → K} {d : Nat} {W : List Pt} {w : Pt → K} (h : Weights pt d W w) : WeightsOn X pt d W w :=
  ⟨fun x => by rw [h.1, Mod.one_smul], fun j hj x => by rw [h.2 j hj, Mod.zero_smul]⟩
theorem weightsOn_pol {pt : Pt → K} {d : Nat} {W : List Pt} {w : Pt → K} (h : WeightsOn X pt d W w) (b : Nat → K) {n : Nat}
    (hn : n ≤ d) (x : X) : smul (ksum W fun i => w i * (1 + pol n b (pt i))) x = x := by
  induction n with
  | zero =>
    rw [ksum_congr (g := w) fun i _ => by simp only [pol, ksum, List.range_zero, List.foldr_nil]; grind, h.1]
  | succ n ih =>
    rw [ksum_lc W (fun i => w i * (1 + pol n b (pt i))) (fun i => w i * pt i ^ (n + 1)) _ (b n) fun i _ => by
      simp only [pol, List.range_succ, ksum_app]; simp only [ksum, List.foldr_cons, List.foldr_nil]; grind,
      Mod.add_smul, Mod.mul_smul, ih (Nat.le_of_succ_le hn), h.2 n hn, smul_zero, madd_zero (K := K)]

/-- **Correctness**: if all members are honest, the sum of the responses answers the challenge on the sum of the images. -/
theorem cr_correct (W : List Pt) (k sh : Pt → X) (w : Pt → K) (x : X) (c : K) (h : msum K W (fun i => smul (w i) (sh i)) = x) :
    S.φ (msum K W fun i => k i + smul (c * w i) (sh i)) = msum K W (fun i => S.φ (k i)) + smul c (S.φ x) := by
  have z : S.φ 0 = 0 := by
    have := S.lin 0 0 1; rw [Mod.one_smul, Mod.one_smul, madd_zero (K := K)] at this
    exact add_cancel (K := K) (c := S.φ 0) (by rw [← this, Mod.zero_add (K := K)])
  have add : ∀ a b, S.φ (a + b) = S.φ a + S.φ b := fun a b => by have := S.lin a b 1; rwa [Mod.one_smul, Mod.one_smul] at this
  have sum : ∀ l : List Pt, S.φ (msum K l k) = msum K l fun i => S.φ (k i) := fun l => by
    induction l with
    | nil => exact z
    | cons i l ih => rw [msum_cons, msum_cons, add, ih]
  rw [msum_add, ← sum, ← S.lin, ← h, smul_msum]
  exact congrArg (fun t => S.φ (_ + t)) (msum_congr fun i _ => Mod.mul_smul _ _ _)

end Frm.Con
