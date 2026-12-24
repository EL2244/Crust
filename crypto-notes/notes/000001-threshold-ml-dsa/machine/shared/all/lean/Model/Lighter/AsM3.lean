import Model.Lighter.AsM1
import Model.Lighter.AsM2
/-! The mass of a weighted density under the mean over patterns. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500
variable {R : Row} {ν : Sh} {p : Nat → ℝ} {A A' : Acc} {N : Nat} {v : Vs} {b : Pat}
namespace M
def pickA (A : Acc) (r : Nat → Nat × Nat → XI → ℝ) (a : Nat) (v : Nat × Nat) (x : XI) : Option Bool → ℝ
  | some j => A a j v x
  | none => r a v x
noncomputable def fac (R : Row) (N : Nat) (ν : Sh) (p : Nat → ℝ) (A : Acc) (r : Nat → Nat × Nat → XI → ℝ) (a : Nat) (v : Nat × Nat)
    (y : XR) (x : XI) : Option Bool → ℝ
  | some j => A a j v x / wt p v (some j) * R.Kb N a y (R.ctr (ν j) x)
  | none => r a v x / wt p v none
theorem Lw_eq (w : XI → ℝ) (r : Nat → Nat × Nat → XI → ℝ) (y : XR) :
    Lw R N ν p w A r v b y = R.Ex fun x => w x * prodTo 32 fun a => fac R N ν p A r a (v a) y x (b a) := by
  unfold Lw; congr 1
theorem Lre_eq (y : XR) : R.Lre N ν p A v b y = R.Ex fun x => prodTo 32 fun a => fac R N ν p A (rej A) a (v a) y x (b a) := by
  unfold Row.Lre; congr 1
def NN (A : Acc) (r : Nat → Nat × Nat → XI → ℝ) : Prop := ∀ a v x o, 0 ≤ pickA A r a v x o
variable (h1 : R.p1.Ok R.L) (h2 : R.p2.Ok R.L) (hp : PR p) {r r' : Nat → Nat × Nat → XI → ℝ}
include h1 h2 hp
theorem fac_le {a : Nat} {u : Nat × Nat} (hu : In2 u) (y : XR) (x : XI) (o : Option Bool) (h0 : 0 ≤ pickA A r a u x o)
    (h : pickA A r a u x o ≤ pickA A' r' a u x o) :
    0 ≤ fac R N ν p A r a u y x o ∧ fac R N ν p A r a u y x o ≤ fac R N ν p A' r' a u y x o := by
  have w := Noise.inv_nonneg' (Std.le_of_lt (wt_pos hp hu o))
  cases o with
  | none =>
    simp only [fac, Field.div_eq_mul_inv]
    exact ⟨mul_nonneg' h0 w, mul_le_right w h⟩
  | some j =>
    have k := Std.le_of_lt (Kb_pos2 h1 h2 N a y (R.ctr (ν j) x))
    simp only [fac, Field.div_eq_mul_inv]
    exact ⟨mul_nonneg' (mul_nonneg' h0 w) k, mul_le_right k (mul_le_right w h)⟩
theorem Lw_nn {w : XI → ℝ} (hw : ∀ x, 0 ≤ w x) (hA : NN A r) (hv : InV v) (y : XR) : 0 ≤ Lw R N ν p w A r v b y := by
  rw [Lw_eq]
  exact (Pos.of_mean (mean_Ex R)).nonneg (fun x => mul_nonneg' (hw x) (prodTo_nonneg (fun a ha =>
    (fac_le h1 h2 hp (hv a ha) y x (b a) (hA _ _ _ _) (Std.le_refl _)).1)))
theorem wt_cancel (hv : InV v) (y : XR) (x : XI) :
    prodTo 32 (fun a => wt p (v a) (b a)) * prodTo 32 (fun a => fac R N ν p A r a (v a) y x (b a))
      = prodTo 32 (fun a => pickA A r a (v a) x (b a)) * KK R N b y (R.ctr (sel2 R ν b) x) := by
  unfold KK
  rw [← prodTo_mul, ← prodTo_mul]
  apply prodTo_congr; intro a ha
  have w := wt_pos hp (hv a ha) (b a)
  have m := Field.mul_inv_cancel (a := wt p (v a) (b a)) (by grind)
  cases hb : b a with
  | none =>
    rw [hb] at m
    simp only [fac, pickA, Option.isSome, Bool.false_eq_true, if_false, Field.div_eq_mul_inv]
    generalize wt p (v a) none = u at *
    calc u * (r a (v a) x * u⁻¹) = r a (v a) x * (u * u⁻¹) := by grind
      _ = _ := by rw [m]
  | some j =>
    rw [hb] at m
    simp only [fac, pickA, Option.isSome, if_true, Field.div_eq_mul_inv]
    rw [Kb_sel2 h1 h2 N ν hb]
    generalize wt p (v a) (some j) = u at *
    generalize R.Kb N a y _ = κ
    calc u * (A a j (v a) x * u⁻¹ * κ) = A a j (v a) x * κ * (u * u⁻¹) := by grind
      _ = _ := by rw [m, Semiring.mul_one]
theorem mass_one {w G : XI → ℝ} {c : ℝ} (hw : ∀ x, 0 ≤ w x) (hA : NN A r) (hv : InV v)
    (hG : ∀ x y, Bdd R.p1.n (R.p1.n * R.p1.zb) x → Bdd R.p2.n (R.p2.n * R.p2.zb) y →
      R.EA N (fun k => G k * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y))) ≤ c) :
    prodTo 32 (fun a => wt p (v a) (b a)) * R.EA N (fun k => G k * Lw R N ν p w A r v b (R.pt N k))
      ≤ R.Ex (fun x => c * w x * prodTo 32 fun a => pickA A r a (v a) x (b a)) := by
  have hE := (mean_EA2 R N).toLinExp
  have e1 : prodTo 32 (fun a => wt p (v a) (b a)) * R.EA N (fun k => G k * Lw R N ν p w A r v b (R.pt N k))
      = R.EA N (fun k => R.Ex (fun x => w x * prodTo 32 (fun a => pickA A r a (v a) x (b a))
        * (G k * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) x)))) := by
    rw [← hE.smul]; congr 1; funext k
    rw [Lw_eq, ← Semiring.mul_assoc, ← (mean_Ex R).smul]; congr 1; funext x
    have := wt_cancel (N := N) (ν := ν) (A := A) (r := r) (b := b) h1 h2 hp hv (R.pt N k) x
    generalize prodTo 32 (fun a => wt p (v a) (b a)) = W at *
    generalize prodTo 32 (fun a => fac R N ν p A r a (v a) (R.pt N k) x (b a)) = X at *
    generalize prodTo 32 (fun a => pickA A r a (v a) x (b a)) = Y at *
    generalize KK R N b (R.pt N k) (R.ctr (sel2 R ν b) x) = Z at *
    calc W * G k * (w x * X) = w x * G k * (W * X) := by grind
      _ = w x * Y * (G k * Z) := by rw [this]; grind
  rw [e1, ← comm_Ex R _ _ hE]
  apply Ex_monoB h1 h2; intro x y hx hy
  rw [hE.smul]
  have y0 : 0 ≤ prodTo 32 (fun a => pickA A r a (v a) (x, y) (b a)) := prodTo_nonneg (fun a _ => hA _ _ _ _)
  have := mul_le_left (mul_nonneg' (hw (x, y)) y0) (hG x y hx hy)
  generalize prodTo 32 (fun a => pickA A r a (v a) (x, y) (b a)) = Y at *
  generalize R.EA N _ = Z at *
  grind
theorem mass_gen {w : XI → ℝ} {B : Nat → XI → ℝ} {G : Pat → XI → ℝ} {c : ℝ} (hw : ∀ x, 0 ≤ w x) (hA : NN A r) (hc : 0 ≤ c)
    (hB : ∀ a x, a < 32 → avg2 (fun u => sum3 (pickA A r a u x)) ≤ B a x)
    (hG : ∀ b, (∀ a, 32 ≤ a → b a = none) → ∀ x y, Bdd R.p1.n (R.p1.n * R.p1.zb) x → Bdd R.p2.n (R.p2.n * R.p2.zb) y →
      R.EA N (fun k => G b k * KK R N b (R.pt N k) (R.ctr (sel2 R ν b) (x, y))) ≤ c) :
    Epat p (fun v b => R.EA N fun k => G b k * Lw R N ν p w A r v b (R.pt N k)) ≤ c * R.Ex fun x => w x * prodTo 32 fun a => B a x := by
  have s1 : Epat p (fun v b => R.EA N fun k => G b k * Lw R N ν p w A r v b (R.pt N k))
      ≤ vecE avg2 (0, 0) 32 (fun v => vecE sum3 none 32 fun b =>
        R.Ex fun x => c * w x * prodTo 32 fun a => pickA A r a (v a) x (b a)) := by
    unfold Epat
    exact V_mono (fun v hv _ => B_mono (fun b hb => mass_one h1 h2 hp hw hA hv (hG b hb)))
  have e : ∀ v : Vs, vecE sum3 none 32 (fun b => R.Ex fun x => c * w x * prodTo 32 fun a => pickA A r a (v a) x (b a))
      = R.Ex fun x => c * w x * prodTo 32 fun a => sum3 (pickA A r a (v a) x) := fun v => by
    rw [← comm_Ex R _ _ linB]
    congr 1; funext x
    rw [linB.smul, vecE_prod lin_sum3 none 32 (fun a o => pickA A r a (v a) x o)]
  rw [funext e, ← comm_Ex R _ _ linV] at s1
  refine Std.le_trans s1 ?_
  rw [← (mean_Ex R).smul]
  apply (mean_Ex R).mono; intro x
  rw [linV.smul, vecE_prod lin_avg2 (0, 0) 32 (fun a u => sum3 (pickA A r a u x))]
  have q : prodTo 32 (fun a => avg2 fun u => sum3 (pickA A r a u x)) ≤ prodTo 32 (fun a => B a x) := by
    refine prodTo_le (fun a _ => ?_) (fun a ha => hB a x ha)
    have := avg2_mono (fun _ => 0) (fun u => sum3 (pickA A r a u x)) (fun u _ => by
      have := hA a u x none; have := hA a u x (some false); have := hA a u x (some true)
      unfold sum3; grind)
    rwa [avg2_const] at this
  have := mul_le_left (mul_nonneg' hc (hw x)) q
  rwa [Semiring.mul_assoc c (w x) (prodTo 32 fun a => B a x)] at this
end M
end Lighter.As
