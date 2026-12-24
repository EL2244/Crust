import SelfTarget.Deg
import Quantum.Count.Laws
/-! The value of a family of algorithms with k uses of the table has degree 2 k in the table. On one state it is a tree of depth k. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open E2E (Sb)
variable {X Y α σ : Type} {R : Reg X Y} {k e : Nat} {F : Sb → QP R X Y α}

theorem set_own {J γ : Type} [DecidableEq J] (f : J → γ) (j : J) : setAt f j (f j) = f := funext fun i => by
  unfold setAt; split
  · next h => rw [h]
  · rfl
theorem app_perm' (π : R.B → R.B) (v : R.V) : R.app (fun b b' => if b' = π b then 1 else 0) v = fun b => v (π b) :=
  funext fun b => by
    refine Eq.trans (lsum_congr fun c _ => ?_) (lsum_ite_eq R.nodup (R.all (π b)) v)
    beta_goal
    by_cases e : c = π b
    · rw [if_pos e, if_pos e.symm, Rat.one_mul]
    · rw [if_neg e, if_neg fun z => e z.symm, Rat.zero_mul]
theorem perm_M (π : R.B → R.B) : (perm (R := R) π).M = fun _ b b' => if b' = π b then 1 else 0 := by
  unfold perm insOf; split <;> rfl
theorem perm_l {π : R.B → R.B} (hπ : ∀ b, π (π b) = b) : (perm (R := R) π).l = [()] := by
  unfold perm insOf
  rw [dif_pos fun w => by
    rw [lsum_cons, lsum_nil, Rat.add_zero, app_perm']
    exact le_of_eq' (lsum_invol R.nodup R.all π hπ fun b => w b * w b)]
/-- The weight of the payoff g, from the state v, which is not normalised. -/
noncomputable def weight (t : X → Y) (st : Step σ X Y) (T : QP R X Y α) (v : R.V) (s : σ) (g : α × σ → Rat) : Rat :=
  R.nrm v * ((T.born t v).run st s).E g
section
variable (t : X → Y) (st : Step σ X Y) (v : R.V) (s : σ) (g : α × σ → Rat) {β : Type}
theorem weight_ret (x : α) : weight t st (.ret x) v s g = R.nrm v * g (x, s) := by
  simp only [weight, QP.born, Prog.run, Dist.E_pure]
theorem weight_ask (x : X) (f : Y → QP R X Y α) :
    weight t st (.ask x f) v s g = (st s x).E fun r => weight t st (f r.1) v r.2 g := by
  simp only [weight, QP.born, Prog.run, Dist.E_bind, Dist.E_mul_left]
theorem weight_coin (d : Dist β) (f : β → QP R X Y α) :
    weight t st (.coin d f) v s g = d.E fun b => weight t st (f b) v s g := by
  simp only [weight, QP.born, Prog.run, Dist.E_bind, Dist.E_mul_left]
theorem weight_meas (I : Ins R β) (f : β → QP R X Y α) :
    weight t st (.meas I f) v s g = lsum I.l fun o => weight t st (f o) (R.app (I.M o) v) s g := by
  simp only [weight, QP.born, Prog.run, Dist.E_bind, Ins.E_law]
theorem weight_qry (u : Table X Y) (f : QP R X Y α) :
    weight t st (.qry u f) v s g = weight t st f (R.orc (over u t) v) s g := by
  simp only [weight, QP.born, Reg.nrm_orc]
theorem weight_perm {π : R.B → R.B} (hπ : ∀ b, π (π b) = b) (f : QP R X Y α) :
    weight t st (.meas (perm π) fun _ => f) v s g = weight t st f (fun b => v (π b)) s g := by
  rw [weight_meas, perm_l hπ, perm_M, lsum_cons, lsum_nil, Rat.add_zero, app_perm']
end
theorem weight_tree (one : ∀ b b' : R.B, b = b') (h : Uses k F) (t : X → Y) (st : Step σ X Y) {g : α × σ → Sb → Rat}
    (hg : ∀ r, Tree e 1 (g r)) (s : σ) (v : R.V) : Tree (k + e) (R.nrm v) fun sb => weight t st (F sb) v s (g · sb) := by
  induction h generalizing s v with
  | ret x =>
    exact (((hg (x, s)).smul (R.nrm_nonneg v)).more (by omega) (le_of_eq' (Rat.mul_one _))).congr fun _ => weight_ret ..
  | ask x _ ih => exact (Tree.E (st s x) (R.nrm_nonneg v) fun r _ => ih r.1 r.2 v).congr fun _ => weight_ask ..
  | coin d _ ih => exact (Tree.E d (R.nrm_nonneg v) fun b hb => ih b hb s v).congr fun _ => weight_coin ..
  | meas I _ ih =>
    exact ((Tree.lsum I.l fun o _ => ih o s (R.app (I.M o) v)).more (Nat.le_refl _) (I.le v)).congr fun _ => weight_meas ..
  | qry u _ ih =>
    exact ((ih s (R.orc (over u t) v)).more (Nat.le_refl _) (le_of_eq' (R.nrm_orc ..))).congr fun _ => weight_qry ..
  | read c _ ih =>
    exact ((Tree.read c _ fun s' => ih s' s v).more (by omega) Rat.le_refl).congr fun sb => by beta_goal; rw [set_own]
  | call a p hp _ ih =>
    exact ((ih s v).more (by omega) Rat.le_refl).congr fun sb =>
      (weight_perm _ _ _ _ _ (fun b => one ..) _).trans (by rw [show (fun b => v (p (sb (a b)) b)) = v from
        funext fun b => congrArg v (one ..)])
  | same _ l z ih => exact ((ih s v).more (by omega) Rat.le_refl).congr fun sb => congrArg _ ((z sb).1 ..)

theorem uses_tree (one : ∀ b b' : R.B, b = b') (h : Uses k F) (t : X → Y) (st : Step σ X Y) (s : σ) {g : α × σ → Sb → Rat}
    (hg : ∀ r, Tree e 1 (g r)) : Tree (k + e) 1 fun sb => (((F sb).born t R.v0).run st s).E (g · sb) :=
  ((weight_tree one h t st hg s R.v0).more (Nat.le_refl _) (le_of_eq' R.nrm_v0)).congr fun _ => by
    rw [weight, Reg.nrm_v0, Rat.one_mul]
end Threshold.Target
