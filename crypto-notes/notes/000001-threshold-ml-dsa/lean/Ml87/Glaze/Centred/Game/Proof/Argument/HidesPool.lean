import Ml87.Glaze.Game.Proof.Argument.HidesTools
import Ml87.Glaze.Centred.Game.Proof.Argument.Opened
import Ml87.Glaze.Centred.Game.Proof.Argument.Run
-- A copy of `Glaze.Centred.Game.Proof.Argument.HidesPool` at the constants of ML-DSA-87.
/-! # An honest pool: the tests come first, and the secrets of the blocks are drawn given them -/
noncomputable section
namespace Glaze.Game.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (g : (z : Ora₃ Γ) → z.Ans) (k : Book Γ)

theorem coeffs_of_poly {n : ℕ} (a : Fin n → Score) : coeffs n (poly a) = a := funext fun r => by
  simp only [coeffs, poly, finset_sum_coeff, coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true]
theorem coeffs_add {n : ℕ} (p q : Score[X]) : coeffs n (p + q) = coeffs n p + coeffs n q := funext fun _ => coeff_add ..
theorem coeffs_sub {n : ℕ} (p q : Score[X]) : coeffs n (p - q) = coeffs n p - coeffs n q := funext fun _ => coeff_sub ..
theorem mean_sealing (κ) (φ : Sealed → ℝ≥0∞) : mean (sealing κ) φ = mean (given (Common.unif _) (Fair κ)) fun c => mean (Common.unif _) fun m =>
    mean (Common.unif _) fun t => mean (Common.unif _) fun s => φ ⟨c, m, t, s⟩ := by
  simp only [sealing, mean_bind', mean_pure']
/-- The test is uniform through its masks, and the masks follow from it. -/
theorem test_first (κ) (γ : Fin 20 → Rows) (φ : Sealed → Test → ℝ≥0∞) :
    mean (sealing κ) (fun x => φ x fun j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r)) =
      mean (Common.unif Test) fun t => mean (sealing κ) fun z => φ (remask z γ t) t := by
  rw [mean_comm, mean_sealing, mean_sealing]
  refine mean_congr _ fun c _ => mean_congr _ fun m _ => ?_
  let S : Test := fun j => coeffs 83 (∑ k, ∑ r, γ j k r • rowOf k (c · r) (m · k r))
  have up (t : Test) (s) : (fun j => coeffs 83 (poly ((⟨c, m, t, s⟩ : Sealed).mask j) + ∑ k, ∑ r, γ j k r • (⟨c, m, t, s⟩ : Sealed).row k r)) = t + S := by
    funext j
    simp only [coeffs_add, coeffs_of_poly, Sealed.row, Pi.add_apply, S]
  have down (t' t : Test) (s) : remask ⟨c, m, t', s⟩ γ t = ⟨c, m, t - S, s⟩ := by
    refine congrArg (Sealed.mk c m · s) ?_
    funext j
    simp only [coeffs_sub, coeffs_of_poly, Sealed.row, Pi.sub_apply, S]
  simp only [up, down, mean_const]
  rw [mean_comm]
  refine mean_congr _ fun s _ => ?_
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using mean_unif_equiv (Equiv.addRight S) fun t => φ ⟨c, m, t - S, s⟩ t
/-- The secrets of a block, given its tree and test. -/
def sealedBy (κ : Fin 128 → ℤ) (b : Name Γ) (f : Front) : PMF Sealed := (sealing κ).map fun z => remask z (g (.degree b f.tree.top)) f.test
theorem mean_front (b : Name Γ) (ds test) (φ : Front × Book Γ → ℝ≥0∞) : mean (run g (reading (front b ds test)) k) φ =
    mean (run g (reading (HashTree.grow (fun l r => ora₃ (.node l r)) 13 fun p => ds (Fin.ofNat _ p))) k) fun r =>
      mean (run g (reading (ora₃ (.block b r.1.top (test (g (.degree b r.1.top)))))) r.2) fun d =>
        φ (⟨r.1, test (g (.degree b r.1.top)), d.1⟩, d.2) := by
  rw [front, reading_seq, run_seq, mean_bind]
  refine mean_congr _ fun r _ => ?_
  rw [reading_seq, run_challenge g _ (z := .degree b r.1.top) trivial, reading_seq, run_seq, mean_bind]
  simp only [reading_pure, run_pure, mean_pure]
/-- The public part of a block. -/
def bare (b : Name Γ) : Pen Γ ((Fin 8192 → Seed) × Front) := do
  let x ← sample (Common.unif (Fin 8192 → Seed)); let t ← sample (Common.unif Test)
  (x, ·) <$> reading (front b x fun _ => t)
theorem block_late (κ) (b : Name Γ) : run g (do
      let x ← sample (sealing κ); let ds ← sample (Common.unif (Fin 8192 → Seed))
      (x, ds, ·) <$> reading (front b ds fun γ j => coeffs 83 (poly (x.mask j) + ∑ k, ∑ r, γ j k r • x.row k r))) k =
    (run g (bare b) k).bind fun r => (sealedBy g κ b r.1.2).map fun z => ((z, r.1), r.2) := ext_mean fun φ => by
  simp only [bare, run_draw, run_map, mean_bind, mean_map, mean_front, sealedBy]
  rw [mean_comm]
  refine mean_congr _ fun ds _ => (mean_comm ..).trans (Eq.trans (mean_congr _ fun r _ => ?_) (mean_comm ..))
  exact (test_first κ (g (.degree b r.1.top)) fun x t => mean (run g (reading (ora₃ (.block b r.1.top t))) r.2) fun d =>
    φ ((x, ds, ⟨r.1, t, d.1⟩), d.2)).trans (mean_congr _ fun t _ => mean_comm ..)

/-- All that lies below the root of a pool. -/
structure Under (Γ : Setting) (B : Shape) where
  (blocks : Fin B.blocks → (Fin 8192 → Seed) × Front) (leaves : Fin B.size → Seed) (left right : HashTree Dig)
def halves (B : Shape) (blocks : Fin B.blocks → (Fin 8192 → Seed) × Front) : Pen Γ (Under Γ B) := do
  let leaves ← sample (Common.unif (Fin B.size → Seed))
  let all := poolLeaves B.blocks _ (fun b => (blocks b).2.digest) leaves; let d := depth B - 1
  let grow (x) := reading (HashTree.grow (fun l r => ora₃ (.tree l r)) d x)
  let left ← grow all; let right ← grow fun p => all (2 ^ d + p)
  pure ⟨blocks, leaves, left, right⟩
def lower (id : B32) (i : Party Γ.ρ) (B : Shape) : Pen Γ (Under Γ B) := (each B.blocks fun b => bare (id, i, b)) >>= halves B
variable {B : Shape}
abbrev Under.top (y : Under Γ B) : Ora₃ Γ := .tree y.left.top y.right.top
def Under.faked (y : Under Γ B) (root : Dig) : Faked :=
  ⟨B, fun b => if h : b < B.blocks then some (y.blocks ⟨b, h⟩) else none, fun n => if h : n < B.size then y.leaves ⟨n, h⟩ else 0, .fork root y.left y.right⟩
def Under.half (y : Under Γ B) (e : ℕ → Leaf) (zs : Fin B.blocks → Sealed) (root : Dig) : Half :=
  ⟨B, e, fun b => if h : b < B.blocks then some (zs ⟨b, h⟩, y.blocks ⟨b, h⟩) else none, fun n => if h : n < B.size then y.leaves ⟨n, h⟩ else 0,
    .fork root y.left y.right⟩
theorem mean_fakePool (id i root) (φ : Faked × Book Γ → ℝ≥0∞) : mean (run g (fakePool (id, i, root) B) k) φ =
    mean (run g (lower id i B) k) fun y => φ (y.1.faked root, wrote y.2 y.1.top root) := by
  have : fakePool (id, i, root) B = lower id i B >>= fun y => writing y.top root >>= fun _ => pure (y.faked root) := by
    simp only [fakePool, lower, halves, bare, bind_assoc, pure_bind]
    rfl
  rw [this, run_seq, mean_bind]
  simp only [run_write, run_pure, mean_pure]
theorem mean_halfPool (pos : 0 < depth B) (id i e) (φ : Half × Book Γ → ℝ≥0∞) : mean (run g (halfPool id i B e) k) φ =
    mean (run g (lower id i B) k) fun y => mean (each B.blocks fun b => sealedBy g (e 0).1.κ (id, i, b) (y.1.blocks b).2) fun zs =>
      mean (run g (reading (ora₃ y.1.top)) y.2) fun d => φ (y.1.half e zs d.1, d.2) := by
  obtain ⟨d, hd⟩ : ∃ d, depth B = d + 1 := ⟨_, (Nat.sub_add_cancel pos).symm⟩
  rw [halfPool, lower, run_seq, run_seq, run_eq, run_eq, each_late _ (K := fun b y => sealedBy g (e 0).1.κ (id, i, b) y.2) (j := fun y z => (z, y))
    fun b s => by rw [← run_eq, ← run_eq]; exact block_late g s _ _]
  simp only [mean_bind, mean_map]
  refine mean_congr _ fun r _ => ?_
  simp only [halves, hd, Nat.add_sub_cancel, HashTree.grow, reading_seq, bind_assoc, run_seq, reading_pure, run_pure, mean_bind, mean_pure]
  exact (mean_comm ..).trans (mean_congr _ fun _ _ => (mean_comm ..).trans (mean_congr _ fun _ _ => mean_comm ..))
theorem run_top (z l r) (h : z = Ora₃.tree (Γ := Γ) l r) : run g (reading (ora₃ z)) k =
    (k.table z).elim (z.law.map fun v => (v, wrote k z v)) fun v => .pure (v, k) := by
  subst h
  rw [run_eq, reading, ora₃, via_call, lawWith_call, booking, if_neg (show ¬ IsChallenge (.tree l r) from id)]
  rcases e : k.table (.tree l r) with _ | v
  · simp only [Option.elim_none, fixed_map, fixed_sample, wrote, e, ne_eq, not_true, and_false, or_false]
  · rfl

end Glaze.Game.Argument
