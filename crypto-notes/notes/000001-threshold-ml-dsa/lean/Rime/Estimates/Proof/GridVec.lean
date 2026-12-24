import Rime.Estimates.Proof.GridOne
import Rime.Estimates.Proof.GridSide
import Shared.Join.Count.Map
noncomputable section
namespace Rime.Estimates.Grid
open Classical Common
open Finset (univ)
open scoped ENNReal
variable {vp1 vp2 : ℕ} {l : List (ℕ × ℕ)}

section
variable {α β : Type} {m : ℕ}
def two (p : PMF α) (q : PMF β) : PMF (α × β) := p.bind fun a => q.bind fun b => .pure (a, b)
theorem two_apply (p : PMF α) (q : PMF β) (x : α × β) : two p q x = p x.1 * q x.2 := by
  rw [two, PMF.bind_apply, tsum_eq_single x.1 fun a ha => ?_, PMF.bind_apply, tsum_eq_single x.2 fun b hb => ?_]
  · rw [PMF.pure_apply, if_pos rfl, mul_one]
  · rw [PMF.pure_apply, if_neg fun h => hb (congrArg Prod.snd h).symm, mul_zero]
  · rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => ?_, mul_zero]
    rw [PMF.pure_apply, if_neg fun h => ha (congrArg Prod.fst h).symm, mul_zero]
theorem shift_apply [AddCommGroup β] (p : PMF α) (q : PMF β) (g : α → β) (y : β) (s : α) :
    (p.bind fun s => q.bind fun z => .pure (z + g s, s)) (y, s) = p s * q (y - g s) := by
  rw [PMF.bind_apply, tsum_eq_single s fun a ha => ?_, PMF.bind_apply, tsum_eq_single (y - g s) fun z hz => ?_]
  · rw [PMF.pure_apply, if_pos (by rw [sub_add_cancel]), mul_one]
  · rw [PMF.pure_apply, if_neg fun h => hz (eq_sub_of_add_eq (congrArg Prod.fst h).symm), mul_zero]
  · rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => ?_, mul_zero]
    rw [PMF.pure_apply, if_neg fun h => ha (congrArg Prod.snd h).symm, mul_zero]
theorem map_inj {f : α → β} (hf : Function.Injective f) (p : PMF α) (x : α) : p.map f (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x fun y hy => if_neg fun e => hy (hf e).symm, if_pos rfl]
theorem fst_apply (p : PMF (α × β)) (a : α) : p.map (·.1) a = ∑' b, p (a, b) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single a fun a' ha => ?_]
  · exact tsum_congr fun b => if_pos rfl
  · exact ENNReal.tsum_eq_zero.2 fun b => if_neg ha.symm
theorem each_bind (p : Fin m → PMF α) (f : Fin m → α → PMF β) :
    each m (fun c => (p c).bind (f c)) = (each m p).bind fun a => each m fun c => f c (a c) := by
  ext v
  simp only [PMF.bind_apply, each_apply, ← Finset.prod_mul_distrib]
  exact (Shared.Join.tsum_prod_pi (X := fun _ => α) fun c a => p c a * f c a (v c)).symm
theorem each_pure (x : Fin m → α) : each m (fun c => PMF.pure (x c)) = PMF.pure x := by
  ext v
  rw [each_apply, PMF.pure_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun c _ => by rw [h, PMF.pure_apply, if_pos rfl]
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [PMF.pure_apply, if_neg hc])
theorem each_covers {p q : PMF α} {L : ℝ} (hL : 0 ≤ L) (h : ∀ x, .ofReal (1 - L) * p x ≤ q x) (v : Fin m → α) :
    .ofReal (1 - m * L) * each m (fun _ => p) v ≤ each m (fun _ => q) v := by
  rw [each_apply, each_apply]
  refine (mul_le_mul_left (one_sub_mul hL m) _).trans ?_
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod' fun c _ => h _
end

abbrev Columns (n : ℕ) := Vec 5 ((Fin n → ℤ) × ℤ) × Vec 6 ((Fin n → ℤ) × ℤ)
def pack (n : ℕ) : Columns n ≃ (Fin n → Pair) × Pair where
  toFun x := (fun k => (fun c => (x.1 c).1 k, fun c => (x.2 c).1 k), (fun c => (x.1 c).2, fun c => (x.2 c).2))
  invFun h := (fun c => (fun k => (h.1 k).1 c, h.2.1 c), fun c => (fun k => (h.1 k).2 c, h.2.2 c))
  left_inv _ := rfl
  right_inv _ := rfl
def listed {n : ℕ} (h : (Fin n → Pair) × Pair) : List Pair × Pair := (.ofFn h.1, h.2)
theorem listed_inj {n : ℕ} : Function.Injective (listed (n := n)) := fun _ _ h =>
  Prod.ext (List.ofFn_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
theorem gauss₂_eq (s t : ℝ) : gauss₂ s t = two (each _ fun _ => gauss s) (each _ fun _ => gauss t) := rfl
variable (vp1 vp2 l) in
def joints : PMF (Columns l.length) := two (each _ fun _ => joint 1 vp1 (block1 l)) (each _ fun _ => joint 4 vp2 (block2 l))
variable (vp1 vp2 l) in
def mappeds : PMF (Columns l.length) :=
  two (each _ fun _ => mapped 1 vp1 (block1 l)) (each _ fun _ => mapped 4 vp2 (block2 l))

theorem hinted_eq : hinted vp1 vp2 l = ((joints vp1 vp2 l).map (pack _)).map listed := by
  have e : (joints vp1 vp2 l).map (pack _) = (gauss₂ √(vp1 / 256) √(vp2 / 256)).bind fun s =>
      (each l.length fun k => gauss₂ √l[k].1 √l[k].2).bind fun z => .pure (z + fun _ => scaled s, s) := by
    refine PMF.ext fun h => ?_
    obtain ⟨x, rfl⟩ := (pack _).surjective h
    rw [map_inj (pack _).injective]
    refine Eq.trans ?_ (shift_apply _ _ (fun s _ => scaled s) (pack _ x).1 (pack _ x).2).symm
    have j {n i vp : ℕ} {U : Fin n → ℕ} (z : (Fin n → ℤ) × ℤ) := joint_apply (i := i) (vp := vp) (U := U) z.1 z.2
    simp only [joints, gauss₂_eq, two_apply, each_apply, j, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, Finset.prod_comm, Finset.prod_comm (s := (univ : Finset (Fin (6 * 256))))]
    simp only [Nat.cast_one, one_mul]
    rfl
  rw [e, PMF.map_bind]
  simp only [PMF.map_bind, PMF.pure_map]
  rfl

theorem hinted_apply (y : Fin l.length → Pair) (s : Pair) : hinted vp1 vp2 l (.ofFn y, s) =
    (∏ c, joint 1 vp1 (block1 l) (fun k => (y k).1 c, s.1 c)) * ∏ c, joint 4 vp2 (block2 l) (fun k => (y k).2 c, s.2 c) := by
  have e := map_inj (listed_inj.comp (pack _).injective) (joints vp1 vp2 l) ((pack _).symm (y, s))
  rw [hinted_eq, PMF.map_comp]
  refine e.trans ?_
  rw [joints, two_apply, each_apply, each_apply]
  rfl

theorem image_add (A : Mat) (x y : Pair) : image A (x + y) = image A x + image A y := by
  funext i
  simp only [image, Mat.app, ringMul, modq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]
  ring
theorem unscale (A : Mat) (e j : Pair) :
    (64 : Fq)⁻¹ • (image A e - image A (fun c => ((residue e).1 c).val, fun c => ((residue e).2 c).val)) + image A j =
      image A (fun c => e.1 c / 64 + j.1 c, fun c => e.2 c / 64 + j.2 c) := by
  have split (x : ℤ) : x = 64 • (x / 64) + ((x : ZMod 64).val : ℤ) := by
    rw [ZMod.val_intCast, nsmul_eq_mul]; exact (Int.mul_ediv_add_emod x 64).symm
  have h : image A e = image A (64 • ((fun c => e.1 c / 64, fun c => e.2 c / 64) : Pair) +
      ((fun c => ((residue e).1 c).val, fun c => ((residue e).2 c).val) : Pair)) :=
    congrArg _ (Prod.ext (funext fun c => split _) (funext fun c => split _))
  have times (x : Pair) : image A (64 • x) = (64 : Fq) • image A x :=
    (map_nsmul (AddMonoidHom.mk' (image A) (image_add A)) 64 x).trans (ofNat_smul_eq_nsmul Fq 64 _).symm
  rw [h, image_add, times, add_sub_cancel_right, smul_smul, inv_mul_64, one_smul, ← image_add]
  rfl
theorem mapped_eq (A : Mat) : ((secret (widths vp1 vp2 l)).bind fun s => toHints vp1 vp2 l (A, residue s, image A s)) =
    (mappeds vp1 vp2 l).map fun x => (.ofFn (pack _ x).1, image A (pack _ x).2) := by
  have e (r : Residue) : draw vp1 vp2 l r = (each _ fun c => step 1 vp1 (block1 l) (r.1 c)).bind fun a =>
    (each _ fun c => step 4 vp2 (block2 l) (r.2 c)).bind fun b => .pure (listed (pack _ (a, b))) := rfl
  have one {n i vp m : ℕ} (U : Fin n → ℕ) : each m (fun _ => mapped i vp U) =
      (each m fun _ => gauss √(4096 * left i vp U)).bind fun e => (each m fun c => step i vp U (e c)).bind fun a =>
        .pure fun c => ((a c).1, e c / 64 + (a c).2) := by
    simp only [mapped, PMF.map, each_bind, Function.comp_apply, each_pure]
  simp only [toHints, unscale, e, secret, gauss₂_eq, mappeds, one, two, PMF.bind_bind, PMF.map_bind, PMF.pure_bind,
    PMF.pure_map]
  refine congrArg _ (funext fun e1 => ?_)
  rw [PMF.bind_comm]
  rfl

theorem Sound.facts (h : Sound vp1 vp2 l) : Facts 1 vp1 (block1 l) ∧ Facts 4 vp2 (block2 l) :=
  ⟨Grid.facts fun p hp => h.1 p (List.mem_append_left _ hp), Grid.facts fun p hp => h.1 p (List.mem_append_right _ hp)⟩
theorem posterior_of (h : Sound vp1 vp2 l) : Posterior vp1 vp2 l := by
  intro y s
  have e (s : Pair) : hinted vp1 vp2 l (.ofFn y, s) = ((∏ c, (joint 1 vp1 (block1 l)).map (·.1) fun k => (y k).1 c) *
      ∏ c, (joint 4 vp2 (block2 l)).map (·.1) fun k => (y k).2 c) *
      two (each _ fun c => gauss √(post 1 vp1 (block1 l)) (centre 1 vp1 (block1 l) fun k => (y k).1 c))
        (each _ fun c => gauss √(post 4 vp2 (block2 l)) (centre 4 vp2 (block2 l) fun k => (y k).2 c)) s := by
    simp only [hinted_apply, posterior h.facts.1, posterior h.facts.2, two_apply, each_apply, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm ..
  rw [fst_apply]
  simp only [e]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, two_apply, each_apply, each_apply]
theorem covers_of (h : Sound vp1 vp2 l) : Covers vp1 vp2 l (factor vp1 vp2 l) := by
  intro A x
  have pos : 0 < 1 - total vp1 vp2 l := sub_pos.2 h.2
  have key (z) : .ofReal (1 - total vp1 vp2 l) * joints vp1 vp2 l z ≤ mappeds vp1 vp2 l z := by
    have a := each_covers loss_nonneg (covers_one h.facts.1) z.1
    have b := each_covers loss_nonneg (covers_one h.facts.2) z.2
    rw [show ((5 * 256 : ℕ) : ℝ) = 1280 by norm_num] at a
    rw [show ((6 * 256 : ℕ) : ℝ) = 1536 by norm_num] at b
    rw [joints, mappeds, two_apply, two_apply]
    refine (mul_le_mul_left (one_sub_add (mul_nonneg (by norm_num) loss_nonneg) (mul_nonneg (by norm_num) loss_nonneg)) _).trans ?_
    rw [mul_mul_mul_comm]
    exact mul_le_mul' a b
  rw [mapped_eq, hinted_eq, PMF.map_comp, PMF.map_comp]
  refine bind_le (fun z => ?_) _ x
  rw [factor, ENNReal.ofReal_inv_of_pos pos]
  exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 pos).ne' ENNReal.ofReal_ne_top).1 (key z)
end Rime.Estimates.Grid
