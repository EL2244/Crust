import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.Natural
import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Statement.Circuit.Signing
open Gyre.Async.Arith Gyre.Async.Arith.Natural Gyre.Async.Circuit Common
noncomputable section
namespace Gyre.Async
open Gyre.Async.Arith Gyre.Async.Arith.Natural Finset
section Image
variable {S S' : Type} [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
  {φ : S →ₗ[Fq] S'} (h : φ 1 = 1) (A : Arith.Mat)
include h
theorem image_pairs {b : ℕ → Vec 6 S} {b' : ℕ → Vec 6 S'} (hb : ∀ i, φ ∘ b i = b' i) :
    ∀ n, Image φ (fun m j => φ ∘ m j) (pairs b n) (pairs b' n)
  | 0 => ret (funext fun _ => comp_zero φ)
  | n + 1 => by
    rw [pairs, pairs]
    refine Natural.bind (image_pairs hb n) fun m => Natural.bind (image_product h (hb _) (hb _)) fun v => ret ?_
    funext j
    by_cases e : j = n
    · subst e; simp only [Function.update_self]
    · simp only [Function.update_of_ne e]
attribute [local irreducible] passing pairs
theorem image_rounding (d : Vec 6 Fq) {u r4 : Vec 6 S} {u' r4' : Vec 6 S'} {ub b : ℕ → Vec 6 S} {ub' b' : ℕ → Vec 6 S'}
    (hu : φ ∘ u = u') (hr : φ ∘ r4 = r4') (hub : ∀ i, φ ∘ ub i = ub' i) (hb : ∀ i, φ ∘ b i = b' i) :
    Image φ (φ ∘ ·) (rounding d u r4 ub b) (rounding d u' r4' ub' b') := by
  unfold rounding
  refine Natural.bind (image_differ h (hub 1) (hb 1)) fun p1 => Natural.bind (image_differ h (hub 2) (hb 2)) fun p2 =>
    Natural.bind (image_differ h (hub 3) (hb 3)) fun p3 => Natural.bind (image_pairs h hb 7) fun m => ?_
  have hd f j : φ ∘ digit d b m f j = digit d b' (fun j => φ ∘ m j) f j := by
    rw [digit, digit, comp_two h, hb, hb]
  have h8 : φ ∘ (fun c => if th (d c) % 2 = 0 then 1 else b 8 c) = fun c => if th (d c) % 2 = 0 then 1 else b' 8 c :=
    funext fun c => by rw [Function.comp_apply, apply_ite φ, h, ← hb]; rfl
  dsimp only
  refine Natural.bind (image_product h (hd ..) h8) fun _ => ?_
  iterate 13 refine Natural.bind (image_product h ?_ ?_) fun _ => ?_; rotate_left 2
  refine ret ?_
  all_goals simp only [comp_add, comp_sub, comp_nsmul, comp_one h, hd, hu, hr, hub, hb]
attribute [local irreducible] rounding

omit h in
theorem comp_append {a b : ℕ} (v : Fin a → S) (w : Fin b → S) : φ ∘ Fin.append v w = Fin.append (φ ∘ v) (φ ∘ w) :=
  funext fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
theorem image_prepare : Image φ (Option.map (Ready.map φ)) (prepare A) (prepare A) := by
  unfold prepare
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
  intro pass
  refine Natural.bind (image_fresh _) fun a => Natural.bind (image_fresh _) fun t => Natural.bind (image_fresh _) fun l =>
    bind_open (image_multiply (comp_append _ _) (comp_append _ _) (by rw [comp_append, comp_zero])) fun one => ?_
  extract_lets -underBinder square t2 t2'
  have ht2 : φ ∘ t2 = t2' := funext fun i => by simp only [t2, t2', Function.comp_apply, map_add, map_smul, h]
  clear_value t2 t2'
  rcases pass 80450 fun x => square x ≠ 0 with _ | place
  · exact .ret none
  dsimp -zeta only
  extract_lets -underBinder bit num ones bit' num' ones'
  have hbit i : φ (bit i) = bit' i := by simp only [bit, bit', map_smul, map_add, map_nth, h]
  have hnum i len : φ (num i len) = num' i len := by simp only [num, num', map_sum, map_nsmul, hbit]
  have hones i len : φ (ones i len) = ones' i len := by simp only [ones, ones', map_sum, hbit]
  clear_value num num' ones ones'
  clear_value bit bit'
  refine Natural.bind (image_fresh _) fun g => Natural.bind (image_fresh _) fun l' => bind_open (image_multiply
    ((comp_append _ _).trans (congrArg (Fin.append · _) (funext fun i => map_nth φ _ _)))
    ((comp_append _ _).trans (congrArg₂ Fin.append (funext fun i => ?_) ht2)) (by rw [comp_append, comp_zero])) fun two => ?_
  · simp only [Function.comp_apply, map_add, hones, apply_ite φ, map_sub, Natural.map_const φ h]
  extract_lets -underBinder f cube f'
  have hf : φ ∘ f = f' := funext fun i => by simp only [f, f', Function.comp_apply, map_add, map_smul, h]
  clear_value f f'
  rcases pass 5632 fun x => cube x ≠ 0 with _ | third
  · exact .ret none
  dsimp -zeta only
  extract_lets -underBinder trit coef trit' coef'
  have htrit i : φ (trit i) = trit' i := by simp only [trit, trit', map_smul, map_sub, map_nth, ht2]
  have hcoef c : φ (coef c) = coef' c := by simp only [coef, coef', map_add, map_nsmul, htrit]
  clear_value coef coef'
  clear_value trit trit'
  refine bind_open (image_multiply (funext fun s => (map_nth φ _ _).trans (by rw [hf]))
    (funext fun s => (map_nth φ _ _).trans (by rw [hf])) (comp_zero φ)) fun test => ?_
  rcases pass 2816 fun s => ¬ IsSquare (test s) with _ | slot
  · exact .ret none
  dsimp -zeta only
  extract_lets -underBinder y lam mask ub u b r x y' lam' mask' ub' u' b' r' x'
  have hsub i len m : φ (num i len - const m) = num' i len - const m := by rw [map_sub, hnum, Natural.map_const φ h]
  have hy : φ ∘ y = y' := funext fun c => hsub ..
  have hlam : φ ∘ lam = lam' := funext fun c => by
    simp only [lam, lam', Function.comp_apply, map_sub, map_add, map_nsmul, hcoef, hnum, Natural.map_const φ h]
  have hmask : φ ∘ mask = mask' := funext fun c => by
    simp only [mask, mask', Function.comp_apply, map_sub, map_add, map_nsmul, hcoef, hbit, Natural.map_const φ h]
  have hub i : φ ∘ ub i = ub' i := funext fun c => hbit _
  have hu : φ ∘ u = u' := funext fun c => hnum ..
  have hb i : φ ∘ b i = b' i := funext fun c => hbit _
  have hr len : φ ∘ r len = r' len := funext fun c => hnum ..
  have hx : φ ∘ x = x' := by
    simp only [x, x', comp_add, comp_nsmul, comp_app, comp_sub, comp_const h, hy, hlam, hmask, hu]
  clear_value x x'
  clear_value y lam mask ub u b r y' lam' mask' ub' u' b' r'
  refine bind_open (image_reveal (by rw [comp_sub, hx, hr])) fun d =>
    Natural.bind (image_rounding h d hu (hr 4) hub hb) fun e => ret (congrArg some ?_)
  have hxi : φ ∘ (fun c : Fin (5 * 256) => num (23 * slot c) 23) = fun c : Fin (5 * 256) => num' (23 * slot c) 23 :=
    funext fun c => hnum ..
  simp only [Ready.map, hxi, hlam, hx]

theorem image_finish (t : Vec 6 Fq) (s1 : Vec 5 S) (r : Ready S) (mu : Bytes) :
    Image φ (Option.map (Ready.map φ)) (finish A t s1 r mu) (finish A t (φ ∘ s1) (r.map φ) mu) := by
  unfold finish
  have ht : φ ∘ (fun i => t i • (1 : S)) = fun i => t i • (1 : S') := funext fun i => by simp [h]
  refine bind_open (image_reveal ?_) fun e => bind_open (image_hash _) fun o => bind_open (image_hash _) fun o' =>
    bind_open (image_reveal ?_) fun psi => bind_open (image_reveal ?_) fun psi' => ?_
  · rw [comp_pack, comp_sub, comp_one h]; rfl
  · rw [comp_add, comp_nsmul, comp_scale]; rfl
  · rw [comp_sub, comp_nsmul, comp_scale, comp_sub, comp_app, ht]; rfl
  · have pick {p : Prop} {i i' : Decidable p} {a b : Arith.Circ S (Option (Ready S))} {a' b' : Arith.Circ S' (Option (Ready S'))}
        (ha : Image φ (Option.map (Ready.map φ)) a a') (hb : Image φ (Option.map (Ready.map φ)) b b') :
        Image φ (Option.map (Ready.map φ)) (@ite _ p i a b) (@ite _ p i' a' b') := by
      by_cases e : p
      · rwa [if_pos e, if_pos e]
      · rwa [if_neg e, if_neg e]
    refine pick (bind_open (image_discard ?_) fun _ => .ret none) (.ret none)
    rw [comp_pack, comp_add, comp_const h]; rfl
end Image

theorem natural (S S' : Type) [AddCommGroup S] [Module Fq S] [One S] [AddCommGroup S'] [Module Fq S'] [One S']
    (φ : S →ₗ[Fq] S') (h : φ 1 = 1) (A : Arith.Mat) :
    Image φ (Option.map fun key => (φ ∘ key.1, key.2)) (keygen A) (keygen A) ∧
    Image φ (Option.map (Ready.map φ)) (prepare A) (prepare A) ∧ ∀ t s1 r mu,
      Image φ (Option.map (Ready.map φ)) (finish A t s1 r mu) (finish A t (φ ∘ s1) (r.map φ) mu) :=
  ⟨image_keygen h A, image_prepare h A, image_finish h A⟩

end Gyre.Async
