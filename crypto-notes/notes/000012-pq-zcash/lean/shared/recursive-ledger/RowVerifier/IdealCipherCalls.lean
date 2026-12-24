import RowVerifier.SqueezeFunction
import TowerProofs.IdealCipher
/-! The same over an ideal cipher, asked both ways: a call at (key, state) shows op of the cipher's value, and the squeezes. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype
set_option linter.unusedSectionVars false
namespace TowerProofs.SqueezeOracle.Sq
variable {Key Out Dg : Type} [Fintype Key] [Fintype Out] [Nonempty Out] (s : Sq (Key × Out) Out Dg) (op : Key × Out → Out ≃ Out)
def fn (ω : Ci Key Out) (x : Key × Out) : Out := op x (ω x.1 x.2)
def src (ω : Ci Key Out) : (Key × Out) ⊕ (Key × Out) → Key × Out | .inl x => x | .inr q => (q.1, (ω q.1)⁻¹ q.2)
@[reducible] noncomputable def cip : Ideal ((Key × Out) ⊕ (Key × Out)) ((Key × Out) × Ce Out) where
  Ω := Ci Key Out
  fin := inferInstance
  ans ω q := (src ω q, s.cell (fn op ω) (src ω q))
  Gr ω e := s.cell (fn op ω) e.1 = e.2
  gr_ans _ _ := rfl
  ans_gr ω ω' q h := by
    have : src ω q = src ω' q := by
      cases q; rfl
      have := (op _).injective (congrArg (·.1) h); simp only [src, Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this ⊢; rw [(Equiv.symm_apply_eq _).2 this.symm]
    rw [this]; exact congrArg _ h
noncomputable def cn (P : Finset ((Key × Out) × Out)) := conP (P.image fun e => (e.1, (op e.1).symm e.2))
theorem mem_cn {P ω} : ω ∈ cn op P ↔ fn op ω ∈ (rf _ _).con P := by rw [cn, mem_conP, Ideal.mem_con]; simp only [forall_mem_image, fn, Equiv.eq_symm_apply]
theorem ptc {L} (P x y) (l : #P ≤ L) (h : ∀ e ∈ P, e.1 ≠ x) : #(cn op (insert (x, y) P)) * (Fintype.card Out - L) ≤ #(cn op P) := by
  rw [cn, image_insert]; exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_image_le.trans l) _)) (ci_fwd _ x.1 x.2 _ (by simpa only [forall_mem_image] using fun t m => h t m))
theorem gen {Ω T : Type} (A : Finset Ω) (f : Ω → T) (S : Finset T) {c L : ℕ} {N ρ β : ℝ} (l0 : 0 < L) (b : 0 ≤ β) (hN : N ≤ ρ * L) (hS : (#S : ℝ) ≤ β * N) (mp : ∀ ω ∈ A, f ω ∈ S) (pt : ∀ t ∈ S, #{ω ∈ A | f ω = t} * L ≤ c) : (#A : ℝ) ≤ ρ * β * c := by
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 l0)
  rw [card_eq_sum_card_fiberwise mp, ← Nat.cast_mul, sum_mul]
  refine (Nat.cast_le.2 (sum_le_card_nsmul _ _ _ pt)).trans ?_
  rw [smul_eq_mul, Nat.cast_mul, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (hS.trans ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left hN b
  nlinarith
theorem stepC {R : Finset ((Key × Out) × Ce Out) → Prop} {u v p ρ : ℝ} {M} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (r0 : 0 ≤ ρ) (hM : M * 4 < Fintype.card Out)
    (r4 : (Fintype.card Out : ℝ) ^ 4 ≤ ρ * ((Fintype.card Out - M * 4 : ℕ) : ℝ) ^ 4) (r1 : (Fintype.card Out : ℝ) ≤ ρ * ((Fintype.card Out - M * 4 : ℕ) : ℝ)) (lp : ∀ d, (#{y | s.lo y = d} : ℝ) ≤ p * Fintype.card Out)
    (h : ∀ D x, ¬ R D → (#{y | R (insert (x, y) D)} : ℝ) ≤ (u + v * #D) * Fintype.card (Ce Out)) (hs : ∀ D x c, ¬ R D → s.Is x → (∀ e ∈ D, e.1 ≠ x) → ¬ R (insert (x, c) D))
    (hi : ∀ k, (#{x | ¬ s.Is (k, x)} : ℝ) ≤ u * Fintype.card Out) : (s.cip op).Step R M (ρ * u) (ρ * (v + 2 * p)) := fun D q hD n => by
  let P := D.biUnion (s.add · ∅)
  let F := D.image (s.cv ·.1) ∪ D.image (s.lo ·.2.1)
  have cP : (s.cip op).con D = cn op P := by
    ext ω; rw [mem_cn, Ideal.mem_con, Ideal.mem_con]; simp only [P, mem_biUnion]
    exact ⟨fun g e ⟨x, m, k⟩ => (Ideal.mem_con _).1 (s.mem_add.2 ⟨g x m, (Ideal.mem_con _).2 (by simp)⟩) e k, fun g x m => (s.mem_add.1 ((Ideal.mem_con _).2 fun e k => g e ⟨x, m, k⟩)).1⟩
  have lP : #P + 4 ≤ M * 4 := by have : #P ≤ #D * 4 := card_biUnion_le_card_mul _ _ _ fun e _ => card_le_four; omega
  have pP : ∀ e ∈ P, (s.Is e.1 ∨ ∃ x ∈ D, x.1 = e.1) ∧ s.cv e.1 ∈ F := fun e m0 => by
    obtain ⟨x, m, k⟩ := mem_biUnion.1 m0; clear m0
    have q : ∀ j < 3, (s.Is (s.sq x.1 (s.lo x.2.1) j) ∨ ∃ y ∈ D, y.1 = s.sq x.1 (s.lo x.2.1) j) ∧ s.cv (s.sq x.1 (s.lo x.2.1) j) ∈ F := fun j l => ⟨.inl (s.is _ _ j l).1, by rw [(s.is _ _ j l).2]; exact mem_union_right _ (mem_image_of_mem _ m)⟩
    simp only [add, mem_insert, notMem_empty, or_false] at k
    rcases k with rfl | rfl | rfl | rfl
    exacts [q 2 (by omega), q 1 (by omega), q 0 (by omega), ⟨.inr ⟨x, m, rfl⟩, mem_union_left _ (mem_image_of_mem _ m)⟩]
  generalize hA : ({ω ∈ (s.cip op).con D | R (insert ((s.cip op).ans ω q) D)} : Finset _) = A
  have new : ∀ ω ∈ A, ω ∈ cn op P ∧ R (insert ((s.cip op).ans ω q) D) ∧ ¬ s.Is (src ω q) ∧ ∀ e ∈ P, e.1 ≠ src ω q := fun ω m => by
    obtain ⟨m, r⟩ := mem_filter.1 (hA ▸ m)
    have f : ∀ e ∈ D, e.1 ≠ src ω q := fun e me c => by
      have : (s.cip op).ans ω q = e := Prod.ext c.symm (show s.cell _ (src ω q) = e.2 from c ▸ (Ideal.mem_con _).mp m e me)
      rw [this, insert_eq_of_mem me] at r; exact n r
    have i := fun i => hs D _ _ n i f r
    exact ⟨cP ▸ m, r, i, fun e me c => (pP e me).1.elim (fun g => i (c ▸ g)) fun ⟨x, a, b⟩ => f x a (b.trans c)⟩
  have l0 := Nat.sub_pos_of_lt hM
  have fib : ∀ {B : Finset (Ci Key Out)} {L c : ℕ}, (∀ ω ∈ B, #B * L ≤ c) → #B * L ≤ c := fun {B _ _} h => by rcases B.eq_empty_or_nonempty with rfl | ⟨ω, m⟩; simp; exact h ω m
  have e : (#((s.cip op).con D) : ℝ) = #(cn op P) := by rw [cP]
  have d0 : (0 : ℝ) ≤ #D := by positivity
  rw [e]
  rcases q with z | ⟨k, y⟩
  · have a2 : (#(F.biUnion fun d => ({y | s.lo y = d} : Finset Out)) : ℝ) ≤ 2 * p * #D * Fintype.card Out := by
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun d _ => lp d).trans ?_
      have : (#F : ℝ) ≤ 2 * #D := by rw [two_mul]; exact_mod_cast (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
      rw [nsmul_eq_mul]; exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (le_of_eq (by ring))
    have a1 := gen {ω ∈ A | s.lo (fn op ω z) ∈ F} (fn op · z) _ (c := #(cn op P)) l0 (by positivity) r1 a2 (fun ω m => mem_biUnion.2 ⟨_, (mem_filter.1 m).2, by simp⟩) fun y _ => fib fun ω m =>
      le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω m => (mem_cn op).2 ((Ideal.mem_con _).2 ((forall_mem_insert _ _ _).2 ⟨(mem_filter.1 m).2, (Ideal.mem_con _).1 ((mem_cn op).1 (new ω (mem_filter.1 (mem_filter.1 m).1).1).1)⟩))))
        (ptc op P z y (by omega) (new ω (mem_filter.1 (mem_filter.1 m).1).1).2.2.2)
    have a3 := gen {ω ∈ A | s.lo (fn op ω z) ∉ F} (fun ω => s.cell (fn op ω) z) _ (c := #(cn op P)) (ρ := ρ) (pow_pos l0 4) (by positivity) (by simp only [Fintype.card_prod]; push_cast; exact le_trans (le_of_eq (by ring)) r4) (h D z n)
      (fun ω m => mem_filter.2 ⟨mem_univ _, (new ω (mem_filter.1 m).1).2.1⟩) fun c _ => fib fun ω m => by
        obtain ⟨m, e⟩ := mem_filter.1 m; obtain ⟨m, g⟩ := mem_filter.1 m; obtain ⟨-, -, i, f⟩ := new ω m
        rw [show fn op ω z = c.1 from congrArg (·.1) e] at g
        have q : ∀ j < 3, ∀ e ∈ insert (z, c.1) P, e.1 ≠ s.sq z (s.lo c.1) j := fun j l => forall_mem_insert _ _ _ |>.2 ⟨fun k => i (show s.Is z from (show z = _ from k) ▸ (s.is _ _ j l).1), fun e m k => g (by rw [← (s.is z (s.lo c.1) j l).2, ← k]; exact (pP e m).2)⟩
        have t := s.ne z (s.lo c.1)
        have ci := @card_insert_le ((Key × Out) × Out) _
        refine le_trans (Nat.mul_le_mul_right _ (card_le_card (t := cn op (s.add (z, c) P)) fun ω m => (mem_cn op).2 (s.mem_add.2 ⟨(mem_filter.1 m).2, (mem_cn op).1 (new ω (mem_filter.1 (mem_filter.1 m).1).1).1⟩))) ?_
        rw [pow_succ, pow_succ, pow_two, ← mul_assoc, ← mul_assoc, ← mul_assoc]
        refine le_trans (Nat.mul_le_mul_right _ ?_) (ptc op P z c.1 (by omega) f)
        refine le_trans (Nat.mul_le_mul_right _ ?_) (ptc op _ _ c.2.1 ((ci ..).trans (by omega)) (q 0 (by omega)))
        refine le_trans (Nat.mul_le_mul_right _ ?_) (ptc op _ _ c.2.2.1 ((ci ..).trans ((Nat.succ_le_succ (ci ..)).trans (by omega))) (forall_mem_insert _ _ _ |>.2 ⟨t.1, q 1 (by omega)⟩))
        exact ptc op _ _ c.2.2.2 ((ci ..).trans ((Nat.succ_le_succ ((ci ..).trans (Nat.succ_le_succ (ci ..)))).trans (by omega))) (forall_mem_insert _ _ _ |>.2 ⟨t.2.2, forall_mem_insert _ _ _ |>.2 ⟨t.2.1, q 2 (by omega)⟩⟩)
    rw [← card_filter_add_card_filter_not (s := A) fun ω => s.lo (fn op ω z) ∈ F, Nat.cast_add]
    exact (add_le_add a1 a3).trans (le_of_eq (by ring))
  · refine (gen A (fun ω => (ω k)⁻¹ y) _ (c := #(cn op P)) l0 hu r1 (hi k) (fun ω m => mem_filter.2 ⟨mem_univ _, (new ω m).2.2.1⟩) fun x _ => fib fun ω m => ?_).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    obtain ⟨c, -, -, f⟩ := new ω (mem_filter.1 m).1
    refine le_trans (Nat.mul_le_mul (card_le_card fun ω m => mem_conP.2 ((forall_mem_insert _ _ _).2 ⟨by simp [← (mem_filter.1 m).2], mem_conP.1 (new ω (mem_filter.1 m).1).1⟩)) (Nat.sub_le_sub_left (card_image_le.trans (by omega)) _)) (ci_inv _ k x y fun t mt et => ?_)
    have g := mem_conP.1 c t mt
    obtain ⟨a, ma, rfl⟩ := mem_image.1 mt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj et
    exact f a ma (Prod.ext rfl (by dsimp only [src] at g ⊢; rw [← g]; simp))
end TowerProofs.SqueezeOracle.Sq
