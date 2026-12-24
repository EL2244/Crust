import Refine.MoulinMajorityFull.Proof.Laws
import Rust.MoulinMajorityFull.Funs.Field
import Rust.Std.DefaultsSpec
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem weigh_block_val : field.BLOCK.val = 256 := by unfold field.BLOCK; rfl

section
variable {F W : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {E : field.Element W F}
  {K : Type} [_root_.Field K] [Algebra (ZMod m) K] {d : ℕ}

def WeighPowers (A : ElemLaws L E K d) (x : K) (l : List W) (n : ℕ) : Prop :=
  ∃ h : l.length = n, ∀ k (hk : k < n), A.good (l[k]'(by omega)) ∧ A.val (l[k]'(by omega)) = x ^ (k + 1)

theorem weighPowers_push {A : ElemLaws L E K d} {x : K} {l : List W} {n : ℕ} {w : W} (h : WeighPowers A x l n)
    (hw : A.good w) (hv : A.val w = x ^ (n + 1)) : WeighPowers A x (l ++ [w]) (n + 1) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun k hk => ?_⟩
  rcases Nat.lt_or_ge k n with h1 | h1
  · rw [List.getElem_append_left (by omega)]; exact h k h1
  · have : k = n := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp [hl, hw, hv]

theorem weigh_powers_loop (A : ElemLaws L E K d) (r : W) (hr : A.good r) (powers : alloc.vec.Vec W) (k : Usize)
    (hk1 : 1 ≤ k.val) (hk : k.val ≤ 256) (hp : WeighPowers A (A.val r) powers.val k.val) :
    field.powers_of_loop E.coreopsarithMulInst r powers k ⦃ v => WeighPowers A (A.val r) v.val 256 ⦄ := by
  unfold field.powers_of_loop
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec W × Usize => 256 - p.2.val)
    (inv := fun p : alloc.vec.Vec W × Usize => 1 ≤ p.2.val ∧ p.2.val ≤ 256 ∧ WeighPowers A (A.val r) p.1.val p.2.val)
  · rintro ⟨v, j⟩ ⟨hj1, hj, hv⟩
    simp only at hj1 hj hv ⊢
    unfold field.powers_of_loop.body
    split
    · have hjb : j.val < 256 := by have := ‹j < field.BLOCK›; rw [← weigh_block_val]; scalar_tac
      obtain ⟨hl, hv'⟩ := hv
      step*
      have ht : A.good t ∧ A.val t = A.val r ^ (i.val + 1) := by
        have := hv' i.val (by omega); rw [t_post]; simpa using this
      step with A.mul t r ht.1 hr as ⟨next, hn, hnv⟩
      step*
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [powers1_post, k1_post]
      exact weighPowers_push ⟨hl, hv'⟩ hn (by rw [hnv, ht.2, i_post, ← pow_succ]; congr 1; omega)
    · have hj2 : j.val = 256 := by
        have h1 := ‹¬ j < field.BLOCK›
        have h2 : ¬ j.val < field.BLOCK.val := fun h => h1 h
        rw [weigh_block_val] at h2; omega
      simp only [spec_ok]
      rw [← hj2]; exact hv
  · exact ⟨hk1, hk, hp⟩
theorem weigh_powers_spec (A : ElemLaws L E K d) (r : W) (hr : A.good r) :
    field.powers_of E.coremarkerCopyInst E.coreopsarithMulInst r ⦃ v => WeighPowers A (A.val r) v.val 256 ⦄ := by
  unfold field.powers_of
  step*
  case h => simp [alloc.vec.Vec.with_capacity]; scalar_tac
  have hw : (alloc.vec.Vec.with_capacity W field.BLOCK).val = [] := rfl
  apply weigh_powers_loop A r hr _ _ (by simp) (by simp)
  refine ⟨by simp [powers1_post, hw], fun k hk => ?_⟩
  have : k = 0 := by simp at hk; omega
  subst this
  simp [powers1_post, hw, hr]

def WeighRows (A : ElemLaws L E K d) (x : K) (l : List F) (n : ℕ) : Prop :=
  ∃ h : l.length = n, ∀ p (hp : p < n), L.good (l[p]'(by omega)) ∧
    ∃ hc : p / 256 < d, L.val (l[p]'(by omega)) = A.coords (x ^ (p % 256 + 1)) ⟨p / 256, hc⟩

theorem weighRows_push {A : ElemLaws L E K d} {x : K} {l : List F} {n : ℕ} {w : F} (h : WeighRows A x l n)
    (hw : L.good w) (hc : n / 256 < d) (hv : L.val w = A.coords (x ^ (n % 256 + 1)) ⟨n / 256, hc⟩) :
    WeighRows A x (l ++ [w]) (n + 1) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun p hp => ?_⟩
  rcases Nat.lt_or_ge p n with h1 | h1
  · rw [List.getElem_append_left (by omega)]; exact h p h1
  · have : p = n := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hw, hc, hv⟩

theorem weighRows_push' {A : ElemLaws L E K d} {x : K} {l : List F} {c j : ℕ} {w : F}
    (h : WeighRows A x l (256 * c + j)) (hj : j < 256) (hc : c < d) (hw : L.good w)
    (hv : L.val w = A.coords (x ^ (j + 1)) ⟨c, hc⟩) : WeighRows A x (l ++ [w]) (256 * c + j + 1) := by
  have e1 : (256 * c + j) / 256 = c := by omega
  have e2 : (256 * c + j) % 256 = j := by omega
  exact weighRows_push h hw (by omega) (by simp only [e1, e2]; exact hv)

theorem weigh_rows_inner (A : ElemLaws L E K d) (x : K) (powers : Slice W) (hp : WeighPowers A x powers.val 256)
    (c : Usize) (hc : c.val < d) (rows : alloc.vec.Vec F) (k : Usize) (hk : k.val ≤ 256) (hd' : d ≤ 32)
    (hr : WeighRows A x rows.val (256 * c.val + k.val)) :
    field.rows_of_loop0_loop0 E powers rows c k ⦃ v => WeighRows A x v.val (256 * c.val + 256) ⦄ := by
  unfold field.rows_of_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec F × Usize => 256 - p.2.val)
    (inv := fun p : alloc.vec.Vec F × Usize => p.2.val ≤ 256 ∧ WeighRows A x p.1.val (256 * c.val + p.2.val))
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv ⊢
    unfold field.rows_of_loop0_loop0.body
    split
    · have hjb : j.val < 256 := by
        have h2 : j.val < field.BLOCK.val := ‹j < field.BLOCK›
        rw [weigh_block_val] at h2; exact h2
      obtain ⟨hpl, hp'⟩ := hp
      have hvl := hv.1
      step*
      have ht : A.good t ∧ A.val t = x ^ (j.val + 1) := by rw [t_post]; exact hp' j.val hjb
      step with A.value t c hc ht.1 as ⟨t1, ht1, hv1⟩
      step*
      refine ⟨by omega, ?_, by omega⟩
      rw [rows1_post, k1_post, ← Nat.add_assoc]
      exact weighRows_push' hv hjb hc ht1 (by rw [hv1, ht.2])
    · have hj2 : j.val = 256 := by
        have h1 := ‹¬ j < field.BLOCK›
        have h2 : ¬ j.val < field.BLOCK.val := fun h => h1 h
        rw [weigh_block_val] at h2; omega
      simp only [spec_ok]
      rw [show 256 * c.val + 256 = 256 * c.val + j.val by omega]; exact hv
  · exact ⟨hk, hr⟩
theorem weigh_rows_outer (A : ElemLaws L E K d) (x : K) (powers : Slice W) (hp : WeighPowers A x powers.val 256)
    (hd' : d ≤ 32) (rows : alloc.vec.Vec F) (c : Usize) (hc : c.val ≤ d) (hr : WeighRows A x rows.val (256 * c.val)) :
    field.rows_of_loop0 E powers rows c ⦃ v => WeighRows A x v.val (256 * d) ⦄ := by
  unfold field.rows_of_loop0
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec F × Usize => d - p.2.val)
    (inv := fun p : alloc.vec.Vec F × Usize => p.2.val ≤ d ∧ WeighRows A x p.1.val (256 * p.2.val))
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv ⊢
    unfold field.rows_of_loop0.body
    have hdeg := A.degree
    step with hdeg as ⟨i, hi⟩
    split
    · have hjd : j.val < d := by rw [← hi]; exact ‹j < i›
      step with weigh_rows_inner A x powers hp j hjd v 0#usize (by simp) hd' (by simpa using hv) as ⟨rows1, hr1⟩
      step*
    · have hjd : j.val = d := by have : ¬ j.val < i.val := ‹¬ j < i›; omega
      simp only [spec_ok]
      have e : 256 * j.val = 256 * d := by omega
      exact e ▸ hv
  · exact ⟨hc, hr⟩

theorem weigh_rows_spec (A : ElemLaws L E K d) (x : K) (powers : Slice W) (hp : WeighPowers A x powers.val 256)
    (hd' : d ≤ 32) : field.rows_of I E powers ⦃ v => WeighRows A x v.val (256 * d) ⦄ := by
  unfold field.rows_of
  have hdeg := A.degree
  step with hdeg as ⟨i, hi⟩
  step*
  · rw [hi, weigh_block_val]; scalar_tac
  · have hw : (alloc.vec.Vec.with_capacity F i1).val = [] := rfl
    exact weigh_rows_outer A x powers hp hd' _ 0#usize (by simp) ⟨by simp [hw], fun p hp => by simp at hp⟩
end
end Refine.MoulinMajorityFull
