import Refine.MoulinCore.Proof.Field.Weigh
import Refine.MoulinCore.Proof.Field.WeighSpecPowers
namespace Refine.Moulin
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Finset

section
variable {F W : Type} {I : field.Scalar F} {m : ℕ} {L : Laws I m} {E : field.Element W F}
  {K : Type} [_root_.Field K] [Algebra (ZMod m) K] {d : ℕ}

def WeighDots (A : ElemLaws L E K d) (x : K) (block : List F) (l : List F) (n : ℕ) : Prop :=
  ∃ h : l.length = n, ∀ c (hc : c < n) (hd : c < d), L.good (l[c]'(by omega)) ∧
    L.val (l[c]'(by omega)) = ∑ j ∈ range block.length, A.coords (x ^ (j + 1)) ⟨c, hd⟩ * (block.map L.val).getD j 0

theorem weigh_row_at {A : ElemLaws L E K d} {x : K} {rows : List F} (hr : WeighRows A x rows (256 * d))
    {c i : ℕ} (hc : c < d) (hi : i < 256) :
    L.good (rows[256 * c + i]'(by have := hr.1; omega)) ∧
      L.val (rows[256 * c + i]'(by have := hr.1; omega)) = A.coords (x ^ (i + 1)) ⟨c, hc⟩ := by
  obtain ⟨hl, h⟩ := hr
  obtain ⟨hg, hc', hv⟩ := h (256 * c + i) (by omega)
  refine ⟨hg, ?_⟩
  rw [hv]
  have e1 : (256 * c + i) / 256 = c := by omega
  have e2 : (256 * c + i) % 256 = i := by omega
  simp only [e1, e2]

theorem weigh_slice_at {l : List F} {a b k : ℕ} (hk : k < b - a) (hb : b ≤ l.length) :
    (List.slice a b l)[k]'(by simp [List.slice]; omega) = l[a + k]'(by omega) := by
  simp [List.slice]

theorem weighDots_push {A : ElemLaws L E K d} {x : K} {block l : List F} {n : ℕ} {w : F}
    (h : WeighDots A x block l n) (hn : n < d) (hw : L.good w)
    (hv : L.val w = ∑ j ∈ range block.length, A.coords (x ^ (j + 1)) ⟨n, hn⟩ * (block.map L.val).getD j 0) :
    WeighDots A x block (l ++ [w]) (n + 1) := by
  obtain ⟨hl, h⟩ := h
  refine ⟨by simp [hl], fun c hc hd => ?_⟩
  rcases Nat.lt_or_ge c n with h1 | h1
  · rw [List.getElem_append_left (by omega)]; exact h c h1 hd
  · have : c = n := by omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hw, hv⟩

theorem weigh_push (z : zeroize.DefaultIsZeroes F) (v : alloc.vec.Vec F) (x : F) (h : v.val.length < Usize.max) :
    secret.SecretVec.push z v x ⦃ r => alloc.vec.Vec.val r = v.val ++ [x] ⦄ := by
  simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
  step*
theorem weigh_dots_loop (A : ElemLaws L E K d) (x : K) (rows block : Slice F) (hr : WeighRows A x rows.val (256 * d))
    (hb : ∀ y ∈ block.val, L.good y) (hbl : block.val.length ≤ 256) (hd' : d ≤ 32) (degree : Usize) (hdeg : degree.val = d)
    (dots : alloc.vec.Vec F) (c : Usize) (hc : c.val ≤ d) (hdots : WeighDots A x block.val dots.val c.val) :
    field.dots_of_loop I rows block degree dots c ⦃ v => WeighDots A x block.val v.val d ⦄ := by
  unfold field.dots_of_loop
  apply loop.spec_decr_nat (measure := fun p : alloc.vec.Vec F × Usize => d - p.2.val)
    (inv := fun p : alloc.vec.Vec F × Usize => p.2.val ≤ d ∧ WeighDots A x block.val p.1.val p.2.val)
  · rintro ⟨v, j⟩ ⟨hj, hv⟩
    simp only at hj hv ⊢
    unfold field.dots_of_loop.body
    split
    · have hjd : j.val < d := by rw [← hdeg]; exact ‹j < degree›
      have hrl := hr.1
      step*
      · rw [weigh_block_val]; scalar_tac
      · rw [i1_post, weigh_block_val]; scalar_tac
      · simp only; rw [i2_post, i1_post, weigh_block_val]; simp [Slice.length, hrl]; nlinarith
      · have hsl : s.val.length = 256 := by
          have := s_post1; simp only [Slice.length] at this; rw [this, i2_post, i_post, i1_post, weigh_block_val]; omega
        have hs_at : ∀ k (hk : k < 256), s.val[k]'(by omega) = rows.val[256 * j.val + k]'(by omega) := by
          intro k hk
          simp only [s_post, List.slice, List.getElem_take, List.getElem_drop]
          congr 1; rw [i_post, weigh_block_val]; ring
        have hsg : ∀ y ∈ s.val, L.good y := by
          intro y hy
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
          rw [hs_at k (by omega)]; exact (weigh_row_at hr hjd (by omega)).1
        step with L.dot s block hsg hb (by rw [hsl]; omega) as ⟨t, ht, htv⟩
        step with weigh_push _ v t (by have := hv.1; scalar_tac) as ⟨dots1, dots1_post⟩
        step*
        refine ⟨by omega, ?_, by omega⟩
        rw [dots1_post, c1_post]
        refine weighDots_push hv hjd ht ?_
        rw [htv]
        unfold dotOf
        rw [hsl, Nat.min_eq_right hbl]
        refine sum_congr rfl fun k hk => ?_
        have hk' : k < 256 := by simp at hk; omega
        congr 1
        rw [List.getD_eq_getElem _ _ (by simp [hsl]; exact hk'), List.getElem_map, hs_at k hk']
        exact (weigh_row_at hr hjd hk').2
    · have hjd : j.val = d := by have : ¬ j.val < degree.val := ‹¬ j < degree›; omega
      simp only [spec_ok]
      exact hjd ▸ hv
  · exact ⟨hc, hdots⟩
theorem weigh_dots_spec (A : ElemLaws L E K d) (x : K) (rows block : Slice F) (hr : WeighRows A x rows.val (256 * d))
    (hb : ∀ y ∈ block.val, L.good y) (hbl : block.val.length ≤ 256) (hd' : d ≤ 32) (degree : Usize)
    (hdeg : degree.val = d) :
    field.dots_of I rows block degree ⦃ v => WeighDots A x block.val v.val d ⦄ := by
  unfold field.dots_of
  simp only [secret.Secret.new, bind_tc_ok]
  have hw : (alloc.vec.Vec.with_capacity F degree).val = [] := rfl
  exact weigh_dots_loop A x rows block hr hb hbl hd' degree hdeg _ 0#usize (by simp)
    ⟨by simp [hw], fun c hc => by simp at hc⟩

theorem weigh_read_dots (A : ElemLaws L E K d) (x : K) (block : List F) (dots : Slice F)
    (hd : WeighDots A x block dots.val d) :
    E.read dots 0#usize ⦃ e => A.good e ∧ A.val e = weighed x (block.map L.val) ⦄ := by
  obtain ⟨hl, h⟩ := hd
  have hg : ∀ y ∈ dots.val, L.good y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    exact (h c (by omega) (by omega)).1
  refine spec_mono (A.read dots 0#usize (by simp [hl]) hg) ?_
  rintro e ⟨he, hc⟩
  refine ⟨he, ?_⟩
  rw [← weighed_values A.coords x (block.map L.val), LinearEquiv.eq_symm_apply]
  funext c
  rw [hc c]
  have := (h c.val c.isLt c.isLt).2
  simp only [List.length_map, Fin.eta] at this ⊢
  simpa using this
end
end Refine.Moulin
