import Refine.MoulinMajority.Proof.Select.Bits
import Refine.MoulinMajority.Proof.Select.CyclesMath
/-! # Covers of cycles -/
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset

structure Simple (a : Std.Array U128 129#usize) : Prop where
  symm : ∀ u w, w ∈ nb a u → u ∈ nb a w
  loopless : ∀ u, u ∉ nb a u
def Covers (a : Std.Array U128 129#usize) (R W : Finset ℕ) : Prop := ∀ u ∈ R, ∀ w ∈ nb a u ∩ R, u ∈ W ∨ w ∈ W

theorem cycle_cover_spec (a : Std.Array U128 129#usize) (left : U128) (hs : Simple a) (hne : bits left ≠ ∅)
    (h2 : ∀ u ∈ bits left, #(nb a u ∩ bits left) = 2) :
    select.cycle_cover a left ⦃ C T => Cycle (nb a) (bits left) (bits C) (bits T) ⦄ := by
  unfold select.cycle_cover
  step as ⟨s, hs0⟩
  obtain ⟨hsL, hsmin⟩ := hs0.resolve_left fun h => hne h.1
  have loopspec : select.cycle_cover_loop a left 0#u128 0#u128 s 0#usize ⦃ C T m =>
      ∃ v, Going (nb a) (bits left) s.val (bits C) (bits T) 0 m.val v ⦄ := by
    unfold select.cycle_cover_loop
    refine loop.spec_decr_nat (fun x => 128 - x.2.2.2.val)
      (fun x => ∃ v, Going (nb a) (bits left) s.val (bits x.1) (bits x.2.1) x.2.2.1.val x.2.2.2.val v) _ _ _ ?_
      ⟨fun _ => s.val, ⟨by simp, by simp, by simp⟩, by simp, by simp, rfl, fun _ => by simp [hsL], fun h => ?_⟩
    · rintro ⟨C, T, c, m⟩ ⟨v, g⟩
      dsimp only at g ⊢
      unfold select.cycle_cover_loop.body
      split
      · rename_i hc
        have hc : c.val ≠ 0 := by scalar_tac
        obtain ⟨h1, h128, -⟩ := mem_bits.1 (g.now hc).2.1
        have hm : m.val + 1 ≤ 128 := by
          have h3 : insert c.val (bits C) ⊆ Icc 1 128 := insert_subset (mem_Icc.2 ⟨h1, h128⟩) (bits_subset C)
          have h4 := card_le_card h3
          rw [card_insert_of_notMem (g.now hc).2.2.1, g.passed, g.walk.card] at h4
          simpa using h4
        simp only [lift, bind_tc_ok]
        step as ⟨b, hb⟩
        step as ⟨r, hr⟩
        have tk : (if r = 1#usize then do let i2 ← select.bit c; ok (T ||| i2) else ok T) ⦃ T' =>
            bits T' = if m.val % 2 = 1 then bits T ∪ {c.val} else bits T ⦄ := by
          split
          · step as ⟨b', hb'⟩
            rw [if_pos (by scalar_tac), bits_or, hb']
          · simp only [spec_ok]; rw [if_neg (by scalar_tac)]
        step with tk as ⟨T', hT'⟩
        step as ⟨m', hm'⟩
        step as ⟨p, hp⟩
        step as ⟨c', hc'⟩
        have hp' : bits p = nb a c.val := by
          rw [hp, nb]; congr 1; rw [getElem!_pos _ _ (by scalar_tac)]; congr 1; scalar_tac
        rw [bits_and_not, bits_and, bits_or, hb, hp'] at hc'
        refine ⟨⟨Function.update v (m.val + 1) c'.val, ?_⟩, by omega⟩
        rw [bits_or, hb, hT', hm']
        refine g.step hc (hc'.imp_right fun h => ⟨h.1, ?_⟩)
        have := (mem_bits.1 (mem_inter.1 (mem_sdiff.1 h.1).1).2).1
        omega
      · rename_i hc
        have hc : c.val = 0 := by scalar_tac
        simp only [spec_ok]
        exact ⟨v, hc ▸ g⟩
    · have := (mem_bits.1 hsL).1
      simp at h; omega
  step with loopspec as ⟨C, T, m, v, g⟩
  step as ⟨r, hr⟩
  have y := g.cycle hs.symm hs.loopless h2
  split
  · step as ⟨s', hs'⟩
    obtain ⟨h1, h3⟩ := hs'.resolve_left fun h => hne h.1
    have e : s'.val = s.val := le_antisymm (h3 _ hsL) (hsmin _ h1)
    have := mem_bits.1 h1
    step as ⟨b, hb⟩
    simp only [lift, bind_tc_ok, spec_ok]
    rw [if_pos (by scalar_tac)] at y
    simpa [bits_or, hb, e] using y
  · rw [if_neg (by scalar_tac)] at y
    simpa using y
@[step] theorem cycles_cover_spec (a : Std.Array U128 129#usize) (rest : U128) (hs : Simple a)
    (h2 : ∀ u ∈ bits rest, #(nb a u ∩ bits rest) = 2) :
    select.cycles_cover a rest ⦃ c => bits c ⊆ bits rest ∧ Covers a (bits rest) (bits c) ∧
      ∀ W, Covers a (bits rest) W → #(bits c) ≤ #W ⦄ := by
  unfold select.cycles_cover select.cycles_cover_loop
  refine loop.spec_decr_nat (fun x => #(bits x.2)) (fun x => Done (nb a) (bits rest) (bits x.2) (bits x.1)) _ _ _ ?_
    (by dsimp only; rw [bits_zero]; exact Done.start _ _)
  rintro ⟨U, L⟩ d
  dsimp only at d ⊢
  unfold select.cycles_cover_loop.body
  split
  · rename_i hL
    have hne : bits L ≠ ∅ := fun h => by simp [bits_eq_empty.1 h] at hL
    step with cycle_cover_spec a L hs hne (fun u hu => by rw [d.same hu, h2 u (d.sub hu)]) as ⟨C, T, y⟩
    simp only [lift, bind_tc_ok, spec_ok, bits_and_not, bits_or]
    refine ⟨d.step hs.symm h2 y, card_lt_card (sdiff_ssubset y.sub y.nonempty)⟩
  · rename_i hL
    have e : bits L = ∅ := bits_eq_empty.2 (by scalar_tac)
    rw [e] at d
    simp only [spec_ok]
    exact ⟨d.taken.trans sdiff_subset, fun u hu => d.covers u (by rwa [sdiff_empty]),
      fun W hW => (d.least W hW).trans (card_le_card inter_subset_left)⟩
end Refine.Moulin.Plan
