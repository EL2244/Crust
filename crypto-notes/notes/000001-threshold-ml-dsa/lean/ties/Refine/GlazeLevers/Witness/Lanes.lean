import Refine.GlazeLevers.Witness.Coin
import Refine.GlazeLevers.Proof.Lanes
/-! # Idle lanes meet their reading, and the code takes a round -/
noncomputable section
namespace Refine.GlazeLevers.Idle
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers
open Glaze (F Words64)
open Lay (small small_fits)

theorem rep_at {α} [Inhabited α] (n : ℕ) (a : α) {i} (h : i < n) : (List.replicate n a)[i]! = a := by
  rw [getElem!_pos (List.replicate n a) i (by simpa using h), List.getElem_replicate]
theorem rep_rel {α β} {R : α → β → Prop} {a b} (h : R a b) : ∀ n, List.Forall₂ R (List.replicate n a) (List.replicate n b)
  | 0 => .nil
  | n + 1 => .cons h (rep_rel h n)
/-- An idle lane: no form, each place 0, all factors 0. -/
def idle : Lane := ⟨.replicate 44 [], .replicate 44 0, .replicate 45 0, 0⟩
def idles : Lanes := ⟨0, 0, .replicate 5 idle⟩
theorem idles_fit : idles.Fits small := by
  refine ⟨by decide, by decide, rfl, fun x hx => ?_⟩
  rw [List.eq_of_mem_replicate hx]
  refine ⟨rfl, rfl, rfl, fun i hi => ?_, fun f hf => ?_⟩
  · rw [List.eq_of_mem_replicate hi]; decide
  · rw [List.eq_of_mem_replicate hf]; simp
/-- Some value of the code is read as these lanes, so the premise of shares and claims can be met, by lanes that test no square and no opening. -/
theorem lanes_met (w : Words64) [Ext] : ∃ x, LanesIs x small idles := by
  have big := usize_big
  have m1 : MoulinUnaided.Word (16476570255360#u64 : U64) (-1 : F) := by show (16476570255360 : ℕ) = (-1 : ZMod 16476570255361).val; decide +kernel
  have lt (l) (hl : l < 5) : small.spare 0 l 0 < 2 ^ 20 := by
    have := Layout.Good.spare_lt (L := small) ⟨small_fits, Lay.small_real.symm⟩ (g := 0) (l := l) (i := 0) (by decide) hl (by decide)
    have := (Lay.values_le small_fits).2.1; omega
  let u (l : ℕ) : Usize := ⟨BitVec.ofNat _ (small.spare 0 l 0)⟩
  have hu (l) (hl : l < 5) : (u l).val = small.spare 0 l 0 := by
    have := lt l hl
    show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have : UScalarTy.numBits .Usize = 64 := w
    rw [this]; omega
  let lane : claims.Lane := ⟨.from (.replicate 44 (.from [] (by simp))) (by simp; omega), .from (.replicate 44 0#usize) (by simp; omega), .from (.replicate 45 0#u64) (by simp; omega), 0#u64⟩
  refine ⟨⟨0#usize, 0#usize, .from ((List.range 5).flatMap fun l => List.replicate 44 (.from [(u l, 16476570255360#u64)] (by simp; omega))) (by simp; omega),
    .from (.replicate 5 lane) (by simp; omega)⟩, ⟨rfl, rfl⟩, ?_, ?_, idles_fit⟩
  · have e : idles.differences small = (List.range 5).flatMap fun l => List.replicate 44 [(small.spare 0 l 0, -1)] := by
      unfold Lanes.differences
      refine List.flatMap_congr fun l hl => ?_
      have hl := List.mem_range.1 hl
      have : idles.lanes[l]! = idle := rep_at 5 idle hl
      rw [this, show small.squares = 44 from rfl, List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      have hs := List.mem_range.1 hs
      rw [show idle.place[s]! = 0 from rep_at 44 0 hs, show idle.forms[s]! = [] from rep_at 44 [] hs]; rfl
    rw [e]
    simp only [alloc.vec.Vec.from_val]
    refine List.rel_flatMap (R := fun a b => a = b ∧ a < 5) (List.forall₂_same.2 fun l hl => ⟨rfl, List.mem_range.1 hl⟩) ?_
    rintro l _ ⟨rfl, hl⟩
    refine rep_rel ?_ 44
    simp only [alloc.vec.Vec.from_val]
    exact .cons ⟨hu l hl, m1⟩ .nil
  · simp only [alloc.vec.Vec.from_val]
    refine rep_rel ⟨?_, ?_, ?_, ?_⟩ 5
    · simp only [lane, alloc.vec.Vec.from_val]
      refine rep_rel ?_ 44
      simp only [alloc.vec.Vec.from_val]; exact .nil
    · simp only [lane, alloc.vec.Vec.from_val, nats, List.map_replicate]; rfl
    · simp only [lane, alloc.vec.Vec.from_val, MoulinUnaided.Wire.Holding, nats, idle, List.map_replicate]; rfl
    · rfl
/-- On the laws, the code takes its own shares as the sums in each due round. -/
theorem takes [Ext] (K : Program.Laws) {p s} (h : ProgramIs p s) (hr : s.round ≤ s.L.rounds) :
    ∃ v p', p.next = ok (some v) ∧ p.take (alloc.vec.Vec.deref v) = ok p' ∧ ProgramIs p' (s.take (s.next.getD [])) := by
  obtain ⟨r, e, k⟩ := spec_imp_exists (K.next h)
  have n : ∃ x, s.next = some x := ⟨_, if_neg (by omega)⟩
  obtain ⟨x, hx⟩ := n
  rw [hx] at k
  cases k with
  | some k =>
    obtain ⟨p', e', k'⟩ := spec_imp_exists (K.take (sums := alloc.vec.Vec.deref _) h hr (by simpa [alloc.vec.Vec.deref] using k.1) k.2)
    exact ⟨_, p', e, e', by rw [hx]; exact k'⟩

end Refine.GlazeLevers.Idle
