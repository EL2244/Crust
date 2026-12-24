import Refine.MoulinMajority.Proof.Select.Take
open MoulinMajority.Check
/-! # widen -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset

theorem per_per : ∀ m < 66, 2 ≤ m → 0 < ceilDiv 256 m ∧ 2 ≤ ceilDiv 256 (ceilDiv 256 m) ∧ ceilDiv 256 (ceilDiv 256 m) ≤ m := by decide +kernel
theorem widen_spec (P : select.Selector) (k : select.Pick) (hf : P.f.val ≤ 64) (hA : k.allowed.val.length ≤ 128)
    (hw : k.parties.val.length ≤ k.allowed.val.length) :
    select.Selector.widen P k ⦃ r => let w := k.parties.val.length; let f := P.f.val
      let most := (k.allowed.val.length + 1 - 2 * f) / 2; let c := ceilDiv 256 (ceilDiv 256 most)
      if f < 3 ∨ most < 2 then r.1.val = k.parties.val ∧ r.2.1.val = 0 ∧ r.2.2.val = 0
        else r.1.val = k.allowed.val.take (max w (2 * (f + c) - 1)) ∧ r.2.1.val = c ∧ r.2.2.val = w ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have len : (alloc.vec.Vec.len k.allowed).val = k.allowed.val.length := by simp
  have lw : (alloc.vec.Vec.len k.parties).val = k.parties.val.length := by simp
  unfold select.Selector.widen
  dsimp only
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (Pₘ := fun m : Usize => m.val = (k.allowed.val.length + 1 - 2 * P.f.val) / 2) (by
    split_ifs with c
    · simp only [spec_ok]; scalar_tac
    · step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨d, ed⟩
      step as ⟨g, eg⟩
      scalar_tac) fun m hm => ?_
  have plain : (do
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 k.parties
      ok (v, 0#usize, 0#usize)) ⦃ r => r.1.val = k.parties.val ∧ r.2.1.val = 0 ∧ r.2.2.val = 0 ⦄ := by
    obtain ⟨c, ec, hc⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := k.parties.slice) fun _ _ => rfl)
    rw [show alloc.vec.CloneVec.clone core.clone.CloneU8 k.parties = ok k.parties by simp [alloc.vec.CloneVec.clone, ec, ← hc], bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
  rw [← hm]
  by_cases c1 : P.f < 3#usize
  · rw [if_pos c1]; exact spec_mono plain fun r u => by rw [if_pos (.inl c1)]; exact u
  rw [if_neg c1]
  by_cases c2 : m < 2#usize
  · rw [if_pos c2]; exact spec_mono plain fun r u => by rw [if_pos (.inr c2)]; exact u
  rw [if_neg c2]
  have no : ¬ (P.f.val < 3 ∨ m.val < 2) := fun u => u.elim c1 c2
  obtain ⟨p1, p2, p3⟩ := per_per m.val (by omega) (by omega)
  step as ⟨i4, e4⟩
  have e4 : i4.val = ceilDiv 256 m.val := e4
  step as ⟨c, ek⟩
  have ek : c.val = ceilDiv 256 (ceilDiv 256 m.val) := e4 ▸ ek
  have km : c.val ≤ m.val ∧ 2 ≤ c.val ∧ m.val ≤ 65 := by omega
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨x, ex⟩
  refine spec_bind (Pₘ := fun y : Usize => y.val = max k.parties.val.length x.val) (by
    split_ifs with u
    · simp only [spec_ok]; scalar_tac
    · step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨d, ed⟩
      scalar_tac) fun y hy => ?_
  have cl : y.val ≤ k.allowed.val.length := by omega
  step as ⟨s, hs⟩
  refine spec_bind (vec_of_spec _ (fun _ => rfl) s) fun v hv => (spec_ok _).2 ?_
  rw [if_neg no]
  refine ⟨?_, ek, lw⟩
  rw [hv, hs, hy, ← ek, show x.val = 2 * (P.f.val + c.val) - 1 by omega]; simp [List.slice]

/-- widen gives the game's set, packing count and holders. -/
theorem widens : Widens := by
  intro G ρ n t σ attempts P k R h g
  obtain ⟨z1, z2, z3, -, -, z6, z7, z8⟩ := h.sizes
  obtain ⟨a1, a2, a3, a4⟩ := g.allowed
  have nd : k.allowed.val.Nodup := List.Nodup.of_map UScalar.val (show (nums k.allowed.val).Nodup from (List.pairwise_cons.1 a2).2.imp ne_of_lt)
  have al := a1.length_le nd
  have pre : k.parties.val <+: k.allowed.val := by
    rw [a4]; split_ifs
    exacts [List.prefix_rfl, List.take_prefix _ _]
  refine spec_mono (widen_spec P k (by omega) (by omega) pre.length_le) ?_
  rintro ⟨v, x, w⟩ e2
  have f : G.f ρ = P.f.val := by rw [z3, R.f_eq]
  have ls (l : List U8) : (partiesOf σ l).length = l.length := List.length_map _
  simp only [MoulinMajority.Selector.widen, planner, ls, f] at e2 ⊢
  split_ifs at e2 with c
  · rw [if_pos c, e2.1, e2.2.1, e2.2.2]
    exact ⟨rfl, List.prefix_rfl, pre, rfl⟩
  · rw [if_neg c, e2.1, e2.2.1, e2.2.2]
    exact ⟨List.map_take, List.prefix_take_iff.2 ⟨pre, le_max_left _ _⟩, List.take_prefix _ _, rfl⟩

end Refine.Moulin.Plan
