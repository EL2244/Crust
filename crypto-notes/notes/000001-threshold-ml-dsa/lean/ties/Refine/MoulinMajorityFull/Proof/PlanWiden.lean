import Refine.MoulinMajorityFull.Proof.PlanSpec
import Refine.MoulinMajorityFull.Proof.PlanTake
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

theorem per_per : ∀ m < 66, 2 ≤ m → 0 < ceilDiv 256 m ∧ 2 ≤ ceilDiv 256 (ceilDiv 256 m) ∧ ceilDiv 256 (ceilDiv 256 m) ≤ m := by decide +kernel
theorem widen_spec (f least : Usize) (A : Slice U8) (wide : Bool) (hf : f.val ≤ 64) (hA : A.val.length ≤ 128) (hl : least.val ≤ A.val.length) :
    packed.widen.widen f least A wide ⦃ r => let w := if wide = true then A.val.length else least.val
      let most := (A.val.length + 1 - 2 * f.val) / 2; let k := ceilDiv 256 (ceilDiv 256 most)
      r.2.2.val = w ∧ if f.val < 3 ∨ most < 2 then r.1.val = A.val.take w ∧ r.2.1.val = 1
        else r.1.val = A.val.take (max w (2 * (f.val + k) - 1)) ∧ r.2.1.val = k ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have len : A.len.val = A.val.length := by simp
  unfold packed.widen.widen
  refine spec_bind (Pₘ := fun w : Usize => w.val = if wide = true then A.val.length else least.val) (by split_ifs <;> simp) fun w hw => ?_
  have wl : w.val ≤ A.val.length := by rw [hw]; split_ifs <;> omega
  refine spec_bind (Pₘ := fun x : Usize => x.val = w.val) (by
    split_ifs with c
    · simp
    · simp only [spec_ok]; scalar_tac) fun kp hk => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  refine spec_bind (Pₘ := fun m : Usize => m.val = (A.val.length + 1 - 2 * f.val) / 2) (by
    split_ifs with c
    · simp only [spec_ok]; scalar_tac
    · step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨d, ed⟩
      step as ⟨g, eg⟩
      scalar_tac) fun m hm => ?_
  have plain : (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) A { «end» := kp }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      ok (v, 1#usize, w)) ⦃ r => r.2.2.val = w.val ∧ r.1.val = A.val.take w.val ∧ r.2.1.val = 1 ⦄ := by
    step as ⟨s, hs⟩
    refine spec_bind (vec_of_spec _ (fun _ => rfl) s) fun v hv => (spec_ok _).2 ⟨rfl, ?_, rfl⟩
    rw [hv, hs, hk]; simp [List.slice]
  rw [← hw, ← hm]
  by_cases c1 : f < 3#usize
  · rw [if_pos c1]; exact spec_mono plain fun r u => ⟨u.1, by rw [if_pos (.inl c1)]; exact u.2⟩
  rw [if_neg c1]
  by_cases c2 : m < 2#usize
  · rw [if_pos c2]; exact spec_mono plain fun r u => ⟨u.1, by rw [if_pos (.inr c2)]; exact u.2⟩
  rw [if_neg c2]
  have no : ¬ (f.val < 3 ∨ m.val < 2) := fun u => u.elim c1 c2
  obtain ⟨p1, p2, p3⟩ := per_per m.val (by omega) (by omega)
  unfold packed.widen.per
  step as ⟨i4, e4⟩
  have e4 : i4.val = ceilDiv 256 m.val := e4
  step as ⟨k, ek⟩
  have ek : k.val = ceilDiv 256 (ceilDiv 256 m.val) := e4 ▸ ek
  have km : k.val ≤ m.val ∧ 2 ≤ k.val ∧ m.val ≤ 65 := by omega
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨x, ex⟩
  refine spec_bind (Pₘ := fun c : Usize => c.val = max w.val x.val) (by split_ifs <;> simp only [spec_ok] <;> scalar_tac) fun c hc => ?_
  have cl : c.val ≤ A.val.length := by omega
  step as ⟨s, hs⟩
  refine spec_bind (vec_of_spec _ (fun _ => rfl) s) fun v hv => (spec_ok _).2 ⟨rfl, ?_⟩
  rw [if_neg no]
  refine ⟨?_, ek⟩
  rw [hv, hs, hc, ← ek, show x.val = 2 * (f.val + k.val) - 1 by omega]; simp [List.slice]

theorem widens : Widens := by
  intro G ρ n t σ tries P k R h g
  obtain ⟨z1, z2, z3, -, -, z6, z7, z8⟩ := h.sizes
  obtain ⟨a1, a2, a3, a4⟩ := g.allowed
  have nd : k.allowed.val.Nodup := List.Nodup.of_map UScalar.val (show (nums k.allowed.val).Nodup from (List.pairwise_cons.1 a2).2.imp ne_of_lt)
  have al := a1.length_le nd
  unfold plan.Plan.widen
  refine spec_mono (widen_spec P.f P.t k.allowed.deref k.wide (by omega) (by rw [deref_val]; omega) (by rwa [deref_val])) ?_
  rintro ⟨v, x, w⟩ ⟨e1, e2⟩
  simp only [deref_val, g.wide] at e1 e2
  have sl : k.parties.val.length = if P.wide = true then k.allowed.val.length else P.t.val := by rw [a4]; split_ifs <;> simp [a3]
  have st : k.parties.val = k.allowed.val.take k.parties.val.length := by
    rw [sl]; conv_lhs => rw [a4]
    split_ifs <;> simp
  have pre : k.parties.val <+: k.allowed.val := by rw [st]; exact List.take_prefix _ _
  rw [← sl] at e1 e2
  have f : G.f ρ = P.f.val := by rw [z3, R.f_eq]
  have ls (l : List U8) : (partiesOf σ l).length = l.length := List.length_map _
  simp only [MoulinMajority.Selector.widen, selector, ls, f, e1]
  split_ifs at e2 with c
  · rw [if_pos c, e2.1, ← st, if_pos e2.2]
    exact ⟨rfl, List.prefix_rfl, pre, trivial, rfl⟩
  · have := (per_per ((k.allowed.val.length + 1 - 2 * P.f.val) / 2) (by omega) (by omega)).2.1
    rw [if_neg c, e2.1, if_neg (by omega), e2.2]
    exact ⟨List.map_take, List.prefix_take_iff.2 ⟨pre, le_max_left _ _⟩, List.take_prefix _ _, trivial, rfl⟩

end Refine.MoulinMajorityFull.Plan
