import Refine.MoulinMajorityFull.Proof.CircuitPureBase
open MoulinMajority
open _root_.Rust moulin_majority_full.circuit
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Classical

theorem halvings_spec (n : Usize) : circuit.halvings n ⦃ r => r.val = Nat.clog 2 n.val ⦄ := by
  unfold circuit.halvings circuit.halvings_loop
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => x.2.val + Nat.clog 2 x.1.val = Nat.clog 2 n.val ∧ x.2.val + x.1.val ≤ n.val)
    _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨l, c⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  unfold circuit.halvings_loop.body
  dsimp only
  split
  · have g : 1 < l.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨l', hl⟩
    step as ⟨c', hc⟩
    rw [Nat.clog_of_two_le (by omega) (by omega)] at h1
    have : l'.val = (l.val + 2 - 1) / 2 := by omega
    exact ⟨by rw [this]; omega, by omega, by omega⟩
  · rw [Nat.clog_of_right_le_one (by scalar_tac)] at h1
    exact (spec_ok _).2 h1
theorem segs_get (c : circuit.Comparisons) {i : ℕ} (h : i < c.lists.val.length) : (segsOf c).getD i [] = twos (c.lists.val[i]).val := by
  simp [segsOf, h]
@[step] theorem rounds_spec (c : circuit.Comparisons) : Comparisons.levels c ⦃ r => r.val = roundsLeft (segsOf c) ⦄ := by
  unfold Comparisons.levels Comparisons.levels_loop
  refine span_loop _ (fun k (s : Usize) => s.val = roundsLeft ((segsOf c).take k)) _ _ _ _ (by simp) (by simp [roundsLeft]) ?_ ?_
  · intro i it it' s _ hi e hs
    have hl : i.val < c.lists.val.length := by simpa using hi
    unfold Comparisons.levels_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    step with halvings_spec as ⟨r, hr⟩
    have : roundsLeft ((segsOf c).take (i.val + 1)) = max s.val r.val := by
      rw [List.take_add_one, hs, hr, hv]; simp [roundsLeft, segsOf, hl, twos]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [this]; scalar_tac⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [this]; scalar_tac⟩
  · intro it it' s e hs
    unfold Comparisons.levels_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp [segsOf])]⟩
@[step] theorem segments_spec (c : circuit.Comparisons) (i : Usize) (h : i.val < (segsOf c).length) :
    circuit.Comparisons.segments c i ⦃ r => twos r.val = (segsOf c).getD i.val [] ⦄ := by
  have hl : i.val < c.lists.val.length := by simpa [segsOf] using h
  unfold circuit.Comparisons.segments
  step as ⟨v, hv⟩
  rw [segs_get c hl, hv, deref_val]
@[step] theorem result_spec (c : circuit.Comparisons) (i : Usize) (h : ((segsOf c).getD i.val []).length = 1) :
    circuit.Comparisons.result c i ⦃ r => r.val = (((segsOf c).getD i.val []).headD 0).1 ⦄ := by
  have hl : i.val < c.lists.val.length := by
    by_contra q
    simp [segsOf, List.getElem?_eq_none (not_lt.1 q)] at h
  rw [segs_get c hl] at h ⊢
  unfold circuit.Comparisons.result
  step as ⟨v, hv⟩
  rw [← hv] at h ⊢
  have n : v.val.length = 1 := by simpa [twos] using h
  step
  step as ⟨w, w', hw⟩
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 n
  simp only [hz, List.getElem_cons_zero] at hw
  simp [twos, hz, ← hw]

theorem facs_drop {α : Type} {l : List (α × α)} {j : ℕ} (h : 2 * j + 1 < l.length) : facs (l.drop (2 * j)) =
    (l[2 * j].2, l[2 * j + 1].1) :: (if 2 * j + 2 = l.length then [] else [(l[2 * j].2, l[2 * j + 1].2)]) ++ facs (l.drop (2 * (j + 1))) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h, facs]
  simp only [List.drop_eq_nil_iff, show l.length ≤ 2 * j + 1 + 1 ↔ 2 * j + 2 = l.length by omega]; rfl
theorem facs_short {α : Type} : ∀ {l : List (α × α)}, l.length ≤ 1 → facs l = []
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h
theorem factors_spec (l : Slice (U32 × U32)) (xs ys : alloc.vec.Vec U32)
    (h : ∀ z ∈ facs (twos l.val), z.1 < 2 ^ 32 - 1 ∧ z.2 < 2 ^ 32 - 1)
    (n : xs.length + (facs (twos l.val)).length < 2 ^ 32 ∧ ys.length + (facs (twos l.val)).length < 2 ^ 32) :
    circuit.factors l xs ys ⦃ xs' ys' => nats xs'.val = nats xs.val ++ (facs (twos l.val)).map (·.1) ∧
      nats ys'.val = nats ys.val ++ (facs (twos l.val)).map (·.2) ⦄ := by
  unfold circuit.factors circuit.factors_loop
  step as ⟨k, hk⟩
  have hk : k.val = l.val.length / 2 := by simpa using hk
  have len : (twos l.val).length = l.val.length := by simp [twos]
  refine span_loop _ (fun j (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => ∃ pre, pre ++ facs ((twos l.val).drop (2 * j)) = facs (twos l.val) ∧
    nats s.1.val = nats xs.val ++ pre.map (·.1) ∧ nats s.2.val = nats ys.val ++ pre.map (·.2)) _ _ _ _ (by simp) ⟨[], by simp⟩ ?_ ?_
  · rintro j it it' ⟨a, b⟩ _ hj e ⟨pre, h1, h2, h3⟩
    have hj : 2 * j.val + 1 < l.val.length := by omega
    rw [facs_drop (len ▸ hj)] at h1
    have la := congrArg List.length h2
    have lb := congrArg List.length h3
    have lp := congrArg List.length h1
    simp only [nats_length, List.length_append, List.length_map, List.length_cons] at la lb lp
    have mem (z) (hz : z ∈ _) := h z (h1 ▸ List.mem_append_right pre hz)
    have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    unfold circuit.factors_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨pq, hp⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨pq', hp'⟩
    obtain ⟨p, q⟩ := pq
    obtain ⟨p', q'⟩ := pq'
    have e0 : (twos l.val)[2 * j.val]'(by omega) = (p.val, q.val) := by simp [twos, ← hi, ← hp]
    have e1 : (twos l.val)[2 * j.val + 1]'(by omega) = (p'.val, q'.val) := by simp [twos, ← hi1, ← hi2, ← hp']
    rw [e0, e1, len] at h1 mem
    have m0 := (mem _ (.head _)).1
    step as ⟨w, hw⟩
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    split
    · next c =>
      have c : 2 * j.val + 2 ≠ l.val.length := by scalar_tac
      rw [if_neg c] at h1 mem
      rw [if_neg (len ▸ c), List.length_singleton] at lp
      have m1 := (mem (q.val, q'.val) (by simp)).2
      have : a1.val.length < Usize.max := by simp [ha1] at *; omega
      have : b1.val.length < Usize.max := by simp [hb1] at *; omega
      step as ⟨a2, ha2⟩
      step as ⟨w1, hw1⟩
      step as ⟨b2, hb2⟩
      exact ⟨_, rfl, pre ++ [(q.val, p'.val), (q.val, q'.val)], by simpa using h1, by simp_all [nats], by simp_all [nats]⟩
    · next c =>
      have c : 2 * j.val + 2 = l.val.length := by scalar_tac
      rw [if_pos c] at h1
      exact (spec_ok _).2 ⟨_, rfl, pre ++ [(q.val, p'.val)], by simpa using h1, by simp_all [nats], by simp_all [nats]⟩
  · rintro it it' ⟨a, b⟩ e ⟨pre, h1, h2, h3⟩
    unfold circuit.factors_loop.body
    simp only [e, bind_tc_ok]
    rw [facs_short (by simp only [List.length_drop]; omega), List.append_nil] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1 ▸ ⟨h2, h3⟩⟩
@[step] theorem round_loop0_spec (c : circuit.Comparisons) (h : ∀ z ∈ (segsOf c).flatMap facs, z.1 < 2 ^ 32 - 1 ∧ z.2 < 2 ^ 32 - 1)
    (n : ((segsOf c).flatMap facs).length < 2 ^ 32) :
    Comparisons.level_loop0 ⟨0#usize, c.lists.len⟩ c.lists (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) ⦃ xs ys =>
      nats xs.val = ((segsOf c).flatMap facs).map (·.1) ∧ nats ys.val = ((segsOf c).flatMap facs).map (·.2) ⦄ := by
  unfold Comparisons.level_loop0
  refine span_loop _ (fun j (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => nats s.1.val = (((segsOf c).take j).flatMap facs).map (·.1) ∧
    nats s.2.val = (((segsOf c).take j).flatMap facs).map (·.2)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro j it it' ⟨a, b⟩ _ hj e ⟨h2, h3⟩
    have hl : j.val < c.lists.val.length := by simpa using hj
    have t : ((segsOf c).take (j.val + 1)).flatMap facs = ((segsOf c).take j.val).flatMap facs ++ facs (twos (c.lists.val[j.val]).val) := by
      rw [List.take_add_one]; simp [segsOf, hl]
    have sub : (segsOf c).flatMap facs = ((segsOf c).take (j.val + 1)).flatMap facs ++ ((segsOf c).drop (j.val + 1)).flatMap facs := by
      rw [← List.flatMap_append, List.take_append_drop]
    have la := congrArg List.length h2
    have lb := congrArg List.length h3
    rw [sub, t] at h n
    simp only [nats_length, List.length_append, List.length_map] at la lb n
    unfold Comparisons.level_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    rw [← hv, ← deref_val] at h n t
    step with factors_spec v.deref a b (fun z hz => h z (List.mem_append_left _ (List.mem_append_right _ hz)))
      ⟨by simp only [alloc.vec.Vec.length]; omega, by simp only [alloc.vec.Vec.length]; omega⟩ as ⟨a', b', ha, hb⟩
    exact ⟨_, rfl, by rw [ha, t, h2, List.map_append], by rw [hb, t, h3, List.map_append]⟩
  · rintro it it' ⟨a, b⟩ e ⟨h2, h3⟩
    unfold Comparisons.level_loop0.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [segsOf])] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h2, h3⟩
end Refine.MoulinMajorityFull.Circ
