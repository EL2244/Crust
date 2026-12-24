import Refine.MoulinHelped.Proof.Select.Pick
open MoulinHelped
/-! # One pick -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset
variable {G : Setup} {ρ n t attempts : ℕ} {σ : ℕ → Party G}

/-- One pick takes the game's step or stops on a hard graph. -/
theorem pick_once_spec (R : Committee G ρ n t σ) (P : select.Selector) (h : Sound n t (G.f ρ) attempts P) (a₀ : List (Party G)) :
    select.Selector.pick_once P ⦃ o P' => Once ρ σ a₀ n t attempts P o P' ⦄ := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, -⟩ := h.sizes
  have s1 : Indexed 128 (alloc.vec.Vec.deref P.named).val := deref_val _ ▸ h.named.1.mono z8
  have s2 : Indexed 128 (alloc.vec.Vec.deref P.queue).val := deref_val _ ▸ h.queue.1.mono z8
  have s3 : Indexed 128 (alloc.vec.Vec.deref P.suspects).val := deref_val _ ▸ h.suspects.1.mono z8
  have s4 : Plain 128 (alloc.vec.Vec.deref P.pairs).val := deref_val _ ▸ h.pairs.1.mono z8
  have l1 := h.named.1.length_le h.named.2
  have l2 := h.queue.1.length_le h.queue.2
  have few {l : List (U8 × U8)} (hl : Plain 128 l) : (spaced l).length ≤ 64 := by
    have h1 := hl.sub (spaced_sublist l).subset
    have := card_le_card h1.endsOf_subset
    rw [h1.card_endsOf (spaced_pairwise l)] at this; simp at this; omega
  unfold select.Selector.pick_once
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨m, em⟩
  step as ⟨c, ec⟩
  step as ⟨v, ev⟩
  have s5 : Plain 128 (alloc.vec.Vec.deref v).val := by rw [deref_val, ev]; exact s4.sub (amongL_sublist _ _).subset
  step as ⟨v1, ev1⟩
  have l3 := few s5
  have l4 := card_bits m
  rw [← ev1] at l3
  step as ⟨marks, emk⟩
  step as ⟨b, eb⟩
  simp only [deref_val] at e1 e2 e4 ev ev1
  have hm : bits m = (nums P.named.val).toFinset ∪ (nums P.queue.val).toFinset ∪ (nums P.suspects.val).toFinset := by rw [bits_or_of em, bits_or_of e3, e1, e2, e4]
  refine spec_bind (Pₘ := fun x : alloc.vec.Vec U8 × Bool => (x.1.val, x.2) =
    if P.suspects.val ≠ [] ∧ min P.f.val (n - t) / 2 < #(bits m) + (spaced (amongL P.pairs.val (bits m))).length then ([], true)
      else (P.suspects.val, P.wide)) ?_ ?_
  · by_cases hb : b = true
    · rw [if_pos hb]; simp [eb] at hb; simp [hb]
    rw [if_neg hb]
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    have : marks > i8 ↔ min P.f.val (n - t) / 2 < #(bits m) + (spaced (amongL P.pairs.val (bits m))).length := by
      rw [← ev, ← ev1, ← ec, gt_iff_lt, UScalar.lt_equiv, emk, e8, e7]; simp [e6, z1, z2]
    have hs : P.suspects.val ≠ [] := by simpa [eb] using hb
    by_cases hc : marks > i8
    · rw [if_pos hc, spec_ok, if_pos ⟨hs, this.1 hc⟩]; rfl
    · rw [if_neg hc, spec_ok, if_neg fun x => hc (this.2 x.2)]
  rintro ⟨v2, b1⟩ h1
  dsimp only at h1 ⊢
  refine spec_bind (Pₘ := fun b2 : Bool => b2 = (b1 && decide (2 * P.named.val.length < P.f.val))) ?_ fun b2 h2 => ?_
  · split_ifs with hb
    · step as ⟨i7, e7⟩
      simp [hb, UScalar.lt_equiv, e7]
    · simp [hb]
  have hv2 : v2.val = [] ∨ v2.val = P.suspects.val := by split_ifs at h1 <;> simp [(Prod.mk.inj h1).1]
  have e := prep_eq (a := a₀) R h hm h1 h2
  set Q : select.Selector := { P with suspects := v2, wide := b2, bounded := false } with hQ'
  have hQ : Sound n t (G.f ρ) attempts Q := ⟨h.sizes, h.named, h.queue, by
    rcases hv2 with x | x <;> simp only [hQ', x]; exacts [⟨by simp [Indexed], .nil⟩, h.suspects], h.pairs, h.matched, h.few⟩
  have s6 : Indexed 128 (alloc.vec.Vec.deref v2).val := deref_val _ ▸ hQ.suspects.1.mono z8
  have stop (hw : 12 < depth (amongL P.pairs.val (nums P.named.val).toFinset) (n - t)) : select.Selector.stop Q ⦃ o P' => Once ρ σ a₀ n t attempts P o P' ⦄ :=
    (spec_ok _).2 ⟨⟨hQ.sizes, hQ.named, hQ.queue, hQ.suspects, hQ.pairs, hQ.matched, hQ.few⟩, by simp, fun _ => ⟨rfl, e, lt_min_iff.1 hw⟩, by simp⟩
  step as ⟨spare, es⟩
  step as ⟨a5, e5⟩
  step as ⟨a6, e6⟩
  step as ⟨out, eo⟩
  simp only [deref_val] at e5 e6
  have eo' : bits out = (nums P.named.val).toFinset ∪ (nums v2.val).toFinset := by rw [bits_or_of eo, e5, e6]
  have ho : bits out ⊆ Icc 1 n := eo' ▸ union_subset h.named.1.nums_subset hQ.suspects.1.nums_subset
  refine spec_bind (leave_spec R z8 (planner σ Q a₀) _ _ spare out P.work (by rw [deref_val]; rfl) (deref_val _ ▸ h.pairs.1)
    (deref_val _ ▸ h.queue.1) ho (by omega) (by omega)) ?_
  rintro ⟨o, w⟩ ⟨w1, w2, w3⟩
  have es' : spare.val = n - t := by omega
  have big (x : 2 ^ 22 < 193 * 2 ^ (depth (amongL P.pairs.val (bits out)) spare.val + 1)) :
      12 < depth (amongL P.pairs.val (nums P.named.val).toFinset) (n - t) := by
    by_contra y
    have := depth_le (amongL_anti P.pairs.val (eo' ▸ subset_union_left : (nums P.named.val).toFinset ⊆ bits out)) es'.le
    have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_succ (not_lt.1 y)); omega
  have w4 : P.queue.val.length * 2 ^ (depth (amongL P.pairs.val (bits out)) spare.val + 1) ≤ 128 * 2 ^ (depth (amongL P.pairs.val (bits out)) spare.val + 1) := Nat.mul_le_mul_right _ (by omega)
  simp only [deref_val] at w2 w3
  rcases o with _ | out1
  · exact stop (big (by dsimp only at w3; omega))
  obtain ⟨o1, o2, o3⟩ := w3
  have hout (z : Search G) : (planner σ Q a₀).outOf ρ z = (bits out1).image σ := by
    rw [← o3 z, Selector.outOf, R.places_eq, es', eo', image_union, ← partiesOf_toFinset, ← partiesOf_toFinset, ← List.toFinset_append,
      Nat.cast_sub z7]; rfl
  have none' (x : Q.stuck = true ∨ ∀ j ≤ (spaced (amongL P.pairs.val (bits out1))).length,
      Misses (amongL P.pairs.val (bits out1)) (spaced (amongL P.pairs.val (bits out1))) (n - t - #(bits out1)) j) :
      Once ρ σ a₀ n t attempts P none Q := ⟨hQ, by simp, by simp [hQ'], fun _ => ⟨textSearch, by
    rw [Option.elim_none, e]
    refine pick_none _ (e ▸ hout _) (x.imp (fun y => by rw [← e]; exact y) fun y j hj => ?_)
    rw [← e] at hj ⊢
    refine R.cand_none _ rfl h.pairs.1 o1 (y j ?_)
    rwa [show (planner σ Q a₀).disputes = pairsOf σ P.pairs.val from rfl, R.among_pairsOf h.pairs.1 o1,
      R.apart_pairsOf (h.pairs.1.sub (amongL_sublist _ _).subset), pairsOf_length] at hj⟩⟩
  rw [uncurry_apply_pair]; dsimp only
  split_ifs with hst
  · exact (spec_ok _).2 (none' (.inl hst))
  step as ⟨l, el⟩
  have s7 : Plain 128 (alloc.vec.Vec.deref l).val := by rw [deref_val, el]; exact s4.sub (amongL_sublist _ _).subset
  step as ⟨d, ed⟩
  have l5 := few s7
  have s8 : Plain 128 (alloc.vec.Vec.deref d).val := by rw [deref_val, ed]; exact s7.sub (spaced_sublist _).subset
  simp only [deref_val] at el ed l5
  step as ⟨i8, e8⟩
  step as ⟨o', eo2⟩
  rcases o' with _ | places
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    exact (spec_ok _).2 (none' (.inr fun j _ W _ => by dsimp only at eo2; omega))
  dsimp only at eo2
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (widest_spec _ _ places w s7 s8 (by rw [deref_val, ed]; exact l5) (by omega) (by omega)) ?_
  rintro ⟨⟨j, cv⟩, w'⟩ hw
  have ep : (places.val : ℤ) = n - t - #(bits out1) := by omega
  simp only [uncurry'_pair, deref_val, ed, ep] at hw
  cases cv with
  | Over => exact (spec_ok _).2 (none' (.inr (el ▸ hw)))
  | Unknown =>
    have : 2 ^ (depth l.val places.val + 1) ≤ 2 ^ (depth (amongL P.pairs.val (bits out)) spare.val + 1) :=
      depth_le (el ▸ amongL_anti _ o2) (by omega)
    exact stop (big (by dsimp only at hw w1 w2; omega))
  | Found U =>
    obtain ⟨u1, u2, u3, u4, u5⟩ := hw
    simp only [uncurry_apply_pair]
    step as ⟨wh, ew⟩
    have ew' : wh.val = (spaced l.val).take j.val := by rw [← ed]; simpa [List.slice] using ew
    have s9 : Plain 128 wh.val := ew' ▸ (deref_val l ▸ s7).sub ((List.take_sublist _ _).trans (spaced_sublist _)).subset
    have l6 : wh.val.length = j.val := by rw [ew', List.length_take]; omega
    have hc : Q.t.val ≤ #(Icc 1 Q.n.val \ (bits out1 ∪ bits U ∪ endsOf wh.val)) := by
      have := le_card_sdiff (bits out1 ∪ bits U ∪ endsOf wh.val) (Icc 1 P.n.val)
      have := card_union_le (bits out1 ∪ bits U) (endsOf wh.val)
      have := card_union_le (bits out1) (bits U)
      have := s9.card_endsOf (ew' ▸ (spaced_pairwise _).sublist ((List.take_sublist _ _).map _))
      simp only [Nat.card_Icc, hQ'] at *; omega
    refine spec_bind (plan_take_spec Q out1 U wh _ (z1 ▸ z8) s9 (by omega) s7 (by rwa [deref_val, ew']) hc) ?_
    rintro ⟨k, P'⟩ ⟨t1, ⟨M, t2, t3, t4, t5⟩, t6, t7, t8⟩
    simp only [deref_val, ew'] at t2 t3 t6
    exact (spec_ok _).2 (once_take R hQ e rfl (by simpa using hst) o1 ((eo' ▸ subset_union_right).trans o2) hout el u1 (by omega) u3 u4 u5
      t1 t2 t3 t4 t5 (by simpa only [hQ', z1, z2] using t6) (by simpa only [hQ', z4] using t7) t8)
end Refine.Helped.Plan
