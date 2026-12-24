import Refine.GlazeLasting.Proof.Coin.Tape.Forms
import Refine.GlazeLasting.Proof.Coin.Tape.Halves
/-! # The products of the comb, and the rounds -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting ControlFlow
open Glaze (F)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)

def pairList : List (ℕ × ℕ × ℕ) := [(3, 2, 1), (5, 4, 1), (6, 4, 2), (9, 8, 1), (10, 8, 2), (12, 8, 4)]
def joinList : List (ℕ × ℕ × ℕ) := [(7, 4, 3), (11, 8, 3), (13, 8, 5), (14, 8, 6), (15, 5, 10)]
def onCell (a : ℕ) (x : ℕ × ℕ × ℕ) : Times := and (a + x.2.1) (a + x.2.2) (a + x.1)
theorem pair_at (first p : Usize) (hf : first.val ≤ 64) (hp : p.val < 6) :
    (do let i ← Array.index_usize program.PAIRS p; program.pair first i) ⦃ r => TimesIs r (onCell first.val pairList[p.val]!) ⦄ := by
  have all : ∀ p < 6, (program.PAIRS.val[p]!).val = pairList[p]!.1 ∧ 1 ≤ pairList[p]!.1 ∧ pairList[p]!.1 ≤ 16 ∧
      pairList[p]!.1 &&& (pairList[p]!.1 - 1) = pairList[p]!.2.1 ∧ ∃ k < 4, pairList[p]!.2.2 = 2 ^ k ∧
      (List.range 32).findIdx pairList[p]!.1.testBit = k ∧ (List.range 64).findIdx pairList[p]!.1.testBit = k := by
    unfold program.PAIRS; decide +kernel
  obtain ⟨a, b, c, d, k, hk, e, f⟩ := all _ hp
  step as ⟨i, hi⟩
  have : i.val = pairList[p.val]!.1 := by rw [← a, hi, getElem!_pos]
  exact spec_mono (pair_spec first i hf (x := pairList[p.val]!.2.1) (k := k) (by omega) (this ▸ d) (this ▸ f) hk) fun r hr => by
    rw [onCell, e, ← this]; exact hr
theorem take_map {β : Type} (f : ℕ × ℕ × ℕ → β) (l : List (ℕ × ℕ × ℕ)) (n : ℕ) (h : n ≤ l.length) :
    (List.range' 0 (n - 0)).flatMap (fun p => [f l[p]!]) = (l.take n).map f := by
  rw [flatMap_one]
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp at h1
  simp [show i < l.length by omega]
variable (out : alloc.vec.Vec program.Times) {w} (ho : List.Forall₂ TimesIs out.val w) (hw : w.length ≤ 64)
include ho hw
theorem low_pairs : program.points_loop0 ⟨0#usize, 3#usize⟩ out ⦃ r => List.Forall₂ TimesIs r.val (w ++ (pairList.take 3).map (onCell 23)) ⦄ := by
  unfold program.points_loop0
  refine spec_mono (push_loop TimesIs (fun p => [onCell 23 pairList[p]!]) _ _ _ _ w (by simp) ho (by simp) (by simp; omega) ?_ ?_) fun r hr =>
    take_map _ pairList 3 (by decide) ▸ hr
  · intro i it it' v u _ hi n hv hl
    simp only [program.points_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    rw [← bind_assoc]
    refine spec_bind (pair_at program.LOW i (by simp) (by scalar_tac)) fun t ht => ?_
    exact spec_bind (push_one hv hl (low_val ▸ ht)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop0.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem high_pairs (b : Usize) (hb : b.val ≤ 6) :
    program.points_loop1 ⟨0#usize, b⟩ out ⦃ r => List.Forall₂ TimesIs r.val (w ++ (pairList.take b.val).map (onCell 31)) ⦄ := by
  obtain ⟨hi', eh, vh⟩ := spec_imp_exists high_spec
  unfold program.points_loop1
  refine spec_mono (push_loop TimesIs (fun p => [onCell 31 pairList[p]!]) _ _ _ _ w (by simp) ho (by simp) (by omega) ?_ ?_) fun r hr =>
    take_map _ pairList b.val hb ▸ hr
  · intro i it it' v u _ hi n hv hl
    simp only [program.points_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair, eh]
    rw [← bind_assoc]
    refine spec_bind (pair_at hi' i (by omega) (by omega)) fun t ht => ?_
    exact spec_bind (push_one hv hl (vh ▸ ht)) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop1.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem high_joins (b : Usize) (hb : b.val ≤ 5) :
    program.points_loop5 ⟨0#usize, b⟩ out ⦃ r => List.Forall₂ TimesIs r.val (w ++ (joinList.take b.val).map (onCell 31)) ⦄ := by
  have all : ∀ j < 5, ((program.JOINS.val[j]!).val[0]!).val = joinList[j]!.1 ∧ ((program.JOINS.val[j]!).val[1]!).val = joinList[j]!.2.1 ∧
      ((program.JOINS.val[j]!).val[2]!).val = joinList[j]!.2.2 ∧ joinList[j]!.1 ≤ 16 ∧ joinList[j]!.2.1 ≤ 16 ∧ joinList[j]!.2.2 ≤ 16 := by
    unfold program.JOINS; decide +kernel
  unfold program.points_loop5
  refine spec_mono (push_loop TimesIs (fun p => [onCell 31 joinList[p]!]) _ _ _ _ w (by simp) ho (by simp) (by omega) ?_ ?_) fun r hr =>
    take_map _ joinList b.val hb ▸ hr
  · intro j it it' v u _ hi n hv hl
    obtain ⟨a0, a1, a2, b0, b1, b2⟩ := all j.val (by omega)
    rw [getElem!_pos program.JOINS.val j.val (by simp; omega), getElem!_pos _ _ (by simp)] at a0 a1 a2
    simp only [program.points_loop5.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨i, hi⟩
    have e1 : i.val = joinList[j.val]!.2.1 := by rw [← a1, hi, ha]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨a', ha'⟩; step as ⟨i3, h3⟩
    have e3 : i3.val = joinList[j.val]!.2.2 := by rw [← a2, h3, ha']
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨a'', ha''⟩; step as ⟨i6, h6⟩
    have e6 : i6.val = joinList[j.val]!.1 := by rw [← a0, h6, ha'']
    step as ⟨i7, h7⟩; step as ⟨i8, h8⟩
    step with and_spec as ⟨t, ht⟩
    rw [h2, h5, h8, h1, h4, h7, e1, e3, e6] at ht
    exact spec_bind (push_one hv hl ht) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop5.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
omit ho hw in
theorem form_length {d} (hd : d = 6 ∨ d = 7) (I p) : (form d I p).length ≤ 16 := by rcases hd with rfl | rfl <;> simp [form]
theorem terms_loop {d} (hd : d = 6 ∨ d = 7) (c : alloc.vec.Vec Both) (hc : FormsAre c.val d) :
    program.points_loop7 ⟨1#usize, 8#usize⟩ out c ⦃ r => List.Forall₂ TimesIs r.val (w ++ (List.range' 1 7).map fun I =>
      ⟨along (low I) (high 0) (form d I 1), along (low I) (high 0) (form d I 2), term I⟩) ⦄ := by
  unfold program.points_loop7
  refine spec_mono (push_loop TimesIs (fun I => [⟨along (low I) (high 0) (form d I 1), along (low I) (high 0) (form d I 2), term I⟩]) _ _ _ _ w
    (by simp) ho (by simp) (by simp; omega) ?_ ?_) fun r hr => flatMap_one _ _ ▸ hr
  · intro s it it' v u _ hi n hv hl
    have hi : s.val < 8 := hi
    have := hc.1; have := low_val
    obtain ⟨g0, g1⟩ := hc.2 s.val (by omega)
    have := form_length hd s.val 1; have := form_length hd s.val 2
    simp only [program.points_loop7.body, n, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, hi⟩; step as ⟨a, ha⟩; step as ⟨x, hx⟩; step as ⟨i1, h1⟩
    step with with_spec i i1 x.deref (y := form d s.val 1) (by simpa [hx, ha, alloc.vec.Vec.deref] using g0) (by omega) as ⟨s1, q1⟩
    step as ⟨i2, h2⟩; step as ⟨a', ha'⟩; step as ⟨x', hx'⟩; step as ⟨i3, h3⟩
    step with with_spec i2 i3 x'.deref (y := form d s.val 2) (by simpa [hx', ha', alloc.vec.Vec.deref] using g1) (by omega) as ⟨s2, q2⟩
    step as ⟨i4, h4⟩; step as ⟨i5, h5⟩
    rw [hi, h1, low_val] at q1; rw [h2, h3, low_val] at q2
    exact spec_bind (push_one hv hl (y := ⟨_, _, term s.val⟩) ⟨q1, q2, by rw [h5, h4]; rfl⟩) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.points_loop7.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl
theorem points_spec (d round : Usize) (hd : d.val = 6 ∨ d.val = 7) (hw' : w.length ≤ 32) :
    program.points d round out ⦃ r => List.Forall₂ TimesIs r.val (w ++ points d.val round.val) ⦄ := by
  have := low_val
  have : 6 ≤ d.val ∧ d.val ≤ 7 := by omega
  unfold program.points points
  step as ⟨wide, hwide⟩
  split
  · rename_i c; subst c
    simp only [show ¬ (1#usize = 2#usize) by decide, show ¬ (1#usize = 3#usize) by decide, if_false]
    step with low_pairs out ho hw as ⟨o1, h1⟩
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
    step with high_pairs o1 h1 (by simp [pairList]; omega) i1 (by omega) as ⟨o2, h2⟩
    rw [show i1.val = if d.val = 6 then 3 else 6 by split <;> omega, List.append_assoc] at h2
    exact h2
  · rename_i c
    rw [if_neg (show ¬ round.val = 1 from fun q => c (UScalar.eq_of_val_eq q))]
    split
    · rename_i c; subst c
      simp only [show ¬ (2#usize = 3#usize) by decide, if_false]
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩
      step with and_spec as ⟨t, ht⟩
      step with push_one ho (by rw [ho.length_eq]; omega) ht as ⟨o1, h1⟩
      step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
      step with high_joins o1 h1 (by simp; omega) i4 (by omega) as ⟨o2, h2⟩
      rw [show i4.val = if d.val = 6 then 1 else 5 by split <;> omega, List.append_assoc, hi, hi1, hi2, low_val] at h2
      exact h2
    · rename_i c
      rw [if_neg (show ¬ round.val = 2 from fun q => c (UScalar.eq_of_val_eq q))]
      split
      · rename_i c; subst c
        step with forms_of_spec d hd as ⟨f, hf⟩
        exact terms_loop out ho hw hd f hf
      · rename_i c
        rw [if_neg (show ¬ round.val = 3 from fun q => c (UScalar.eq_of_val_eq q))]
        exact (spec_ok _).2 (by simpa using ho)
omit ho hw

theorem rounds_spec (n d : Usize) (tree : Bool) (far : U64) (h : 4 ≤ n.val ∧ n.val ≤ 23) (hd : d.val = 6 ∨ d.val = 7) (hf : far.val < 2 ^ 63) :
    program.rounds n d tree far ⦃ r => List.Forall₂ (fun v w => List.Forall₂ TimesIs v.val w) r.val (rounds n.val d.val tree far.val) ⦄ := by
  have := joinRound_le tree h.1 h.2
  unfold program.rounds program.rounds_loop rounds
  step with join_round_spec n tree h as ⟨j, hj⟩
  refine spec_bind (Pₘ := fun i => i.val = max (joinRound n.val tree) 3 + 1) ?_ fun i hi => ?_
  · split
    · step as ⟨x, hx⟩; scalar_tac
    · exact (spec_ok _).2 (by scalar_tac)
  refine spec_mono (push_loop (fun (v : alloc.vec.Vec program.Times) w => List.Forall₂ TimesIs v.val w) (fun r => [products n.val d.val tree far.val r])
    _ _ _ _ [] (by simp; omega) .nil (by simp) (by simp; omega) ?_ ?_) fun r hr => by simpa [flatMap_one, hi] using hr
  · intro r it it' v u h1 hr nx hv hl
    simp only [program.rounds_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step with halves_spec n tree far r h hf ⟨h1, by omega⟩ as ⟨now, hn⟩
    have c1 := chained_length tree r.val 0 (half n.val)
    have c2 := chained_length tree r.val (half n.val) (n.val - half n.val)
    have c3 : half n.val ≤ n.val := by unfold half; omega
    step with points_spec now hn (by simp; split <;> simp <;> omega) d r hd (by simp; split <;> simp <;> omega) as ⟨now1, hn1⟩
    exact spec_bind (push_one hv hl hn1) fun v' hv' => (spec_ok _).2 ⟨v', rfl, hv'⟩
  · intro it it' v n
    simp only [program.rounds_loop.body, n, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 rfl

end Refine.GlazeLasting.Coin
