import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Statement.Fidelity.TreeMeaning
open Aggregate.Iop.Fidelity.Walk

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Tree

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem v_next (claim a0 a1 b0 b1 : Lc R) : Spec X σ (next X.O claim a0 a1 b0 b1) fun o =>
    Walk.val φ σ o = Walk.val φ σ claim + Walk.val φ σ a0 * Walk.val φ σ b0 + Walk.val φ σ a1 * Walk.val φ σ b1 := by
  refine (bindM spec_hintE fun o => bindM (spec_assertGroup [a0, a1] [b0, b1] (add X.O o claim))
    fun _ => pureM o).mono ?_
  rintro _ - ⟨o, -, _, ⟨-, h⟩, rfl⟩
  have h' := congrArg φ h
  simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero, evs, ev_add, map_add,
    map_mul, List.getD_cons_zero, List.getD_cons_succ, zero_add] at h'
  simp only [Walk.val]
  linear_combination -h' - φ (ev σ claim) * two_E X φ

theorem v_join4 (m0 m1 mm x0 x1 x2 s : Lc R) : Spec X σ (join4 X.O m0 m1 mm x0 x1 x2 s) fun o =>
    Walk.val φ σ o = Walk.val φ σ x0 + Walk.val φ σ m0 * (Walk.val φ σ x0 + Walk.val φ σ x1) +
      Walk.val φ σ m1 * (Walk.val φ σ x0 + Walk.val φ σ x2) + Walk.val φ σ mm * Walk.val φ σ s := by
  refine (bindM spec_hintE fun o => bindM (spec_assertGroup [m0, m1, mm]
    [add X.O x0 x1, add X.O x0 x2, s] (add X.O o x0)) fun _ => pureM o).mono ?_
  rintro _ - ⟨o, -, _, ⟨-, h⟩, rfl⟩
  have h' := congrArg φ h
  simp only [List.length_cons, List.length_nil, sum_range_succ, sum_range_zero, evs, ev_add, map_add,
    map_mul, List.getD_cons_zero, List.getD_cons_succ, zero_add] at h'
  simp only [Walk.val]
  linear_combination -h' - φ (ev σ x0) * two_E X φ

theorem v_empty : Spec X σ (empty (R := R)) fun _ => True :=
  (spec_assertMul [] [] []).mono fun _ _ _ => trivial

theorem v_turns (f : Lc R → Lc R → M R (Lc R)) (r : E)
    (hf : ∀ acc x, Spec X σ (f acc x) fun c => Walk.val φ σ c = r * Walk.val φ σ acc + Walk.val φ σ x)
    (l : List (Lc R)) (a : Lc R) : Spec X σ (turns f l a) fun c =>
      Walk.val φ σ c = l.foldl (fun acc x => r * acc + Walk.val φ σ x) (Walk.val φ σ a) := by
  induction l generalizing a with
  | nil => exact (pureM a).mono fun _ _ h => by rw [h]; rfl
  | cons x l ih =>
    refine (bindM (hf a x) fun b => ih b).mono ?_
    rintro c - ⟨b, h1, h2⟩
    rw [h2, h1]; rfl

theorem foldl_rise (r : E) (m : List (Lc R)) :
    m.dropLast.reverse.foldl (fun acc x => r * acc + Walk.val φ σ x) (Walk.val φ σ (m.getLastD [])) =
      ∑ i ∈ range m.length, pv φ σ (ofList m) i * r ^ i := by
  induction m with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp [pv, ofList]
    | cons z t =>
      rw [List.dropLast_cons_cons, List.reverse_cons, List.foldl_append, List.getLastD_cons,
        List.length_cons, sum_range_succ']
      rw [List.getLastD_cons] at ih
      have e : (z :: t).getLastD x = t.getLastD z := List.getLastD_cons ..
      rw [e, ih, List.foldl_cons, List.foldl_nil, mul_sum]
      simp only [pv, ofList, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun i _ => by ring

theorem sum_list (l : List (Lc R)) :
    (l.map (Walk.val φ σ)).sum = ∑ i ∈ range l.length, pv φ σ (ofList l) i := by
  induction l with
  | nil => simp
  | cons x t ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]; rfl

theorem v_rise (r : Lc R) (m : List (Lc R)) : Spec X σ (rise X.O r m) fun c =>
    Walk.val φ σ c = ∑ i ∈ range m.length, pv φ σ (ofList m) i * Walk.val φ σ r ^ i :=
  (v_turns _ (Walk.val φ σ r) (fun acc x => v_mulAdd r acc x) _ _).mono fun _ _ h => by
    rw [h, foldl_rise]

theorem chk {S : Type} {b : Prop} {_ : Decidable b} {p : Prot S} {ss m s m'} (hb : b)
    (h : Runs X p ss m s m') : Runs X (check b p) ss m s m' := runs_check hb h

theorem sum_four (p : ℕ → E) (c : Fin 4 → E) : ∑ j : Fin 4, eqv 2 p j * c j =
    (1 + p 0) * (1 + p 1) * c 0 + p 0 * (1 + p 1) * c 1 + (1 + p 0) * p 1 * c 2 + p 0 * p 1 * c 3 := by
  have e (j : ℕ) : eqv 2 p j = (if j.testBit 0 then p 0 else 1 + p 0) *
      if j.testBit 1 then p 1 else 1 + p 1 := by simp [eqv, prod_range_succ]
  rw [Fin.sum_univ_four, e, e, e, e]
  rfl

variable [Fintype E]

theorem runs_round {S M : Type} {k : M → E → Prot S} {parse : (ℕ → E) → M} {n l r m m₁ m₂ s}
    (h1 : Reads X σ m l m₁) (hn : l.length = n) (h2 : Draws X σ m₁ [r] m₂)
    (hk : Runs X (k (parse (pv φ σ (ofList l))) (Walk.val φ σ r)) [] m₂ s m₂) :
    Runs X (send M fun c => draw E fun y => k c y) (roundS X φ n parse) m s m₂ :=
  h1.runs hn (h2.runs rfl hk)

variable (X φ σ) in
def RoundOk (round : Lc R → Lc R → T R (Lc R × Lc R)) (t : E → E → Prot (E × E))
    (ss : List (Step K)) : Prop :=
  ∀ tau claim, SpecT X σ (round tau claim) fun m o m' =>
    Runs X (t (Walk.val φ σ tau) (Walk.val φ σ claim)) ss m (Walk.val φ σ o.1, Walk.val φ σ o.2) m'

variable (H : Steps X σ)
include H

theorem ok_plain : RoundOk X φ σ (fun _ => plainRound X.O) (fun _ => Trees.plainRound)
    (roundS X φ 2 pair) := fun _ claim => by
  refine monoT (bindT (t_readE H) fun c0 => bindT (t_readE H) fun c2 => bindT (t_chal H) fun r =>
    bindT (liftT (spec_nextClaim claim c0 c2 r)) fun c => pureT (c, r)) ?_
  rintro - m _ _ ⟨c0, m₁, h0, c2, m₂, h2, r, m₃, hr, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round (h0.append h2) rfl hr (runs_ret ?_)
  simp [pair, pv, ofList, Walk.val, hc]

theorem ok_eq2 : RoundOk X φ σ (eqRound X.O false) (Trees.eqRound 2) (roundS X φ 2 (vec 2)) :=
  fun tau claim => by
  refine monoT (bindT (t_readEs H 2) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_mulAdd (φ := φ) r (l.getD 1 []) (l.getD 0 []))) fun t => bindT (liftT v_empty) fun _ =>
    bindT (liftT (v_next (φ := φ) claim tau r (add X.O (l.getD 0 []) (l.getD 1 [])) t)) fun c =>
    pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, t, _, ⟨ht, rfl⟩, _, _, ⟨-, rfl⟩, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  simp only [Fin.sum_univ_two, vec, pv, ofList, hc, ht, val_add, Prod.mk.injEq, and_true,
    Fin.val_zero, Fin.val_one]
  ring

theorem ok_diff : RoundOk X φ σ (eqRound X.O true) Trees.eqRoundDiff (roundS X φ 2 pair) :=
  fun tau claim => by
  refine monoT (bindT (t_readEs H 2) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_mulAdd (φ := φ) r (l.getD 1 []) (add X.O (l.getD 0 []) (l.getD 1 [])))) fun t =>
    bindT (liftT v_empty) fun _ =>
    bindT (liftT (v_next (φ := φ) claim tau r (l.getD 0 []) t)) fun c => pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, t, _, ⟨ht, rfl⟩, _, _, ⟨-, rfl⟩, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  simp only [pair, pv, ofList, hc, ht, val_add, Prod.mk.injEq, and_true]
  ring

theorem ok_eqD (d : ℕ) (pad : Bool) : RoundOk X φ σ (eqRoundD X.O d pad) (Trees.eqRound d)
    (roundS X φ d (vec d)) := fun tau claim => by
  have hp : Spec X σ (if pad then empty else pure () : M R Unit) fun _ => True := by
    cases pad
    · exact (pureM ()).mono fun _ _ _ => trivial
    · exact v_empty
  refine monoT (bindT (t_readEs H d) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_rise (φ := φ) r l)) fun t => bindT (liftT hp) fun _ =>
    bindT (liftT (v_next (φ := φ) claim tau r (sum X.O l) t)) fun c => pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, t, _, ⟨ht, rfl⟩, _, _, ⟨-, rfl⟩, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  subst hl
  simp only [vec, hc, ht, val_sum, sum_list, Prod.mk.injEq, and_true]
  rw [Fin.sum_univ_eq_sum_range (pv φ σ (ofList l)),
    Fin.sum_univ_eq_sum_range fun i => pv φ σ (ofList l) i * Walk.val φ σ r ^ (i + 1), mul_sum (a := Walk.val φ σ r)]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem ok_poly (d : ℕ) (hd : 1 ≤ d) (claim : Lc R) : SpecT X σ (polyRound X.O d claim) fun m o m' =>
    Runs X (Trees.polyRound d (Walk.val φ σ claim)) (polyS X φ d) m (Walk.val φ σ o.1, Walk.val φ σ o.2) m' := by
  refine monoT (bindT (t_readEs H d) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_turns (φ := φ) (fun acc x => mulAdd X.O acc r x) (Walk.val φ σ r)
      (fun acc x => (v_mulAdd acc r x).mono fun _ _ h => by rw [h, mul_comm]) _ _)) fun c =>
    pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (runs_ret ?_)
  subst hl
  obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := by cases l with
    | nil => simp at hd
    | cons x t => exact ⟨x, t, rfl⟩
  rw [foldl_rise] at hc
  have hs : Walk.val φ σ (t.foldl (add X.O) claim) = Walk.val φ σ claim + (t.map (Walk.val φ σ)).sum := by
    rw [Walk.val, ev_foldl, map_add, map_list_sum, List.map_map]; rfl
  simp only [List.getD_cons_zero, List.tail_cons, List.length_cons, sum_range_succ'] at hc
  simp only [vec, hc, Prod.mk.injEq, and_true]
  rw [Fin.sum_univ_eq_sum_range fun i => pv φ σ (ofList (x :: t)) (i + 1),
    Fin.sum_univ_eq_sum_range fun i => pv φ σ (ofList (x :: t)) (i + 1) * Walk.val φ σ r ^ (i + 2),
    show (x :: t).length - 1 = t.length from rfl]
  simp only [pv, ofList, List.getD_cons_succ, List.getD_cons_zero, hs, sum_list]
  rw [pow_zero, mul_one, zero_add, pow_one]
  ring_nf

theorem ok_end2 (claim : Lc R) : SpecT X σ (layerEnd X.O claim) fun m o m' =>
    Runs X (Trees.layerEnd2 (Walk.val φ σ claim)) (roundS X φ 2 pair) m (Walk.val φ σ o.1, Walk.val φ σ o.2) m' := by
  refine monoT (bindT (t_readEs H 2) fun l => bindT (t_chal H) fun r =>
    bindT (liftT (v_mulAdd (φ := φ) [] [] (add X.O (l.getD 0 []) (l.getD 1 [])))) fun t =>
    bindT (liftT (v_assertMul (φ := φ) (l.getD 0 []) (l.getD 1 []) claim)) fun _ =>
    bindT (liftT (v_next (φ := φ) (add X.O claim (l.getD 0 [])) (l.getD 0 []) r (l.getD 1 []) t)) fun c =>
    pureT (c, r)) ?_
  rintro - m _ _ ⟨l, m₁, ⟨hl, h0⟩, r, m₂, hr, t, _, ⟨ht, rfl⟩, _, _, ⟨hm, rfl⟩, c, _, ⟨hc, rfl⟩, rfl, rfl⟩
  refine runs_round h0 hl hr (chk hm (runs_ret ?_))
  simp only [pair, pv, ofList, hc, ht, val_add, val_nil, Prod.mk.injEq, and_true, hm]
  linear_combination -Walk.val φ σ claim * two_E X φ

omit [Fintype E] in
theorem t_quadEnd (claim : Lc R) : SpecT X σ (quadEnd X.O claim) fun m o m' => ∃ v m₁,
    v.length = 4 ∧ Reads X σ m v m₁ ∧ o.2.length = 2 ∧ Draws X σ m₁ o.2 m' ∧
    (let c := vec 4 (pv φ σ (ofList v)); c 0 * c 1 * c 2 * c 3 = Walk.val φ σ claim ∧
      ∑ j : Fin 4, eqv 2 (pv φ σ (ofList o.2)) j * c j = Walk.val φ σ o.1) := by
  have hq : ∀ v y : List (Lc R), Spec X σ (quadRows X.O v y claim) _ := fun v y =>
    bindM (v_mul (φ := φ) (v.getD 0 []) (v.getD 1 [])) fun a =>
    bindM (v_mul (φ := φ) (v.getD 2 []) (v.getD 3 [])) fun b =>
    bindM (v_mul (φ := φ) (y.getD 0 []) (y.getD 1 [])) fun mm =>
    bindM (v_assertMul (φ := φ) a b claim) fun _ => v_join4 (φ := φ) (y.getD 0 []) (y.getD 1 []) mm
      (v.getD 0 []) (v.getD 1 []) (v.getD 2 []) (sum X.O v)
  refine monoT (bindT (t_readEs H 4) fun v => bindT (t_chals H 2) fun y =>
    bindT (liftT (hq v y)) fun o => pureT (o, y)) ?_
  rintro - m _ _ ⟨v, m₁, ⟨hv, h0⟩, y, m₂, ⟨hy, h1⟩, o, _, ⟨⟨a, ha, b, hb, mm, hmm, _, hm, ho⟩, rfl⟩, rfl, rfl⟩
  refine ⟨v, m₁, hv, h0, hy, h1, ?_, ?_⟩
  · rw [← hm, ha, hb]; simp only [vec, pv, ofList]; norm_num; ring
  · rw [ho, hmm, val_sum, sum_list, hv, sum_four]
    simp only [sum_range_succ, sum_range_zero, vec, pv, ofList, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    ring

end Aggregate.Iop.Fidelity.Tree
