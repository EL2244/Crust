import Model.PM.Stmt
import Model.PF2.LinkA
import Model.Lighter.GaMass
/-! Blocks with two equal challenges in one list. -/
namespace E2E.PM
namespace Cu
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
open Lighter (CallS AnsS Vq ysLaw Rec)
attribute [local irreducible] unifT ysLaw prodF unifP playM Lighter.Level.flat Lighter.Row.carry

theorem post_ys {sb M t R f xa y} {o : Lighter.Row.Out} {r : Rec} (h : (KL.post sb M t R f xa y o).Supp r) : (rawOf r).ys = y := by
  obtain ⟨v, _ | ⟨j, Z⟩⟩ := o <;> (obtain ⟨_, _, rfl⟩ := supp_map h; rfl)
theorem one_le (sb M t D R f xa) {a : Nat} (ha : a ∈ List.range 32) (φ : List Y → Rat) (h0 : ∀ y, 0 ≤ φ y) :
    (KL.records sb M t D R f xa fun _ => false).E (fun b => φ (rawOf (b a)).ys) ≤ ysLaw.E φ := by
  simp only [Lighter.Layer.records, draws, E_bind, Bool.false_eq_true, if_false]
  refine Rat.le_trans (E_mono _ (g := fun ys => φ (ys a)) fun ys => E_le_const _ (h0 _) fun o _ => E_le_const _ (h0 _) fun b hb => ?_) ?_
  · rw [post_ys (prodF_supp hb a ha)]; exact Rat.le_refl
  · rw [PF2.resample Lighter.ysLaw_mass [] ha]
    exact E_mono _ fun x => E_le_const _ (h0 _) fun κ _ => by rw [setAt_self]; exact Rat.le_refl
theorem bad_le (sb M t D R f xa) : (KL.records sb M t D R f xa fun _ => false).E
    (fun b => ind (decide (∃ g ∈ tab 32 fun a => rawOf (b a), Twice sb g.ys))) ≤ (32 : Nat) * ysLaw.Pr fun ys => decide (Twice sb ys) := by
  refine Rat.le_trans (E_le_lsum_of_cover _ (List.range 32) (h := fun a b => ind (decide (Twice sb (rawOf (b a)).ys))) fun b _ => ?_) ?_
  · by_cases c : ∃ g ∈ tab 32 fun a => rawOf (b a), Twice sb g.ys
    · rw [decide_eq_true c]
      obtain ⟨g, m, w⟩ := c
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 m
      refine Rat.le_trans ?_ (Skel.le_lsum_of_mem (fun _ _ => ind_nonneg _) ha)
      rw [decide_eq_true w]; exact Rat.le_refl
    · rw [decide_eq_false c]; exact Skel.lsum_nonneg fun _ _ => ind_nonneg _
  · refine Rat.le_trans (Skel.lsum_le fun a ha => one_le sb M t D R f xa ha (fun y => ind (decide (Twice sb y))) fun _ => ind_nonneg _) ?_
    rw [Skel.lsum_const, List.length_range]; exact Rat.le_refl
theorem le0 {a p : Rat} (h : 0 ≤ p) : a ≤ a + p := by grind
theorem le1 {a : Rat} (h : a ≤ 1) : a ≤ 0 + 1 := by grind
theorem step {Q A σ : Type} (S : Src Q A) (st : Step σ Q A) (sb M ka) (H : Lighter.Sims) (t : Vq) (s : SM × σ) (q : CallS) :
    Close ((32 * q.isSample : Nat) * ysLaw.Pr fun ys => decide (Twice sb ys))
      (wrap (srv S sb M false ka (KL.simLaws sb M H t)) st s q) (wrap (srv S sb M true ka (KL.simLaws sb M H t)) st s q) := fun g hg => by
  have p0 : ∀ n : Nat, 0 ≤ (n : Rat) * ysLaw.Pr fun ys => decide (Twice sb ys) := fun n =>
    Rat.mul_nonneg Rat.natCast_nonneg (E_nonneg _ fun _ => ind_nonneg _)
  rw [wrap, wrap, E_map, E_map]
  cases q with
  | base c =>
    cases c with
    | sample row f xa void =>
      simp only [srv]
      cases KL.rows[row]? with
      | none => exact le0 (p0 _)
      | some R =>
        dsimp only
        split
        · simp only [Bool.false_eq_true, false_and, if_false, true_and, Lighter.Layer.simLaws, run, E_bind]
          refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (bad_le sb M t (fun _ => H.sim R f) R f xa))
          rw [← E_add]
          refine E_mono _ fun b => ?_
          by_cases c : ∃ g ∈ tab 32 fun a => rawOf (b a), Twice sb g.ys
          · rw [if_pos c, E_run_fail, decide_eq_true c, ind_true]
            exact le1 (E_le_const _ zero_le_one' fun _ _ => (hg _).2)
          · rw [if_neg c]; exact le0 (ind_nonneg _)
        · exact le0 (p0 _)
    | _ => simp only [srv]; exact le0 (p0 _)
  | _ => simp only [srv]; exact le0 (p0 _)
theorem split_le {a n : Nat} (h : a ≤ n) (p : Rat) : ((32 * a : Nat) : Rat) * p + ((32 * (n - a) : Nat) : Rat) * p ≤ ((32 * n : Nat) : Rat) * p := by
  rw [← Rat.add_mul, ← Rat.natCast_add, show 32 * a + 32 * (n - a) = 32 * n by omega]; exact Rat.le_refl
end Cu
open Skel Skel.Prog Skel.Dist in
theorem stCut : StCut := fun H E ρ sd m t α T g b hg hb => by
  have p0 : 0 ≤ pTwice E.sb := by unfold pTwice Dist.Pr; exact E_nonneg _ fun _ => ind_nonneg _
  unfold valC
  rw [E_run_via _ _ T sM0 () fun r => g r.1, E_run_via _ _ T sM0 () fun r => g r.1]
  exact compose_close Lighter.CallS.isSample Lighter.CallS.isSample (fun _ n _ => ((32 * n : Nat) : Rat) * pTwice E.sb)
    (fun _ _ _ => Rat.mul_nonneg Rat.natCast_nonneg p0)
    (fun s q n _ h _ => ⟨_, Cu.step srcC _ _ _ _ _ _ s q, PF2.cast_le (by omega) p0, fun _ _ => Cu.split_le h _⟩) T b b hb hb _ _ fun r => hg r.1

end E2E.PM
