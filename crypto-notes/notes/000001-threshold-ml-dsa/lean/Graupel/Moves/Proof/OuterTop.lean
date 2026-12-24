import Graupel.Moves.Proof.OuterClear
import Graupel.Moves.Proof.OuterRare
import Graupel.Moves.Proof.OuterTwin
/-! # Across resharing under adaptive corruption: from the real game to the players over the real stores -/
noncomputable section
namespace Graupel.Reshare.Moves.Outside
open Classical Finset Function Common Common.Threshold Common.Hop
open Common (avg avg_pure)
open Graupel.Proof.Text (map_twice then_map)
open Graupel.Tamper.Release (Opens)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) {S : Source} (rel : Bool) (A : Adversary F S)
attribute [local irreducible] Tamper.Short rings

/-- The message does not count as signed, on the record l and the log w. -/
def Unsigned (l : List (Release.Entry L)) (w : Log (scheme F)) (m : Bytes) : Prop :=
  if rel then ∀ y z, New w (Released w l y z) m else ∀ y, New w (w.Released y) m
theorem forging_le : forging F S rel A ≤ (event F S Opens (Forged F (Unsigned F rel))).chance A := by
  cases rel
  · exact (chance_blind F A (fun _ _ _ _ _ => True) Opens fun w m => ∀ y, New w (w.Released y) m).trans_le
      (chance_le F A Opens (Unsigned F false))
  · exact chance_le F A Opens (Unsigned F true)
theorem good_le : (result F S Opens (fun κ => decide (Short κ)) fun f t r =>
    Good F (fun κ => decide (Short κ)) (Unsigned F rel) f t r ∧ ¬ Twinned F t).chance A ≤ (honest F).chance ((checked F S rel).run A) := by
  rw [honest, checked, real_eq, result, flat, flat]
  refine on_le Query.law (fun _ s t => s = t) (fun G Φ Φ' le => avg_le_avg fun y _ => le _ _ _ rfl)
    (fun G y s t Φ Φ' e le => e ▸ avg_le_avg fun y _ => le _ _ _ rfl) (fun G f s t e => ?_) A
  subst e
  rw [fixed_map, map_true]
  by_cases h : ∃ g : Players F, s.1 = .inr (true, g)
  swap
  · refine (avg_le_avg fun r _ => (if_neg fun c => ?_).le).trans ((avg_const _ 0).trans_le zero_le)
    obtain ⟨⟨g, e, short, -⟩, -⟩ := @of_decide_eq_true _ (propDecidable _) c
    exact h ⟨g, e.trans (congrArg (fun b => Sum.inr (b, g)) (decide_eq_true short))⟩
  obtain ⟨_, v⟩ := s
  obtain ⟨g, rfl⟩ := h
  have e : verdict F rel f g = (fun r : Read => decide (r.1 ∧ Fit g.log ∧ Fresh F rel g f.1 ∧ g.trace.Alive F g.handle ∧ r.2.1 ∉ r.2.2)) <$>
      reading g.log.pub.1.pk (others F g.log f.1) f := by simp only [verdict, reading, then_map]; rfl
  rw [ending, e, Hop.via_map, map_twice, fixed_map, map_true]
  refine avg_le_avg fun r _ => ?_
  unfold indB
  split_ifs with a b <;> try simp only [le_refl, zero_le]
  obtain ⟨⟨_, same, -, win⟩, one⟩ := @of_decide_eq_true _ (propDecidable _) a
  cases (Prod.ext_iff.1 (Sum.inr.inj same)).2
  exact (b (Bool.and_eq_true_iff.2 ⟨decide_eq_true win, Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun u => one (.inr u))⟩)).elim
theorem won_cases {t : Flat F} (h : Won F t) : Twinned F t ∨ ¬ Unrepeated F t := by
  obtain ⟨b, g, e, bad⟩ := h
  refine or_iff_not_imp_right.2 fun fresh => .inl ⟨b, g, e, ?_⟩
  have apart : ¬ _ := fun u => bad ⟨u, (not_not.1 fresh b g e).1⟩
  simp only [not_forall] at apart
  obtain ⟨x, m, y, n, hit, ne⟩ := apart
  exact (List.find?_isSome (p := fun x : Hashed E L × Hashed E L => decide (x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2))).2
    ⟨(x, y), List.mem_product.2 ⟨m, n⟩, decide_eq_true ⟨ne, hit⟩⟩
set_option exponentiation.threshold 600 in
theorem outer : Outer := fun S _ _ _ F A q M n _ b rel => by
  intro k
  let pass (κ : Keys) := decide (Short κ)
  have s₁ := event_split F A Opens (P := Forged F (Unsigned F rel)) (P₁ := fun f s r => Forged F (Unsigned F rel) f s r ∧ r.2.1 ∉ r.2.2)
    (P₂ := fun _ _ r => r.2.1 ∈ r.2.2) fun _ _ _ h => by tauto
  have s₂ := result_split F Opens pass A (P := fun f t r => Good F pass (Unsigned F rel) f t r ∨ Won F t)
    (P₁ := fun f t r => Good F pass (Unsigned F rel) f t r ∧ ¬ Twinned F t) (P₂ := fun _ t _ => Twinned F t ∨ ¬ Unrepeated F t)
    fun _ _ _ h => h.elim (fun h => by tauto) fun h => .inr (won_cases F h)
  have s₃ := result_split F Opens pass A (P := fun _ t _ => Twinned F t ∨ ¬ Unrepeated F t) fun _ _ _ h => h
  have := forging_le F rel A
  have := sim_le F Opens pass A (Unsigned F rel)
  have := good_le F rel A
  have := collision_le F Opens pass A
  have := strings_le F Opens pass A
  have : (event F S Opens fun _ _ r => r.2.1 ∈ r.2.2).chance A ≤ k * (k - 1) / 2 / 2 ^ 512 := twin_le F Opens A b
  linarith
end Graupel.Reshare.Moves.Outside
