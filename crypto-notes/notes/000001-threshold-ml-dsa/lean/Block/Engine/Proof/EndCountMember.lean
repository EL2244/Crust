import Block.Engine.Proof.EndCountRun
import Moulin.Proof.Engine.Old
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Fq)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {κ : Dist → ℝ≥0∞}

theorem cost_run_liftM_le {p : PartyProg G α} {b : ℝ≥0∞} (h : cost κ p ≤ b) : cost κ (liftM p : Steps G α).run ≤ b :=
  (cost_run_lift p).trans h
theorem cost_run_lift_le {p : PartyProg G α} {b : ℝ≥0∞} (h : cost κ p ≤ b) : cost κ (OptionT.lift p : Steps G α).run ≤ b :=
  (cost_run_lift p).trans h
theorem zero_bind {x : Steps G α} {f : α → Steps G β} (h1 : cost κ x.run ≤ 0) (h2 : ∀ a, cost κ (f a).run ≤ 0) :
    cost κ (x >>= f).run ≤ 0 := by simpa using cost_run_bind_le h1 h2
theorem cost_toss : cost κ (toss : Steps G (Coins G)).run ≤ 0 := cost_run_lift_le (cost_unif _).le
theorem cost_opening (e : Echo) (c : Coins G) : cost κ (opening e c).run ≤ 0 :=
  cost_run_lift_le (cost_map_le (cost_call_fly _).le)
theorem cost_fly (D : Scene G) (j : Party G) (n : ℕ) (m : Sent G) : cost κ (D.exchange j n m).run ≤ 0 :=
  zero_bind (cost_run_liftM_le (cost_call_fly _).le) fun _ => zero_bind (cost_run_guard _).le fun _ => (cost_run_pure _).le
theorem cost_shows (D : Scene G) (j : Party G) (σ : Var → Fq) (given : Dealt) (fl : Rounds G β) :
    ∀ h seen, cost κ (D.shows j σ given fl h seen).run ≤ 0 := by
  induction fl with
  | done b => intro h seen; exact (cost_run_pure _).le
  | step toss say v k ih =>
    intro h seen
    exact zero_bind (cost_run_liftM_le (cost_call_fly _).le) fun r => zero_bind (cost_run_guard _).le fun _ => ih _ _ _
theorem cost_middle (D : Scene G) (j : Party G) (σ : Var → Fq) (given : Dealt) (lo : Inputs) (r : Got G) :
    cost κ (D.middle j σ given lo r).run ≤ 0 := by
  refine zero_bind (cost_shows _ _ _ _ _ _ _) fun y => ?_
  rcases y with ⟨_ | out, h, seen⟩
  · exact (cost_run_failure).le
  · exact zero_bind cost_toss fun _ => zero_bind (cost_opening _ _) fun _ => (cost_run_pure _).le
theorem cost_products (D : Scene G) (j : Party G) (y : Fin 728 → O) (pr : Fin 3 → Fin 256 → ℤ) :
    cost κ (D.products j y pr).run ≤ 0 :=
  zero_bind (cost_run_guard _).le fun _ => zero_bind (cost_fly _ _ _ _) fun _ =>
    zero_bind (cost_run_guard _).le fun _ => (cost_run_pure _).le
theorem cost_finish (D : Scene G) (j : Party G) (γ : O) (B : Field G → O) (z : Part G → O) (pr : Fin 3 → Fin 256 → ℤ) :
    cost κ (D.finish j γ B z pr).run ≤ 0 :=
  zero_bind (cost_run_guard _).le fun _ => zero_bind (cost_fly _ _ _ _) fun _ => (cost_run_guard _).le

theorem cost_front (D : Scene G) (j : Party G) (x : FirstDraws G) (m : Field G → O) :
    cost κ (D.front j x m).run ≤ 32768 * κ (.wide 13 28143753123) + 11927552 * (⨆ b, κ (productMask b)) :=
  le_trans (cost_run_bind_le (cost_fly _ _ _ _) fun ⟨_, D⟩ =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_family_le fun _ => cost_elt_le (cost_draw _).le))
      fun ga => cost_run_bind_le cost_toss fun _ => cost_run_bind_le (cost_fly _ _ _ _) fun ⟨r2, D⟩ =>
    cost_run_bind_le (cost_run_guard _).le fun _ => cost_run_bind_le (cost_run_liftM_le (cost_unif _).le) fun u =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_elt_le
      ((cost_draw _).trans_le (le_iSup (fun b => κ (productMask b)) _)))) fun pm =>
    cost_run_bind_le (cost_products _ _ _ _) fun ⟨r3, D⟩ => cost_run_bind_le (b2 := 0) (cost_middle _ _ _ _ _ _)
      fun ⟨kept, D⟩ => (cost_run_pure _).le) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.div_one, Nat.cast_ofNat, zero_add, add_zero]
    exact le_of_eq (by ring))
theorem cost_back (F : Front G) (j : Party G) (x : FirstDraws G) (m : Field G → O) (mw : Part G → O) (me : Relation G → O)
    {c : Steps G (Coins G)} (hc : cost κ c.run ≤ 0) : cost κ (F.back j x m mw me c).run ≤ 32768 * κ (.wide 15 881438214802) :=
  le_trans (cost_run_bind_le (cost_run_guard _).le fun _ =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_family_le fun _ => cost_elt_le (cost_cube _).le))
      fun cu =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_family_le fun _ => cost_elt_le (cost_draw _).le))
      fun ga => cost_run_bind_le (cost_fly _ _ _ _) fun _ => cost_run_bind_le hc fun _ =>
    cost_run_bind_le (cost_opening _ _) fun _ =>
    cost_run_bind_le (cost_run_guard _).le fun _ => cost_run_bind_le (b2 := 0) (cost_finish _ _ _ _ _ _) fun _ =>
      (cost_run_pure _).le) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.div_one, Nat.cast_ofNat, zero_add, add_zero,
      mul_zero]
    exact le_of_eq (by ring))
theorem cost_member (D : Scene G) (j : Party G) (x : FirstDraws G) :
    cost κ (D.party j x).run ≤ 32768 * κ (.wide 13 28143753123) + 11927552 * (⨆ b, κ (productMask b)) + 121344 * κ (.wide 3 0) +
      32768 * κ (.wide 15 881438214802) :=
  le_trans (cost_run_bind_le (cost_front _ _ _ _) fun F =>
    cost_run_bind_le (cost_run_liftM_le (cost_secrets j (.wide 3 0))) fun ⟨mw, me⟩ =>
    cost_back F j x _ mw me cost_toss) (le_of_eq (by ring))

theorem counts : Counts := fun κ G D j => by
  have h1 := le_iSup (fun b => κ (projMask b)) D.L.block
  have h2 := le_iSup (fun b => κ (claimMask b)) D.L.block
  refine le_trans (add_le_add (cost_drawn j _) (iSup_le fun x => cost_member D j x)) ?_
  refine le_trans (add_le_add_left (add_le_add_left (add_le_add (add_le_add_left (add_le_add_left
    (add_le_add_right (mul_le_mul_right h1 _) _) _) _) (mul_le_mul_right h2 _)) _) _) (le_of_eq (by unfold total; ring))
end MoulinBlock.Engine.End
