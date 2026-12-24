import KeyMoves.Proof.EngineMailRuns
import KeyMoves.Proof.EngineMailNormal
import KeyMoves.Proof.EngineWire
import KeyMoves.Proof.EngineIdeal
import KeyMoves.Proof.EngineHybrid
import KeyMoves.Proof.EngineNormalRight
import KeyMoves.Proof.EngineNormalGame
import KeyMoves.Proof.EngineNormalMoves
import MoulinTables.Proof.Engine.Runs.Joined
import Common.KeyOnly.Proof.Whole

/-! # Frazil on messages beside the moves: the steps joined -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (KeyTest)
open MoulinTables.Run (Joined joinedCalls)
open scoped ENNReal

theorem lift_le {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Prop} {d : ℝ≥0∞}
    (h : ∀ g, fixed g p True ≤ fixed g p' True + d) : lazy ν p (fun _ => none) True ≤ lazy ν p' (fun _ => none) True + d := by
  have z (g : (z : Z) → V z) : fixed g (pure False : Prog Z V Prop) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have y : lazy ν (pure False : Prog Z V Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  simpa only [y, add_zero, one_mul] using Whole.lift ν p p' (pure False) (pure False) 1 d fun g => by simpa only [z, add_zero, one_mul] using h g
instance (t : Team) (z : t.Own) : Countable (Team.Own.Val t z) := by
  rcases z with (z | z) | z
  · cases z <;> exact Finite.to_countable
  · rcases z with (_ | _) | (_ | _ | _) | _ | _ <;> exact Finite.to_countable
  · rcases z with _ | _ | ⟨_ | _ | _, _⟩ | _ <;> exact Finite.to_countable
instance {T : Sorts} {D : Design T} {g : ℕ} (π : Plan D g) (z : π.Z) : Countable (π.ZV z) := by
  rcases z with z | z
  exacts [Finite.to_countable, inferInstanceAs (Countable (Team.Own.Val _ z.2))]

theorem error_nonneg {p} (F : MoulinTables.Run.Frame p) (k h m : ℕ) : 0 ≤ F.error k h m := by unfold MoulinTables.Run.Frame.error; positivity
/-- From messages to the ideal steps under one working key. -/
theorem one_key (up : UpperDigits) (wire : RunsToWire) (t : Team) (Q key H) {k most h' h'' m b : ℕ} {ε : ℝ} (J : Joined t.X k ε) (hm : t.F.most ≤ most)
    (hε : 0 ≤ ε) (α : Type) (P : Prog t.Ask (Team.Ask.Reply t) α) (φ) (c : ∀ i, P.Calls (t.mark i) (![0, h', h'', m, b] i)) :
    one (t.envMail Q key H) (·.1.1.desk.book.signed) P φ ≤ one (t.envIdeal Q key H) (·.1.2.1.signed) P φ + 
      .ofReal (t.F.error k h'' m + 2 * (h' + (m + 6 * most * b : ℕ)) * ε) := by
  have M : MoulinTables.Run.Frame.MailCalls (F := t.F) (C := t.C) (C' := t.C') P 0 h' h'' m b := by
    refine ⟨c 0, .of_le ?_ (c 1), .of_le ?_ (c 2), .of_le ?_ (c 3), .of_le ?_ (c 4)⟩
    all_goals rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | _ | z | _ | _ | _) <;> exact id
  have a := mailToRuns t Q key H α P φ k ε _ _ _ _ _ J M
  have d := wireToIdeal t Q key H α _ φ k ε _ _ _ J (joinedCalls _ _ _ _ t.X _ P _ _ _ _ _ M)
  rw [ENNReal.ofReal_add (error_nonneg ..) (by positivity), add_comm (ENNReal.ofReal (t.F.error k h'' m)), ← add_assoc]
  refine (mailNormal t Q key H α P φ).trans (a.trans (add_le_add ?_ le_rfl))
  refine (up t Q key H α _ φ k ε J).trans ((wire t Q key H α _ φ k ε J).trans (d.trans (add_le_add (idealNormal t Q key H α P φ) (ENNReal.ofReal_le_ofReal ?_))))
  gcongr

theorem names_mono {Y ι α : Type} {R : Y → Type} {f : Y → Option ι} {p p' : Finset ι → Prop} (h : ∀ S, p S → p' S) {P : Prog Y R α} {S} (n : Names f p P S) :
    Names f p' P S := by
  induction P generalizing S with
  | ret _ => exact h _ n
  | draw _ _ ih => exact fun b => ih b (n b)
  | ask _ _ ih => exact fun r => ih r (n r)
theorem served_of (laid : LeftLaid) (right : LaidRight) (up : UpperDigits) (wire : RunsToWire) (many' : ToMany) (outer : OuterCalls) (calls : ReductionCalls)
    (top : UnforgeableMany) : UnforgeableServed := by
  intro T D C g π Q A e₁ e₂ e₃ ε e k most h m b q₁ q₂ q₃ hD hC ok hQ hε he cs m'
  have pos (c w) : 0 ≤ π.price k most ε c w := add_nonneg (error_nonneg ..) (by positivity)
  have each (H key) (kt : KeyTest key.2) : lazy π.ν (π.onLeft C Q key H π.plainly (A key.pub)) (fun _ => none) True ≤
      many (fun w => (π.at' w).envIdeal Q key H) (fun _ s => s.1.2.1.signed) [] (π.outer C Q key H (A key.pub)) (Plan.win key H) + .ofReal e := by
    obtain ⟨c, caps, few⟩ := (cs key.pub).2.1
    obtain ⟨c₁, c₂⟩ := outer T D C g π Q key H _ (A key.pub) c _ caps
      (fun S S' s a => (sum_le_sum_of_subset_of_nonneg s fun w _ _ => pos c w).trans a) few
    refine (laid T D C g π Q key H _ k most ε hD.names hC ok).trans ((lift_le (d := 0) (p' := π.onRight C Q key H (A key.pub)) π.ν fun o => ?_).trans ?_)
    · rw [add_zero]; exact right T D C g π Q key H _ k most ε o hD.names hC ok kt
    rw [add_zero]
    exact (rightNormal T D C g π Q key H _).trans (hybrid _ _ (Fin 5) _ _ _ _ _ _ _ (fun i w => (π.at' w).mark i) _ (fun w => .ofReal (π.price k most ε c w))
      (fun w => one_key up wire _ Q key H (ok.teams w).1 (ok.teams w).2.2.2.2.2.1 hε) _ _ _ _ (fun i w => by convert c₁ i w)
        (names_mono (fun S a => (ENNReal.ofReal_sum_of_nonneg fun w _ => pos c w).symm.trans_le (ENNReal.ofReal_le_ofReal a)) (by convert c₂)))
  have whole : law (π.gameIdeal C Q A) (fun _ => none) True ≤ law (gameMany π.crew Q (π.reduction C Q A)) (fun _ => none) True + .ofReal e := by
    rw [law_eq_lazy, law_eq_lazy]
    refine lift_le _ fun H => (leftNormal T D C g π Q A H).trans (le_trans ?_ (add_le_add_left (many' T D C g π Q A H) _))
    rw [← mean_const (KeyOnly.ideal Stock.key) (ENNReal.ofReal _), ← mean_add]
    refine mean_mono _ fun key _ => ?_
    split_ifs with kt
    exacts [each H key kt, zero_le]
  have real : Pr (π.gameIdeal C Q A) ≤ Pr (gameMany π.crew Q (π.reduction C Q A)) + e := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) whole
    rwa [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at this
  obtain ⟨r₁, r₂⟩ := calls T D C g π Q A most h m b (fun w => (ok.teams w).2.2.2.2.2.1) fun pub => (cs pub).1
  have last := top _ π.crew π.rank Q (π.reduction C Q A) _ _ (fun
    | none => ok.idle
    | some w => ⟨(ok.teams w).1.profile, (ok.teams w).2.1, (ok.teams w).1.sets.2, (π.at' w).C'.2.le⟩) hQ r₁ r₂
  have first := toIdealMoves T D C g π Q A e₁ e₂ e₃ q₁ q₂ q₃ hD hC fun pub => (cs pub).2.2
  linarith

end KeyMoves.OnEngine
