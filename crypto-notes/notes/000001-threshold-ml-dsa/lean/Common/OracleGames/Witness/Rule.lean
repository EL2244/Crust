import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.RulePass
import Common.OracleGames.Witness.Reprogram
import Common.OracleGames.Witness.Hide
import Common.OracleGames.Witness.Search
import Common.OracleGames.Witness.Collide
import Common.OracleGames.Witness.SmallRange
import Common.Prog
import Common.Oracle
/-! # Witnesses and controls for the rules

The relay through passes each call on. Under it the players of the games' own witnesses meet the premises of each rule
with a gap or a chance above 0, so no rule is empty, and each rule fails at too small a bound. -/
noncomputable section
namespace Common
open Classical
variable {Q α : Type} {R : Q → Type}

def through (R : Q → Type) : Relay R R :=
  ⟨Unit, Empty, fun _ => Unit, fun _ => .pure (), (), fun x s => .ask (.inl x) fun r => .ret (r, s)⟩
/-- Each player meets Fits and the other premises of its rule under through, which leaves it as it is. -/
def RuleWitness : Prop := (∀ (Q α : Type) (R : Q → Type) (p : Prog Q R α), (through R).run p = p) ∧
  ((through _).Fits (· matches .ask _) (· matches .ask _) (· matches .ask _) Reprogram.probe 1 0 ∧
    Law.Calls (· matches .set _) Reprogram.probe 1 ∧ Reprogram.masses Reprogram.probe (fun _ => none) ≤ .ofReal 1 ∧ 0 < Reprogram.gap Reprogram.probe) ∧
  ((through _).Fits (· matches .ask _) (· matches .ask _) (fun c => !c matches .send _) Hide.Wit.probe 1 0) ∧
  ((through _).Fits (· matches .ask _) (fun c => !c matches .look _) (fun c => !c matches .other _) (Search.once ()) 1 1) ∧
  ((through _).Fits (· matches .ask _) (· matches .ask _) (fun _ => true) (Collide.both ()) 1 2) ∧
  (through _).Fits (· matches .ask _) (· matches .ask _) (fun _ => true) SmallRange.both 1 0
/-- The players of Reprogram, Hide and SmallRange call the oracle, and they break the bound 0 that holds for a program with no
call. Those of Search and Collide break a bound below the one that their classical calls give. -/
def RuleControls : Prop := ¬ Reprogram.Resists (· matches .ask _) Reprogram.probe 1 0 1 1 0 ∧
  ¬ Hide.Resists Hide.Wit.probe (1 / 2) 0 0 ∧ ¬ Hide.ResistsBy (· matches .ask _) Hide.Wit.probe 1 0 (1 / 2) 0 0 ∧
  ¬ Search.Resists (· matches .ask _) (Search.once ()) 1 1 (1 / 2) (1 / 4) ∧
  ¬ Collide.Resists (· matches .ask _) (Collide.both ()) 1 2 (1 / 2) (1 / 4) ∧
  ¬ SmallRange.Resists (· matches .ask _) SmallRange.both 1 0 2 0 0

theorem run_through (p : Prog Q R α) : (through R).run p = p := by
  have all : ∀ T, (through R).go p () T = p := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw p k ih => exact fun T => congrArg _ (funext fun b => ih b T)
    | ask x k ih => exact fun T => congrArg _ (funext fun r => ih r T)
  exact ((through R).run_eq p).trans (all _)
theorem fits_through {o a c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : ∀ x, o x → a x)
    (own : Law.Calls (fun x => c x && !o x) p n) : (through R).Fits o a c p 1 n := by
  have all : ∀ T n, Law.Calls (fun x => c x && !o x) p n → (through R).Mine o c p () T n := by
    clear own
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw p k ih => exact fun T n u b hb => ih b T n (u b hb)
    | ask x k ih => exact fun T n u => ⟨u.1, fun r => ih r T _ (u.2 r)⟩
  exact ⟨fun x s hx => ⟨.ask (.inl x) .ret, ⟨h x hx, Nat.one_pos, fun _ => trivial⟩, rfl⟩,
    (through R).mine_iff.2 (all _ n own)⟩
theorem ruleWitness : RuleWitness := by
  refine ⟨fun _ _ _ => run_through, ⟨fits_through (fun _ h => h) ?_, ?_, ?_, ?_⟩, fits_through (fun _ h => h) ?_,
    fits_through ?_ ?_, fits_through (fun _ h => h) ?_, fits_through (fun _ h => h) ?_⟩
  · simp [Reprogram.probe, Law.Calls]
  · simp [Reprogram.probe, Law.Calls]
  · simpa using Reprogram.massesLe _ _ _ _ Reprogram.probe 1 1 _ Reprogram.witness.2.1
  · rw [Reprogram.probe_gap]; norm_num
  · simp [Hide.Wit.probe, Law.Calls]
  · rintro (_ | _ | _) <;> simp
  · simp [Search.once, Law.Calls]
  · simp [Collide.both, Law.Calls]
  · simp [SmallRange.both, Law.Calls]
theorem hide_control : ¬ Hide.Resists Hide.Wit.probe (1 / 2) 0 0 := fun h => by
  obtain ⟨ok, hid, -, gap, -⟩ := Hide.Wit.witness
  have := h _ _ _ Hide.Wit.out ok hid
  rw [Near, add_zero, add_zero, Real.sqrt_le_sqrt_iff (by exact ENNReal.toReal_nonneg)] at this
  linarith
theorem ruleControls : RuleControls := by
  refine ⟨fun h => ?_, hide_control, fun h => hide_control ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h Bool Unit Bool (through _) (fits_through (by rintro (_ | _) <;> simp) (by simp [Reprogram.probe, Law.Calls]))
    rw [run_through] at this
    exact absurd (this (by simp [Reprogram.probe, Law.Calls]) ruleWitness.2.1.2.2.1) (not_le.2 ruleWitness.2.1.2.2.2)
  · have := h Unit Bool (fun _ => Bool) (fun _ => Bool) (through _)
      (fits_through (by rintro (_ | _ | _) <;> simp) (by simp [Hide.Wit.probe, Law.Calls]))
    rwa [run_through] at this
  · have := h Unit Unit Unit (fun _ => Bool) (fun _ => Bool) Search.target (fun _ => 2⁻¹) (fun _ => through _)
      Search.witness.1 (by simp [Search.target, ENNReal.ofReal_inv_of_pos]) fun _ =>
        fits_through (by rintro (_ | _ | _) <;> simp) (by simp [Search.once, Law.Calls])
    simp only [run_through] at this
    have e := Search.chance_once ▸ (show Search.chance Search.target Search.once ≤ _ from this)
    rw [show (2⁻¹ : ENNReal) = .ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at e
    norm_num at e
  · have := h Unit Bool Bool (fun _ => Bool) (.pure ()) Collide.bits Collide.same (fun _ => through _) Collide.witness.1
      fun _ => fits_through (by rintro (_ | _) <;> simp) (by simp [Collide.both, Law.Calls])
    simp only [run_through] at this
    have e := Collide.chance_both ▸ (show Collide.chance _ _ _ Collide.both ≤ _ from this)
    norm_num at e
  · have := (h Bool Unit Bool (fun _ => Bool) (fun _ => ()) (through _) (by simp)
      (fits_through (by rintro (_ | _) <;> simp) (by simp [SmallRange.both, Law.Calls]))).2
    rw [run_through, SmallRange.left_both, SmallRange.right_both, Near] at this
    have p : 0 < √(1 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    simp only [add_zero, Real.sqrt_zero] at this
    linarith
end Common
