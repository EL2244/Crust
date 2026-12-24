import Pingo.Witness.Signs.Lax

/-! # Pingo: the broken signer hides no approval until a request comes in a message -/
noncomputable section
namespace Pingo.Witness.Signs
open Classical Finset Function Common Common.Threshold Game.Engine
variable {Γ : Family} {κ : Arith Γ} {i : Party Γ} {n : ℕ}

theorem old_approved (s : Signer κ) (x out) : Within (fun _ => True) (fun a => ∀ m, (m = n ∧ ∃ r, x = .inl (.sign r)) ∨
    a.2.state.desk.approved m = s.state.desk.approved m) (s.old i n x out) := by
  refine Within.map (Within.via (P := fun _ => True) (Z := fun a : _ × State Γ => ∀ m, (m = n ∧ ∃ r, x = .inl (.sign r)) ∨
    a.2.desk.approved m = s.state.desk.approved m) ?_ fun _ _ => .any _) fun _ k => k
  unfold State.step
  split
  · next d e =>
    refine Within.pure fun m => ?_
    unfold Desk.step at e
    split at e
    · split_ifs at e; cases e; exact .inr rfl
    · cases e
      by_cases k : m = n
      · exact .inl ⟨k, _, rfl⟩
      · split_ifs; exacts [.inr (update_of_ne k ..), .inr rfl]
    · next y => rcases k : s.state.desk.pool n with _ | r <;> rw [k] at e <;> cases e; exact .inr rfl
    · cases e; exact .inr rfl
  · exact (Within.any _).map fun _ _ _ => .inr rfl
theorem step_approved (s : Signer κ) (x) : Within (fun _ => True) (fun a => ∀ m, (m = n ∧ ∃ r, x = .inl (.sign r)) ∨
    a.2.state.desk.approved m = s.state.desk.approved m) (s.step i n x) := by
  have old {P : ℕ → Prop} y out : Within (fun _ => True) (fun a => ∀ m, P m ∨ a.2.state.desk.approved m = s.state.desk.approved m) (s.old i n (.inr y) out) :=
    (old_approved s _ out).mono (fun _ => id) fun _ k m => .inr ((k m).resolve_left fun ⟨_, _, e⟩ => nomatch e)
  rcases x with t | x | e | y
  · exact (old_approved s _ none).mono (fun _ => id) fun _ k m => (k m).imp_left fun ⟨a, r, e⟩ => ⟨a, r, by cases e; rfl⟩
  · cases x
    case coins l =>
      refine (old (P := fun _ => False) _ none).bind fun a k => ?_
      rcases a.2.running n with _ | _
      exacts [fun m => (k m).imp_left False.elim, (Within.any _).map fun _ _ m => (k m).imp_left False.elim]
    all_goals exact old ..
  · rw [Signer.step]
    rcases s.running n with _ | ⟨L, j, _⟩
    · exact old ..
    · rw [Option.elim_some]; dsimp only
      split_ifs
      · refine (Within.any _).bind fun a _ => ?_
        cases a
        exacts [old .., (Within.any _).map fun _ _ _ => .inr rfl]
      · exact old ..
  · rw [Signer.step]
    rcases s.running n with _ | ⟨L, j, _⟩
    · exact old ..
    · exact (Within.any _).bind fun _ _ => old ..
/-- **On commands and messages of the protocol the broken signer steps as the signer does, and its desk stays in full view.** -/
theorem shown_stays (x : Command (types Γ) ⊕ Inbound κ) (s : Signer κ × (ℕ → Prop)) (h : shown s = s.1.state.desk) :
    (fun a => (a.1, a.2.1)) <$> (lax κ).step i n (x.map id .inl) () s = (whole κ).step i n x () s.1 ∧
    Within (fun _ => True) (fun a => shown a.2 = a.2.1.state.desk) ((lax κ).step i n (x.map id .inl) () s) := by
  have e : strict (x.map id .inl) = x := by cases x <;> rfl
  refine ⟨by simp only [e, Functor.map_map], ?_⟩
  simp only [e]
  rw [Functor.map_map]
  refine (step_approved s.1 x).map fun a k => congrArg (Desk.mk _) (funext fun m => ?_)
  have old := congrFun (congrArg Desk.approved h) m
  dsimp only [shown] at old ⊢
  rcases k m with ⟨rfl, r, rfl⟩ | k
  · exact if_pos (.inl rfl)
  · rw [k]
    refine ite_eq_left_iff.2 fun z => (if_neg fun y => z ?_).symm.trans old
    rcases x with (_ | _ | _ | _ | _) | _ <;> first | exact y | exact .inr y
end Pingo.Witness.Signs
