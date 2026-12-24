import Seed.OwnKeys.Witness.Real
/-! # The moves of the secrecy game are open to the adversary -/
noncomputable section
namespace Seed.OwnKeys.Witness.Moves
open Classical Common Finset

abbrev Move := Call 3 B B (B × B) Unit Unit B
/-- The state after the moves l, oldest first. -/
def after (l : List Move) : State 3 B Unit Unit := l.foldl (fun s u => u.step s) {}
/-- Three parties with their own keys at threshold 2, and a challenge. -/
def start : List Move := [.keys 0, .fix (fun _ => .own) 2, .challenge () 0 1]
variable (β : Bool) (r : Fin 3 → B) (σ : B) (H : Hashes 3 B B (B × B) Unit Unit B)

/-- After the challenge the adversary opens one party of its choice and sees the release. A second one is refused. -/
theorem shows (j i : Fin 3) (h : i ≠ j) :
    answer (point 3) clear β r σ H (after (start ++ [.corrupt j])) (.corrupt j) = some (r j) ∧
    answer (point 3) clear β r σ H (after (start ++ [.corrupt j, .corrupt i])) (.corrupt i) = none := by
  have := card_pair h
  simp [answer, after, start, Call.step, Few, h, this]
/-- A party opened before the salt gets a slot under a key and a digest that the adversary names. -/
theorem plants (e : Unit × B) : ∃ tb, (after [.corrupt 0, .keys 0, .fix (fun j => if j = 0 then .other e else .own) 2]).view
    (fun _ => ((), 0)) = some tb ∧ tb.entry 0 = some e ∧ tb.t = 2 := by
  have : ∀ j : Fin 3, (if j = 0 then Entry.other e else Entry.own) ≠ (.none : Entry B Unit) := fun j => by split <;> simp
  simp +contextual [after, Call.step, Few, State.view, this, filter_true_of_mem, ite_eq_iff]
/-- After the challenge, under its label and with nobody opened, a reader that holds the true releases accepts each
honestly sealed message other than the challenge, and there are such messages. -/
theorem accepts (d : Bool) : let tb : Table 3 B Unit := ⟨0, fun j => some ((), H.announce (j, r j)), 2⟩
    let E := sealWith (point 3) clear H tb ()
    answer (point 3) clear β r σ H (after start) (.challenge () 0 1) = some (E σ (if β then 1 else 0)) ∧
    (∀ σ' M, E σ' M ≠ E σ (if β then 1 else 0) →
      answer (point 3) clear β r σ H (after start) (.verdict () (E σ' M) univ (fun _ => none) d) = some (.accept M)) ∧
    E σ 2 ≠ E σ (if β then 1 else 0) := by
  intro tb E
  have s : after start = ⟨∅, some (0, ∅), some (fun _ => .own, 2), some ((), 0, 1)⟩ := by
    simp [after, start, Call.step, Few]
  rw [s]
  refine ⟨rfl, fun σ' M h => ?_, fun h => ?_⟩
  · refine (if_neg fun e => h (congrArg Prod.snd (Option.some.inj e)).symm).trans (congrArg some ?_)
    have g : (fun j : Fin 3 => if j ∈ univ ∧ State.Owns (⟨∅, some (0, ∅), some (fun _ => .own, 2), some ((), 0, 1)⟩ :
        State 3 B Unit Unit) j then some (r j) else none) = fun j => some (r j) :=
      funext fun j => if_pos ⟨mem_univ _, _, rfl, rfl⟩
    rw [g]
    refine (opens (point 3) clear H tb () (fit (by decide) tb Nat.two_pos) σ' M _ d ?_).resolve_right ?_
    · rw [filter_true_of_mem fun j _ => ⟨r j, rfl, rfl⟩]; exact (by decide : 2 ≤ #(univ : Finset (Fin 3)))
    · rintro ⟨j, κ, κ', m⟩
      obtain ⟨_, _, _, _, _, ne⟩ := missFails (point 3) clear H tb () _ _ _ _ _ m
      exact ne rfl
  · have := add_right_cancel (congrArg (·.2.1) h)
    revert this; cases β <;> decide
end Seed.OwnKeys.Witness.Moves
