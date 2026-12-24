import Moulin.UTop
/-! The statement is not trivial: the start is sound, and each of four faults is not. -/
namespace Threshold.Moulin
open E2E
variable {σ : Type} (m : Machine XQ σ) (W : Num → Com) (w : World σ) {fs : List ((Id × Bytes × Bytes) × Mat)} {past : List (Past σ)}
theorem sound_start : Sound m W (start σ) [] [] := ⟨nofun, nofun, fun _ ⟨_, h, _⟩ => (nomatch h), fun _ _ => 0, nofun, nofun⟩
theorem two_keys {z z'} (h : z ∈ fs) (h' : z' ∈ fs) (e : nameIn z.1 = nameIn z'.1) (ne : keyIn z.1 ≠ keyIn z'.1) : ¬ Sound m W w fs past :=
  fun c => ne (c.1 z h z' h' e).1
theorem not_stored {x y pk} (h : x ∈ past) (r : x.Reports m y pk) {i : Fin 128} (hi : Honest W (x.P.who.1, i.val))
    (no : ∀ z ∈ fs, z.1.1 = (x.P.who.1, i.val) → nameIn z.1 ≠ y) : ¬ Sound m W w fs past := fun ⟨_, _, _, _, c, _⟩ =>
  let ⟨_, _, _, _, _, _, k⟩ := c x h y pk r; let ⟨z, a, b, e⟩ := (k i hi).1; no z a b e
theorem not_reported {pk} (h : w.Born m pk) : ¬ Sound m W w fs [] := fun c => let ⟨_, a, _⟩ := c.2.2.1 pk h; nomatch a
theorem other_key {x y key} (h : x ∈ past) (r : x.Names m y key) (j : x.P.task.e = .join)
    (no : ∀ z ∈ fs, nameIn z.1 = x.P.task.inp.take 64 → ¬ key <+: keyIn z.1) : ¬ Sound m W w fs past := fun ⟨_, _, _, _, _, c⟩ =>
  let ⟨_, z, a, b, e⟩ := (c x h y key r).1 j; no z a b e
/-- The verifier rejects the empty M', and a request for it changes nothing. -/
theorem empty_rejected (pk σ : Bytes) : Fips.verify pk [] σ = .ret (some false) := by
  rw [Orc.verify_eq, if_pos (.inr (.inr rfl))]
theorem empty_refused (o : Spec.Ops) (U : Setup) (P : Spec.SP) (inp : Bytes) :
    Spec.call o U P .begin inp [] = Spec.still P ∧ Spec.call o U P .assist inp [] = Spec.still P := by
  constructor
  all_goals
    unfold Spec.call; split; · rfl
    dsimp only; split
    · exact if_neg fun c => c.2 rfl
    · rfl
end Threshold.Moulin
