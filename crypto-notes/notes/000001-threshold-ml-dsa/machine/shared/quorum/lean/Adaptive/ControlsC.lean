import Adaptive.ControlsB
/-! Controls: a second corruption is shown or refused, clones are shown, and a report counts by the game. -/
namespace Threshold.Moulin.Control
open Skel hiding upd
open Skel.Dist Classical Guess
open E2E (Y upd)

def W5 (f : Nat) : Num → Com := fun _ => ⟨3, f, 5, 3, []⟩
/-- Two parties are corrupted, and the forgery is the secret of the second. -/
def twice : Prog (Adaptive (Cmd XQ)) (Ans ⊕ Loot Bytes) Forgery := .ask (.corrupt (0, 0)) fun _ => .ask (.corrupt (0, 2)) fun a =>
  .ret (forge (match a with | .inr x => x | _ => ⟨[], [], []⟩))
theorem one_corruptible {f : Nat} (h : 0 < f) : Corruptible (W5 f) (0, 0) := ⟨⟨(by decide : 0 < 5), nofun⟩, h⟩
/-- **The play wins where two parties may be corrupted, and loses where one may.** -/
theorem beyond : (∀ d, (W5 1 d).Fit ∧ (W5 2 d).Fit) ∧ chance (stepA toy) (W5 2, ran w3 1, ()) (fun o s => won toy s.1 s.2.1 check o) twice = 1 ∧
    chance (stepA toy) (W5 1, ran w3 1, ()) (fun o s => won toy s.1 s.2.1 check o) twice = 0 := by
  have fit : ∀ d, (W5 1 d).Fit ∧ (W5 2 d).Fit := fun d => by unfold Com.Fit W5; decide
  have two : Corruptible (corruption (W5 2) (0, 0)) (0, 2) := ⟨honest_corruption.2 ⟨⟨(by decide : 2 < 5), nofun⟩, by decide⟩, by decide⟩
  have fit' := fit_corruption (fit_corruption (fun d => (fit d).2) (one_corruptible (by decide))) two
  have k : ∀ i, (ran w3 1).shed (0, i) = ran w3 1 := fun i => shed_keeps ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), .inl rfl⟩
  unfold chance Pr stepA twice
  refine ⟨fit, ?_, ?_⟩
  · simp only [Prog.via, corruption_shows _ _ _ (one_corruptible (f := 2) (by decide)), corruption_shows _ _ _ two, k, Prog.bind]
    exact (won_toy fit' rfl (by simp [ran, w3, made, start]) (by simp [World.Born, ran, w3, made, start, toy]) (unsigned fit' rfl) ..).trans rfl
  · simp only [Prog.via, corruption_shows _ _ _ (one_corruptible (f := 1) (by decide)), k, beyond_idle _ _ _ (W := corruption (W5 1) (0, 0)) (p := (0, 2)) (by decide),
      Prog.bind, won]
    rw [if_neg (by simp [ran, w3, made, start])]
    split <;> simp [Prog.run, check, forge, Prog.map, Prog.bind, Octets.nat]
/-- A corruption reveals the stores of clones too. -/
theorem copy_shown {Q σ : Type} (m : Machine Q σ) (W : Num → Com) (w : World σ) {h : Nat} {P : Proc σ} (e : w.procs[h]? = some P) :
    LazyTools.Rets (fun r => (r.2.loot P.who).stores = (w.loot P.who).stores ++ [P.store]) (step m W w (.copy h (P.task.e = .keygen))) := by
  simp [step, LazyTools.Rets, World.loot, e]
/-- The report of a party that is corrupted later counts in the game of SecureA, and not in the game with a list of families. -/
theorem born_once : (ran w3 0).Born toy [] ∧ ¬ (lasting (corruption (W3 []) (0, 0)) (ran w3 0)).Born toy [] := by
  have o : ¬ Honest (corruption (W3 []) (0, 0)) (0, 0) := fun z => (honest_corruption.1 z).2 rfl
  simp [World.Born, lasting, ran, w3, made, start, toy]
  exact o
end Threshold.Moulin.Control
