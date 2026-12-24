import Rime.BoundSessions.Proof.Game.Sessions.EndBase
noncomputable section
namespace Rime.BoundSessions.Model.Caps
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n} {G : Setting}

def quiet (l : Notes G) : Notes G := l.filter fun e => !(e.2.2 matches .offer)
theorem mem_quiet {l : Notes G} {e} : e ∈ quiet l ↔ e ∈ l ∧ e.2.2 ≠ .offer := by
  obtain ⟨gid, j, n⟩ := e
  cases n <;> simp [quiet]
theorem commits_quiet (l : Notes G) (gid : Dig) :
    (under (quiet l) gid).countP (·.2 matches .commit) = (under l gid).countP (·.2 matches .commit) := by
  simp only [under, quiet, List.countP_map, List.countP_filter]
  refine List.countP_congr fun ⟨a, j, n⟩ _ => ?_
  cases n <;> simp
theorem contents_quiet (l : Notes G) (gid : Dig) : sessionIds (under (quiet l) gid) = sessionIds (under l gid) := by
  ext c; simp [mem_contents, mem_under, mem_quiet]
variable {l l' : Notes G}
theorem commits_eq (h : quiet l = quiet l') (gid : Dig) :
    (under l gid).countP (·.2 matches .commit) = (under l' gid).countP (·.2 matches .commit) := by
  rw [← commits_quiet, h, commits_quiet]
theorem contents_eq (h : quiet l = quiet l') (gid : Dig) : sessionIds (under l gid) = sessionIds (under l' gid) := by
  rw [← contents_quiet, h, contents_quiet]
theorem mem_eq (h : quiet l = quiet l') {e} (he : e.2.2 ≠ .offer) : e ∈ l ↔ e ∈ l' :=
  ⟨fun m => (mem_quiet.1 (h ▸ mem_quiet.2 ⟨m, he⟩)).1, fun m => (mem_quiet.1 (h ▸ mem_quiet.2 ⟨m, he⟩)).1⟩
theorem covers {l l' : Notes (setting ρ W)} (h : quiet l = quiet l') : End.Covers l l' := fun _ _ =>
  ⟨fun _ _ _ m => (mem_eq h (by simp)).2 m, fun _ _ m => (mem_eq h (by simp)).2 m⟩
theorem room_commit (h : quiet l = quiet l') {gid : Dig} {q : ℕ} (hq : q ≤ G.W.qC)
    (w : (under l gid).countP (·.2 matches .commit) + 1 ≤ q) : (room l' gid).commit := by
  exact decide_eq_true ((commits_eq h gid).symm.trans_lt (by omega))
theorem room_bind (h : quiet l = quiet l') {gid c : Dig} {q : ℕ} (hq : q ≤ G.W.qS)
    (w : #(insert c (sessionIds (under l gid))) ≤ q) : (room l' gid).bind c := by
  simp only [room, decide_eq_true_eq, ← contents_eq h]
  by_cases e : c ∈ sessionIds (under l gid)
  · exact .inl e
  · rw [card_insert_of_notMem e] at w; exact .inr (by omega)
theorem contents_bind (l : Notes G) (gid : Dig) (j S c msg) :
    sessionIds (under ((gid, j, .bind S c msg) :: l) gid) = insert c (sessionIds (under l gid)) := by
  simp [under, sessionIds]
end Rime.BoundSessions.Model.Caps
