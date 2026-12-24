import Gyre.Reshare.Proof.StrongJoin
import Gyre.Engine.Witness.Wider
/-! # The strong game with resharing is at least as easy to win as the ordinary one -/
noncomputable section
namespace Gyre.Reshare.Witness
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Coins View gyre gyreGood)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

/-- A signature that was given has a message with an excuse. -/
theorem given_excused {ω : Coins p} {s root m σ} (h : Reached gyre H E ω s) (g : Strong.Given H E ω s root m σ) : s.Excused root m := by
  have B := (reaches p gyre gyreGood H E ω).2 s h
  obtain ⟨name, w, b, r, M, j, V, v, note, k, o₁, o₂, i, hr, fit, hn, ha, ⟨n, hf⟩, rfl, -⟩ := g
  obtain ⟨-, -, a, u, hs⟩ := B.first.2 _ _ _ hf
  obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ hs
  have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some ha)
  obtain ⟨D, hd, U, rfl⟩ : ∃ D hd U, V = .dealt D hd :: U := by
    rcases V with _ | ⟨e, U⟩
    · cases hn
    · cases e <;> first | exact ⟨_, _, _, rfl⟩ | cases hn
  simp only [node, program_sign] at hn
  have e : note = _ := (congrArg (·.front.2.2) hn).symm
  obtain ⟨W, hW⟩ := Engine.Witness.note_echoed (i := i) (e ▸ hi)
  rw [← e] at hW
  have := B.echoed _ a x (.dealt D hd :: W ++ [.message (note.getD i ([], [])).2]) hx (by
    refine List.IsPrefix.trans ?_ ((List.prefix_append _ _).trans hV)
    simpa using hW)
  obtain ⟨ok, lst, -⟩ := B.listed hx
  refine ⟨name, w, b, r, M, .dealt D hd :: W, hr, ok.1, fit,
    this.trans ((count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans (Nat.add_le_add_right (card_le_card fun a ha => ?_) _))⟩
  exact mem_inter.2 ⟨(mem_filter.1 ha).1, lst a (mem_filter.1 ha).2⟩
/-- Each win of the ordinary game is a win of the strong game. -/
theorem strong_wider (NG N : ℕ) (𝒜 : Adversary p) :
    (World.plain H E).Pr (game gyre H E NG N 𝒜) ≤ (World.plain H E).Pr (Strong.game H E NG N 𝒜) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (game_mean NG N 𝒜).trans_le (le_of_le_of_eq ?_ (Strong.game_mean' NG N 𝒜).symm)
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ind_mono fun h => ?_
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun g => h.2.2.2.2.1 (given_excused (real_reached 𝒜 ω y hy) g), h.2.2.2.2.2⟩
end Gyre.Reshare.Witness
