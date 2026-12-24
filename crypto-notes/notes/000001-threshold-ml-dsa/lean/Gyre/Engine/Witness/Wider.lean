import Gyre.Engine.Proof.StrongTop
import Gyre.Engine.Proof.Reach
/-! # The strong game is at least as easy to win as the ordinary one -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

/-- A node of a signing program with a note stands after the echo of the message that the note names. -/
theorem note_echoed {S : Type} [CommRing S] [Algebra Fq S] {n w B : ℕ} {name : Name p} {s1 : Vec 5 S} {τ : ℕ → S} {V : View p}
    {i : ℕ} (hi : i < ((programIn gyre H E n s1 τ (.sign name w B)).run V).1.front.2.2.length) :
    ∃ W, W ++ [.message (((programIn gyre H E n s1 τ (.sign name w B)).run V).1.front.2.2.getD i ([], [])).2, .echoed] <+: V := by
  have hl : ((programIn gyre H E n s1 τ (.sign name w B)).run V).2 = true := by
    by_contra h
    simp only [programIn] at h hi
    split_ifs at h hi
    · rw [sign_eq] at h hi
      rw [(hole_batch τ _).notes _ V (by simpa using h)] at hi; simp at hi
    · rw [Plan.stop_run] at hi; simp [Plan.front] at hi
  obtain ⟨L, ⟨U, rfl⟩, hL⟩ := Plan.exists_locksAt _ V hl
  obtain ⟨-, e⟩ := sign_after H E hL
  rw [(e U).1] at hi ⊢
  dsimp only at hi ⊢
  obtain ⟨n', m, f, hne, e'⟩ := spend_set gyreGood H _ _ _ _ _ _ _ U (fun h => by rw [h] at hi; simp at hi)
  rw [e'] at hi ⊢
  rw [(spend_front gyreGood H _ _ _ _ n' m hne).2] at hi ⊢
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  obtain ⟨⟨⟩, -⟩ | ⟨W₁, W₂, rfl, -⟩ := f
  exact ⟨L ++ W₁, by simp only [List.append_assoc]; exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (List.prefix_append _ _))⟩
/-- A signature that was given has a message with an excuse. -/
theorem given_excused (hp : p.Ok) {ω : Coins p} {s name m σ} (h : Reached gyre H E ω s) (g : Strong.Given H E ω s name m σ) : s.Excused name m := by
  have B := (reaches p gyre gyreGood H E ω hp).2 s h
  obtain ⟨w, b, M, j, V, v, note, k, o₁, o₂, i, hn, ha, ⟨n, hf⟩, rfl, -⟩ := g
  obtain ⟨-, -, a, u, hs⟩ := B.first.2 _ _ _ hf
  obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ hs
  have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some ha)
  obtain ⟨D, hd, U, rfl⟩ : ∃ D hd U, V = .dealt D hd :: U := by
    rcases V with _ | ⟨e, U⟩
    · cases hn
    · cases e <;> first | exact ⟨_, _, _, rfl⟩ | cases hn
  rw [node_dealt] at hn
  have e : note = _ := (congrArg (·.front.2.2) hn).symm
  obtain ⟨W, hW⟩ := note_echoed (i := i) (e ▸ hi)
  rw [← e] at hW
  have := B.echoed _ a x (.dealt D hd :: W ++ [.message (note.getD i ([], [])).2]) hx (by
    refine List.IsPrefix.trans ?_ ((List.prefix_append _ _).trans hV)
    simpa using hW)
  refine ⟨w, b, M, .dealt D hd :: W, this.trans ((count_le fun a ha => mem_filter.2 ⟨mem_univ _, ha⟩).trans ?_)⟩
  exact Nat.add_le_add_right (card_filter_le _ _) _
/-- Each win of the ordinary game is a win of the strong game. -/
theorem strong_wider (hp : p.Ok) (NG N : ℕ) (𝒜 : Adversary p) :
    (World.plain H E).Pr (game gyre H E NG N 𝒜) ≤ (World.plain H E).Pr (Strong.game H E NG N 𝒜) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (game_mean NG N 𝒜).trans_le (le_of_le_of_eq ?_ (Strong.game_mean' NG N 𝒜).symm)
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ind_mono fun h => ?_
  exact ⟨h.1, h.2.1, fun g => h.2.2.1 (given_excused hp (real_reached 𝒜 ω y hy) g), h.2.2.2⟩
end Gyre.Engine.Witness
