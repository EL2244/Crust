import Gyre.Band.Reshare.Strong.Main
import Gyre.Band.Reshare.Witness
import Gyre.Engine.Proof.Reach
/-! # The strong game with resharing and wide masks is at least as easy to win as the ordinary one -/
noncomputable section
namespace Gyre.Reshare.BandStrong
open Common Classical Finset
open Gyre.Engine (Setup Coins View)
open Gyre.Band.Engine (band good)
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat}

open Gyre.Engine in
/-- A node of a signing program with a note stands after the echo of the message that the note names. -/
theorem note_echoed {S : Type} [CommRing S] [Algebra Fq S] {n w B : ℕ} {name : Engine.Name p} {s1 : Vec 5 S} {τ : ℕ → S} {V : View p}
    {i : ℕ} (hi : i < ((programIn band H E n s1 τ (.sign name w B)).run V).1.front.2.2.length) :
    ∃ W, W ++ [.message (((programIn band H E n s1 τ (.sign name w B)).run V).1.front.2.2.getD i ([], [])).2, .echoed] <+: V := by
  have hl : ((programIn band H E n s1 τ (.sign name w B)).run V).2 = true := by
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
  obtain ⟨n', m, f, hne, e'⟩ := spend_set good H _ _ _ _ _ _ _ U (fun h => by rw [h] at hi; simp at hi)
  rw [e'] at hi ⊢
  rw [(spend_front good H _ _ _ _ n' m hne).2] at hi ⊢
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
  obtain ⟨⟨⟩, -⟩ | ⟨W₁, W₂, rfl, -⟩ := f
  exact ⟨L ++ W₁, by simp only [List.append_assoc]; exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (List.prefix_append _ _))⟩
/-- A signature that was given has a message with an excuse. -/
theorem given_excused {ω : Coins p} {s root m σ} (h : Reached band H E ω s) (g : Given H E ω s root m σ) : s.Excused root m := by
  have B := (reaches p band good H E ω).2 s h
  obtain ⟨name, w, b, r, M, j, V, v, note, k, o₁, o₂, o₃, i, hr, fit, hn, ha, ⟨n, hf⟩, rfl, -⟩ := g
  obtain ⟨-, -, a, u, hs⟩ := B.first.2 _ _ _ hf
  obtain ⟨x, hx, hV, -⟩ := B.said _ _ _ hs
  have hi : i < note.length := List.mem_range.1 (List.mem_of_find?_eq_some ha)
  obtain ⟨D, hd, U, rfl⟩ : ∃ D hd U, V = .dealt D hd :: U := by
    rcases V with _ | ⟨e, U⟩
    · cases hn
    · cases e <;> first | exact ⟨_, _, _, rfl⟩ | cases hn
  simp only [node, program_sign] at hn
  have e : note = _ := (congrArg (·.front.2.2) hn).symm
  obtain ⟨W, hW⟩ := note_echoed (i := i) (e ▸ hi)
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
    (World.plain H E).Pr (Reshare.game band H E NG N 𝒜) ≤ (World.plain H E).Pr (game H E NG N 𝒜) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (game_mean NG N 𝒜).trans_le (le_of_le_of_eq ?_ (game_mean' NG N 𝒜).symm)
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ind_mono fun h => ?_
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun g => h.2.2.2.2.1 (given_excused (real_reached 𝒜 ω y hy) g), h.2.2.2.2.2⟩
/-- Control: a forger that plays one key generation and names a signature wins the strong game with a positive chance. -/
theorem winnable (H E) : ∃ (𝒜 : Adversary (Witness.nine 7244)) (NG N : ℕ), 0 < (World.plain H E).Pr (game H E NG N 𝒜) :=
  let ⟨𝒜, NG, N, h⟩ := Band.Reshare.Witness.winnable_nine H E []
  ⟨𝒜, NG, N, h.trans_le (strong_wider ..)⟩
end Gyre.Reshare.BandStrong
