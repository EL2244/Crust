import Rime.Witness.Controls.Run
import Rime.Witness.Controls.Tight
import Rime.Witness.Controls.TightRunStatement
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Recorded
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_bind_iff path_map_iff)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans}
theorem fst_whole (x u D d k least weak) : Prod.fst <$> whole (W := W) x u D d k least weak =
    play setup (plain x) (fun f s => (· || decide (s.vk u = s.vk W.h)) <$> final k least weak f s) (tallied (Φ := typed _) (winner u D d)) := by
  rw [whole, host_plain]
  refine (play_map ..).symm.trans ?_
  refine congrArg (setup >>= ·) (funext fun y => ?_)
  have e : tallied (Φ := typed _) (winner u D d) y.1 = (fun r => (r.1.toOption.getD d, r.2)) <$>
    tallied (Φ := typed _) (fun vk => (taken u D vk).run) y.1 := Common.serve_map ..
  rw [e]
  erw [Common.serve_map]
  rw [bind_map_left]
  exact congrArg _ (funext fun r => Functor.map_map ..)
theorem whole_ends (w : WorksIn g) (few : ρ.n ≤ 5) (t : 1 ≤ ρ.t) (n : ρ.n = ρ.t + 2) {u : Fin ρ.n} (hu : u.val = ρ.t) (hh : W.h.val = ρ.t + 1)
    (hC : W.C = Iio u) {D : PieceSet (setting ρ W)} (uD : u ∈ D.1) (hD : W.h ∈ D.1) {d} {k : Counts} {least weak e} (hN : 2 ≤ k.qRun) (hR : 1 ≤ k.qG) {o}
    (c : Path g (whole ⟨false, e⟩ u D d k least weak) o) :
    (o.2 = false ∧ (2 ^ 12 ≤ k.qH → o.1 = true)) ∨ o.2 = true ∧ ¬ Passes W ∧ ∃ sid, Live.val g (every u sid) = none := by
  have calls (vk) : Law.Calls Sum.isLeft (taken u D vk).run (2 ^ 12) := Law.calls_mono (taken_calls few weighs_calls u D vk) (by decide)
  rw [whole, host_plain] at c
  obtain ⟨y, c₀, c₁⟩ := path_bind_iff.1 c
  obtain ⟨⟨⟨v, m⟩, s⟩, c₂, c₃⟩ := path_bind_iff.1 c₁
  obtain ⟨b, c₄, q⟩ := path_map_iff.1 c₃
  subst q
  obtain ⟨seed, e₀, hv⟩ := path_opening c₀
  obtain ⟨c₅, le⟩ := tally c₂
  have := walk w t n hu hh hC D uD hD hN hR least weak e seed y.1 hv v s (e₀ ▸ c₅)
  cases v with
  | ok f =>
    refine .inl ⟨@decide_eq_false _ (_) (fun h : Except.ok f = .error true ∧ s.vk u ≠ s.vk W.h => nomatch h.1), fun hq => ?_⟩
    rw [this m (by have := le _ (calls _); omega) _ c₄]; rfl
  | error b' =>
    by_cases a : s.vk u = s.vk W.h
    · exact .inl ⟨@decide_eq_false _ (_) fun h : Except.error b' = .error true ∧ s.vk u ≠ s.vk W.h => h.2 a, fun _ => Bool.or_eq_true_iff.2 (.inr (decide_eq_true a))⟩
    · exact .inr ⟨@decide_eq_true (Except.error b' = .error true ∧ s.vk u ≠ s.vk W.h) (_) ⟨congrArg _ this.1, a⟩, this.2.resolve_left a⟩
/-- The control for primitives that may fail. -/
theorem forgesInRun : Forges := by
  intro ρ hρ n W u w hu hh hC D uD hD d k least weak e hN hR
  obtain ⟨few, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 5 ∧ 1 ≤ ρ.t) ρ hρ
  refine ⟨fun hq => ?_, fun ⟨z, key, lab, E, h₁, h₂⟩ => lt_one (chosen_mem key lab) fun b c => ?_, fun w' ps => eq_zero fun g b c => ?_⟩
  · rw [winOrEqual, host_plain]
    refine le_of_le_of_eq ?_ (chance_on ..).symm
    refine le_of_le_of_eq (win_or Ora.law (whole ⟨false, e⟩ u D d k least weak) Prod.fst (fun o => o.1.2 = true ∨ ¬ WorksAt o.2) fun g o c => ?_)
      (congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) (fst_whole ..))
    by_cases a : WorksAt o.2
    · exact (whole_ends ⟨w, works_filled a⟩ few t n hu hh hC uD hD hN hR (path_filled c)).imp (·.2 hq) fun h => .inl h.1
    · exact .inr (.inr a)
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    have f := chosen_fits w z key lab
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted f c))
    rcases whole_ends f few t n hu hh hC uD hD hN hR (path_agree c (path_noted c)) with a | ⟨-, -, sid, a⟩
    · cases a.1.symm.trans h
    · rw [val_every (fun C => (0, E C)) fun C => chosen_piece (by omega) h₁ .., if_pos fun i _ => h₂ i] at a
      cases a
  · replace c := path_map_iff.1 c
    obtain ⟨o, c, rfl⟩ := c
    refine decide_eq_false fun h => h.elim (fun h => ?_) (· (works_noted (w'.fits g) c))
    rcases whole_ends (w'.fits g) few t n hu hh hC uD hD hN hR (path_agree c (path_noted c)) with a | a
    · cases a.1.symm.trans h
    · exact a.2.1 ps
end Rime.Witness.Controls.Tight
