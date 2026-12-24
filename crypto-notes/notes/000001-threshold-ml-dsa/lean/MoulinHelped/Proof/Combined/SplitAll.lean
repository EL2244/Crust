import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Combined.SplitLast
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.RealYSplitBoxEq
import MoulinHelped.Proof.RealYSplitCount
import MoulinHelped.Proof.RealYSplitMark
import MoulinHelped.Proof.RealYSplitSteps
open Common.Hop
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove
open Common (Gains onBelow)

theorem pass_near {G : Setup} {k : Kit G} {α : Type} (hk : k.Ok) {A : ByteAdversary G α} {v : Gains} {N : ℕ}
    (hv : v.Bounds isOra A) (hN : Sends isOra A N) : Near ((ByteMove.pass k α).chance A) 0
      (max 0 (v.freshX 2 (calls N) 1 (1 / 2 ^ 512))) (max 0 (v.freshE 2 (calls N) 1 (1 / 2 ^ 512)) + 1 / 2 ^ 256) := by
  obtain ⟨u, s2⟩ := markCounts G k α hk A v N hv hN
  obtain ⟨prof, st⟩ := botSteps G k hk
  have O := tools.owns _ _ _ _ _ _ _ _ (bot k) Linking.Sec.isOra (onBelow (· matches .ask _)) ((aboveMark k α).run A) _ s2
  have own := O.2.2 _ (calls N - 2 ^ 3 * (N + 2)) (by unfold calls; omega) (O.1 _ _ st)
  have B := (tools.passes _ _ _ _ _ _ _ _ (bot k) _ _ _ prof).1 ⟨(({ pk := fun _ => [] } : Safe G), fun _ => 0, [])⟩
    ((aboveMark k α).run A) _ _ own u
  have e : calls N - 2 ^ 3 * (N + 2) + 2 ^ 3 * (N + 2) = calls N := by unfold calls; omega
  refine near_box (tools.redraws Fun Bytes Stream ((bot k).run ((aboveMark k α).run A))
    ((((v.under (2 * ·) (2 ^ 3 * (N + 2))).under id 0).under (max · 1) 0).under (max · 1) (calls N - 2 ^ 3 * (N + 2))) 1 (1 / 2 ^ 512)
    false (by positivity) ?_) ((markEq G k α A).trans (boxEq G k _)) (boxNew G k _) ?_ ?_
  · convert B using 2
    rename_i x
    cases x <;> rfl
  all_goals
    simp only [Gains.under, id, max_self, mul_zero, add_zero, zero_add, one_mul, mul_one, e]
    exact le_max_right _ _
theorem split : Split := fun _ k _ last B _ M ok hv hM =>
  near_split (pass_near ok hv fun i => Law.calls_mono (hM i) (by unfold big; omega)) (Split.game_le k last B)
    ENNReal.toReal_nonneg (add_nonneg (le_max_left _ _) (by positivity)) (le_max_left _ _)
end MoulinHelped.OnBytes
