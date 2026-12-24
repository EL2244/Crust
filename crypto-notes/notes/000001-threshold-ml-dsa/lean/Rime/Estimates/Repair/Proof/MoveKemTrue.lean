import Rime.Estimates.Repair.Proof.MoveKemEnds
import Rime.Estimates.Repair.Proof.MoveKemGiveHonest
import Rime.Estimates.Repair.Proof.MoveKemOther
import Rime.Estimates.Repair.Proof.MoveKemTake2
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
theorem couple_all (x : Call T) (u : (Over G × Still.State T) × Tab (V3 T))
    (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) (r : Rel u v) : Couple c x u v := by
  obtain ⟨⟨s, t⟩, A⟩ := u; obtain ⟨⟨st, b⟩, B⟩ := v
  obtain ⟨e, ag, hg⟩ := r
  obtain rfl : st = (s, t) := e
  cases hl : s.lost
  · have g := hg hl
    cases x with
    | publish k r q => exact couple_publish c k r q t b A B hl g ag
    | give n q ek => exact couple_give c n q ek t b A B hl g ag
    | take k r q l => exact couple_take c k r q l t b A B hl g ag
    | other h w y => exact couple_other c h w y t b A B hl g ag
    | _ => apply couple_act c t b A B hl g ag <;> intros <;> simp
  · exact couple_lost c x t b A B hl ag
theorem kems_one (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (opened T c).chance ((moves 1 T).run A) ≤ (lastingG G true).chance ((toLasting T c).run A) :=
  kems_true c (couple_all c) A
end Rime.Estimates.Repair.Moves.Kem
