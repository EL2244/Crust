import Rime.Estimates.Repair.Proof.MoveKemEnds
import Rime.Estimates.Repair.Proof.MoveKemGiveF6
import Rime.Estimates.Repair.Proof.MoveKemTakeF3
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
variable {G : Setting} {T : Signer G} [M : Caps] (c : Win)
def GiveF : Prop := ∀ (n : ℕ) (q : Party G) (ek : G.W.kem.EK) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T))
  (B : Tab (V5 T)), s.lost = false → GoodF s b.1 A B → (∀ o, A (.inr o) = B (.inl (.inr o))) →
    CoupleF c (.give n q ek) ((s, t), A) (((s, t), b), B)
theorem couple_all_ofF (give : GiveF (T := T) c) (x : Call T) (u : (Over G × Still.State T) × Tab (V3 T))
    (v : ((Over G × Still.State T) × (Bk G × Unit)) × Tab (V5 T)) (r : RelF u v) : CoupleF c x u v := by
  obtain ⟨⟨s, t⟩, A⟩ := u; obtain ⟨⟨st, b⟩, B⟩ := v
  obtain ⟨e, ag, hg⟩ := r
  obtain rfl : st = (s, t) := e
  cases hl : s.lost
  · have g := hg hl
    cases x with
    | publish k r q => exact couple_publishF c k r q t b A B hl g ag
    | give n q ek => exact give n q ek t b A B hl g ag
    | take k r q l => exact couple_takeF c k r q l t b A B hl g ag
    | other h w y => exact couple_otherF c h w y t b A B hl g ag
    | _ => apply couple_actF c t b A B hl g ag <;> intros <;> simp
  · exact couple_lostF c x t b A B hl ag
theorem good_startF (vk : Party G → Option G.W.identity.VK) {A : Tab (V3 T)} {B : Tab (V5 T)} (hA : ∀ z, A (.inl z) = none)
    (hB : ∀ z, B (.inl (.inl z)) = none) (hw : ∀ w, B (.inr w) = none) : GoodF (over0 vk) book0 A B :=
  ⟨rfl, fun z _ => (hA z).trans (hB z).symm, nofun, nofun, fun _ _ => hw _, fun _ _ h => absurd (hw _) h, nofun, List.nodup_nil,
    fun z _ _ _ _ => hB z, nofun, nofun, nofun, nofun, fun _ => Nat.zero_le _, List.nodup_nil, nofun, .nil, fun _ _ => hA _,
    fun _ => hB _⟩
theorem kems_two_of (give : GiveF (T := T) c) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (lastingG G false).chance ((toLasting T c).run A) ≤ (opened T c).chance ((moves 2 T).run A) := by
  have e := ends c 2 false RelF (fun _ _ r => ⟨r.1, r.2.1⟩)
    (fun vk _ _ _ ag hA hB hw => ⟨rfl, ag, fun _ => good_startF vk hA hB hw⟩) (couple_all_ofF c give) A
  rw [← flatL_chance, ← e, flat_chance]
theorem kems_two (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (lastingG G false).chance ((toLasting T c).run A) ≤ (opened T c).chance ((moves 2 T).run A) :=
  kems_two_of c (fun n q ek _ t b A B hl g ag => couple_giveF c n q ek t b A B hl g ag) A
end Rime.Estimates.Repair.Moves.Kem
