import MoulinCores.Witness.Engine.First.Check
import MoulinCores.Witness.Engine.First.Honest.After
import SeedEngine.Proof.Pads

/-! # The game's test of Check, under any tag keys -/
noncomputable section
namespace MoulinCores.Run.First.Honest.Late.Keys
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First Wire.First.Witness Wire.First.Witness.Run Wire.First.Ends
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C' : Sets p.Party p.f}
/-- The code that the game runs for a message of the last stage. -/
def code (s : Home F ∅ C') (key : Key) (r : MoulinCores.Request p) (a : Name) (v : View) (j : p.Party) :=
  ownSend panel ∅ C'.1 r.crew (s.named r a (r.nonce a.2) v.kit) (fun i => F.embQ (key.2.2 i))
    (s.base.points key j a (r.nonce a.2) v.kit) (s.masks j a) (s.base.noise a j) (r.nonce a.2) j (.stage a p.last v)
theorem send_eq {Q A} (s : Home F ∅ C') (key r a v j) : s.send (Q := Q) (A := A) panel key r j (.stage a p.last v) = First.after (code panel s key r a v j) := rfl
/-- The game's own test of Check passes under any tag keys, on the messages that the game sends, with their pads. -/
theorem game_check {ε : ℝ} (hR : Ok F.rings panel ε) (H T) (s : Home F ∅ C') (key : Key) (r : MoulinCores.Request p) (a : Name) (v : View) (i : p.Party)
    (hi : i ∈ p.signers r.crew) (hS : #C'.1 < #(p.signers r.crew)) (M : p.Party → (Label.stage (R := F.rings) a p.last v).Msg)
    (hM : ∀ j ∈ p.signers r.crew, fixed (oracles H T) (code panel s key r a v j) = .pure (M j)) (kept : s.kept a i = (M i).2.2 i)
    (ζ : Tag F.rings) (y₁ y₂) (ξ' : Vec 6 Fq)
    (masks : ∀ j ∈ p.signers r.crew, s.masks j a i = (F.rings.pointOf C'.1 j .low (default, y₁) ζ.1, F.rings.pointOf C'.1 j .top (default, y₂) ζ.2))
    (got : replies (s.shown i a.1) a.2 i = tagOf (tagKey C'.1 s.more.key.tagKey (T .tagKeys) i)
      (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead i a) v.top y)) (fun l => F.embQ (ξ' l)) - ζ)
    (low : v.low = ξ' + moved (s.shown i a.1) a.2 - 16 * scale (n := 6) v.chal (fun l => (key.2.2 l : Fq))) :
    Checks T s (∑ j ∈ (p.signers r.crew).erase i, ((Label.stage (R := F.rings) a p.last v).shown j (M j)).2.2 i) a i v := by
  let l : Label F.rings := .stage a p.last v
  let from' (j) (y : Lot) : y.Msg F.rings := ∑ u ∈ (panel r.crew \ p.signers r.crew) \ ∅, T (.hands y) u j
  let hand (j) := joined (from' j (.pool v.kit.1)) (from' j (.kit v.kit)) (from' j (.nonce (r.nonce a.2)))
  let t (j) := ownTerm panel C'.1 r.crew (s.named r a (r.nonce a.2) v.kit) (Wire.First.Witness.drawn T v.kit) (fun i => F.embQ (key.2.2 i))
    (s.base.points key j a (r.nonce a.2) v.kit) (fun _ => (F.rings.pointOf C'.1 j .low (default, y₁) ζ.1, F.rings.pointOf C'.1 j .top (default, y₂) ζ.2))
    (s.base.noise a j) (hand j) 0 j l (p.signers r.crew)
  let pad (j) : l.Msg := ∑ u ∈ (p.signers r.crew).erase j, signed j u (T (.pads l) s(j, u))
  have each (j) (hj : j ∈ p.signers r.crew) : (M j).2.2 i = (t j).2.2 i + (pad j).2.2 i := by
    have e : fixed (oracles H T) (code panel s key r a v j) = .pure (l.gather r.crew j fun O =>
        ownTerm panel C'.1 r.crew (s.named r a (r.nonce a.2) v.kit) (Wire.First.Witness.drawn T v.kit) (fun i => F.embQ (key.2.2 i))
          (s.base.points key j a (r.nonce a.2) v.kit) (s.masks j a) (s.base.noise a j) (hand j) 0 j l O +
          ∑ u ∈ (O \ ∅).erase j, signed j u (T (.pads l) s(j, u))) := rfl
    have e' := (PMF.mem_support_pure_iff ..).1 (((hM j hj).symm.trans e) ▸ (PMF.mem_support_pure_iff (M j) (M j)).2 rfl)
    rw [e']
    simp only [l, Label.gather, if_true, if_pos hi, sdiff_empty, Prod.snd_add, Pi.add_apply, t, pad, ownTerm, masks j hj]
  have pads : ∑ j ∈ p.signers r.crew, (pad j).2.2 i = 0 := by
    have := congrArg (fun m : l.Msg => m.2.2 i) (SeedEngine.Proof.Pad.sum_signed (p.signers r.crew) (T (.pads l)))
    let φ : l.Msg →+ Tag F.rings := ⟨⟨fun m => m.2.2 i, rfl⟩, fun _ _ => rfl⟩
    exact (map_sum φ pad _).symm.trans this
  have others : ∑ j ∈ (p.signers r.crew).erase i, (l.shown j (M j)).2.2 i = ∑ j ∈ (p.signers r.crew).erase i, (M j).2.2 i :=
    sum_congr rfl fun j hj => update_of_ne (ne_of_mem_erase hj).symm ..
  have all := Tags.check_true panel C'.1 hR r.crew hS (s.named r a (r.nonce a.2) v.kit) (Wire.First.Witness.drawn T v.kit) (fun l => (key.2.2 l : Fq)) ξ'
    (moved (s.shown i a.1) a.2) (fun y => F.rings.upTop (F.rings.digitsOf (s.base.lead i a) v.top y)) ζ y₁ y₂
    (fun j => s.base.points key j a (r.nonce a.2) v.kit) (s.base.noise a) hand 0 a p.last v i
  unfold Checks
  rw [others, kept, sum_erase_add _ _ hi, sum_congr rfl each, sum_add_distrib, pads, add_zero, got, low]
  exact all

end MoulinCores.Run.First.Honest.Late.Keys
