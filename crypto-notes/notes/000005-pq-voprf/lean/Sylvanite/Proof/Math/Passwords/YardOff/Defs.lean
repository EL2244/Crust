import Sylvanite.Proof.Math.Passwords.Aided.Raid
import Sylvanite.Proof.Math.Passwords.Aided.Kit
import Sylvanite.Proof.Math.Passwords.WebRaid.HallSlip
import Sylvanite.Proof.Math.Passwords.WebRaid.Hall
import Sylvanite.Proof.Math.Passwords.Yard.PlaysKit
/-! The raid with a look when hash queries count, and the goals on the way to the ideal world. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc

/-- The charged game in the ideal world is won no more often than in the world between, for a layer that echoes. -/
def EchoGoal : Prop := ∀ {Leak O G G' α RG RG'} {M : Model Bytes H} {W : World Bytes H O} {ok} hard (S : Scheme Bytes H Leak)
  (X : Simulator M W Leak) ver (C : Cast G RG G' RG') soft fee mild (m : Game G' RG' α) (g : Game G RG α)
  (τ : ∀ {K St SK}, ℕ → m.σ K St SK → m.σ K St SK) (P : C.Echoes m g ℕ Tagged ℕ), W.M.Pointwise ok →
  (∀ n s w t, P.R s w t → P.R (τ n s) w (g.tick n t)) → (m.charged τ fee).Linear →
  Nonempty (g.Lag mild fun x y => x → y) → Nonempty (C.Fair soft fee mild) → ∀ A,
    hybrid hard S X ver (m.charged τ fee) A true ≤ C.mid hard S X ver soft fee g id A true

namespace Web
variable [Raid.Channel] {α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate)

noncomputable def hallOff (win : ∀ {K St SK}, α → Hall K St SK → Prop) : Game Loud Loud.Ans α :=
  { hall shape rates true win with tick := fun n s => { s with site := s.site.ticked n } }

def guessedOff (off : Bool) (g : ℕ) (p : ℝ≥0∞) {K St SK} (x : Bytes) (s : Hall K St SK) : Prop :=
  s.site.pw.map Prod.snd = some x ∧ s.site.Fair off g (g + 1) p ∧ s.stop = none
def caughtOff (off : Bool) (g : ℕ) (p : ℝ≥0∞) {K St SK} (_ : Unit) (s : Hall K St SK) : Prop :=
  ∃ t, s.stop = some (some t) ∧ t.forged ∧ t.Fair off g g p

/-- Calls that run alike whatever has been counted. -/
def Loud.mild : Loud → Prop | .call (.corrupt _) => False | _ => True
def junkLoud : Loud := .call Raid.junkOp

variable {Leak O : Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes) (S : Scheme Bytes H Leak) (ver : Bool)

/-- In any ideal world, the hall is won no more often than the raid, apart from a slip. -/
def HallGoal : Prop := ∀ {W : World Bytes H O} (Y : Simulator M W Leak),
  ∃ mute : ∀ {α}, Adv M Leak Loud Loud.Ans α → Adv M Leak Raid.Op Raid.Op.Ans α,
    (∀ α (B : Adv M Leak Loud Loud.Ans α) b, Loud.weights.Bounds B b → Raid.Op.weights.Bounds (mute B) b) ∧
    (∀ off g p B, hybrid hard S Y ver (hallOff shape rates fun x s => s.slipped ∨ guessedOff off g p x s) B true ≤
      hybrid hard S Y ver (Raid.guessing shape rates off g p) (mute B) true +
        hybrid hard S Y ver (hallOff shape rates fun _ s => s.slipped) B true) ∧
    ∀ off g p B, hybrid hard S Y ver (hallOff shape rates fun x s => s.slipped ∨ caughtOff off g p x s) B true ≤
      hybrid hard S Y ver (Raid.forging shape rates off g p) (mute B) true +
        hybrid hard S Y ver (hallOff shape rates fun _ s => s.slipped) B true

/-- With a random oracle a slip is rare: it needs a collision or a preimage of zero. -/
def SlipGoal : Prop := ∀ (Y : Simulator M (World.rom Bytes H encD) Leak) a c, 1 ≤ a → 1 ≤ c → Steps Y a c →
  ∀ α (B : Adv M Leak Loud Loud.Ans α) b, Loud.weights.Bounds B b →
    hybrid hard S Y ver (hallOff shape rates fun _ s => s.slipped) B true ≤ romErr 0 (Raid.raidWork a c b)

end Web
end Sylvanite.Pw
