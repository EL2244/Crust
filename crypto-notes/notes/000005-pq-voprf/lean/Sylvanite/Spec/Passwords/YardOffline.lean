import Sylvanite.Spec.Passwords.Yard
import Sylvanite.Spec.Passwords.CrowdOffline
/-!
The raid on the whole web server with offline search, for classical adversaries. The game is that of Yard.lean, but
from the corruption of a key that is exposed at any time each hash query is a guess. So are two for each answer, to any
user and whether or not it is read, since a call with another password can test that password. The OPRF's term is taken
at this game, so it counts the calls of all users. Argon2id is not counted.
-/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model
variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)

def Op.toll : Op → ℕ | .answer .. => 2 | _ => 0

noncomputable def yardOff {α} (win : ∀ {K St SK}, α → State K St SK → Prop) : Game Op Op.Ans α :=
  (yard shape rates tenant win).charged
    (fun m s => { s with book := (Raid.raid shape rates false fun (_ : Unit) _ => False).tick m s.book }) Op.toll

variable (off : Bool) (g : ℕ) (p : ℝ≥0∞)
noncomputable def guessingOff := yardOff shape rates tenant fun (x : Bytes) s =>
  s.book.pw.map Prod.snd = some x ∧ s.book.Fair off g (g + 1) p ∧ s.first = none
noncomputable def forgingOff := yardOff shape rates tenant fun (_ : Unit) s => ∃ b ∈ s.first, b.Fair off g g p

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ)
  (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞)

/-- The last term is for a record that opens to another data key. -/
structure RaidedOff : Prop where
  guessing : ∀ rates tenant off g p A b T, o.Covers Op.weights b T A →
    let G := guessingOff shape rates tenant off g p
    let b' := b.aided 2 8
    Γ G A true ≤ p + μ (g + 1) (work b') + o.at' Op.weights b T G A + δ b'.calls (work b') + δ 0 (work b')
  forging : ∀ rates tenant off g p A b T, o.Covers Op.weights b T A →
    let G := forgingOff shape rates tenant off g p
    let b' := b.aided 2 8
    Γ G A true ≤ p + μ g (work b') + o.at' Op.weights b T G A + δ b'.calls (work b') + δ 0 (work b')

end Sylvanite.Pw.Yard
