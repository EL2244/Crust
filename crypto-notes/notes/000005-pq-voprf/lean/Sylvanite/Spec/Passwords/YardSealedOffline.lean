import Sylvanite.Spec.Passwords.YardSealed
import Sylvanite.Spec.Passwords.YardOffline
/-! Secrecy of data keys on the whole web server (YardSealed.lean) with the counts of YardOffline.lean. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model
variable [Raid.Channel] (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) (tested : Bytes → Bool)

noncomputable def keptOff {α} (real : Bool) (win : ∀ {K St SK}, α → State K St SK → Prop) : Game Op Op.Ans α :=
  (kept shape rates tenant tested real win).charged
    (fun m s => ({ s.1 with book := (Raid.raid shape rates false fun (_ : Unit) _ => False).tick m s.1.book }, s.2)) Op.toll

noncomputable def sealedOff (off : Bool) (g : ℕ) (p : ℝ≥0∞) (real : Bool) :=
  keptOff shape rates tenant tested real fun (b : Bool) s => b ∧ s.book.Fair off g g p ∧ s.first = none

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ)
  (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞)

/-- The last term is for a record that opens to another data key, in either world. -/
def SealedOff : Prop := ∀ rates tenant tested off g p A b T, o.Covers Op.weights b T A →
  let G := sealedOff shape rates tenant tested off g p
  let b' := b.aided 2 8
  adv (Γ (G false) A) (Γ (G true) A) ≤ p + μ g (work b') + o.at' Op.weights b T (G false) A +
    o.at' Op.weights b T (G true) A + δ b'.calls (work b') + 2 * δ 0 (work b')

end Sylvanite.Pw.Yard
