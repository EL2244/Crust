import Moulin.CcaJoin
import MoulinBinary.End
/-! Forgery on the binaries, down to MLWE, SelfTargetMSIS and IND-CCA of ML-KEM. -/
namespace Threshold.Moulin.On
open Skel Processor
open E2E (advMLWE succSTM)
open E2E.RO (ccaOf)

/-- SecureOn, with IND-CCA in the place of the game with many keys. The solver asks at most all queries, and each of the k r adversaries
decapsulates at most 2^9 n times. -/
def SecureCca {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
    (red : (Num → Com) → Prog (CmdOn ι) Ans Forgery → (n k r g : Nat) → Red) : Prop :=
  ∀ (W : Num → Com) (A : Prog (CmdOn ι) Ans Forgery) (q n k r g : Nat) (γ δ : Rat), (∀ d, (W d).Fit) → Spread γ → Fails δ → q ≤ 2 ^ 252 →
    n ≤ 2 ^ 59 → A.Budget (off B code) 0 → A.Budget (·.1.isXof) q → A.Budget (·.1.isCall) n → A.Budget (·.1.isMake) k →
    A.Budget (·.1.isKeyRun) r → A.Budget (·.1.isKeygen) g →
    let all := q + 2 ^ 33 * (n + 1)
    let R := red W A n k r g
    Processor.wins (fun w c => step (machine B code c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w Fips.verify o) A ≤
      21 / 20 * (g * (153 / 100 * (advMLWE R.dist + succSTM R.solve) + 1 / 2 ^ 195 + seeds all n) + viaCca k r (2 ^ 9 * n) R.kem γ δ +
        delta γ all n (k * r)) ∧
    (∀ sb M t, Prog.Budget (fun _ => 1) (R.solve sb M t) all) ∧
    ∀ u t e x y, (ccaOf mlkem.toKem k r R.kem u t e x y).Budget (fun _ => 1) (2 ^ 9 * n)
theorem cca_of {ι : Type} {B : ι → Binary Entry} {code red} (h : SecureOn B code red) : SecureCca B code red :=
  fun W A q n k r g γ _ a s f b c d e i j l m =>
    let t := h W A q n k r g γ a s b c d e i j l m
    have z := kem_cca t.1 t.2.2 (fun x => by cases x <;> simp [E2E.RO.KemQ.isDec]) s f
    ⟨z.1, t.2.1, z.2⟩
/-- **Security of the machine code, on IND-CCA.** -/
theorem secureCca : SecureCca (moulin JCode.entry) JCode.entry (reduce (shows JCode.entry) JCode.entry fits) := cca_of secure
/-- info: 'Threshold.Moulin.On.secureCca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.On.secureCca
/-- info: 'Threshold.Moulin.kem_cca' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.kem_cca
end Threshold.Moulin.On
