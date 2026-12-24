import Sylvanite.Spec.Code.Pw.YardSealedCode
import Sylvanite.Proof.Impl.Pw.YardSealedPlays
import Sylvanite.Proof.Impl.Pw.YardCode
/-! The game with stand-ins, played by code/pw on the core's API. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem kept_code {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (tested real)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (Yard.kept X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first).Linear) :
    X.Same N (onKept X rates tenant tested real win)
      (Yard.kept X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first) :=
  X.same N hg (fun O => ⟨_, @kept_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ tested real win⟩)
    fun _ _ => by constructor <;> simp only [onKept, kept, yard]

end Sylvanite.Impl.Pw.YardPlay
