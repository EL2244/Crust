import Sylvanite.Spec.Code.Pw.YardOffCode
import Sylvanite.Proof.Impl.Pw.YardCode
import Sylvanite.Proof.Impl.Pw.CrowdOffKit
import Sylvanite.Proof.Math.Passwords.YardOff.Lin
/-! The raid on the whole web server with offline search, played by code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem yardOff_code {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first).Linear) :
    X.Same N (onYardOff X rates tenant win) (yardOff X.shapes (ratesV rates) tenant fun a s => win a s.book s.first) :=
  X.same N hg (fun O => ⟨_, (@yard_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ win).charged _
    fun _ _ _ h => have z := h.site
      { h with eq := by rw [h.eq]; rfl, site := ⟨rfl, z.secrets, z.keys, z.pw, z.cache, z.jobs, z.opened, z.made⟩ }⟩)
    fun _ _ => by constructor <;> simp only [onYardOff, CodeGame.charged, onYard, yard]

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)

variable {o work μ δ}
theorem raidedOffOnCode (c : RaidedOff X.shapes X.played o work μ δ) : RaidedOffOnCode X N o work μ δ where
  guessing r t off g p A b T O ht h := ((yardOff_code X N r ht
    (fun x b f => b.pw.map Prod.snd = some x ∧ b.Fair off g (g + 1) p ∧ f = none) (guessingOff_linear _ _ t off g p) A).1 O true).trans_le
      (c.guessing _ t off g p _ b T (covers_of (clip_cost _) h))
  forging r t off g p A b T O ht h := ((yardOff_code X N r ht (fun _ _ f => ∃ b ∈ f, b.Fair off g g p)
    (forgingOff_linear _ _ t off g p) A).1 O true).trans_le (c.forging _ t off g p _ b T (covers_of (clip_cost _) h))

end Sylvanite.Impl.Pw.YardPlay
