import Sylvanite.Proof.Impl.Pw.YardSealedCode
import Sylvanite.Proof.Impl.Pw.CrowdOffKit
import Sylvanite.Proof.Math.Passwords.YardOff.SealedLin
import Sylvanite.Spec.Code.Pw.YardSealedOff
/-! Secrecy of data keys with offline search, on code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices)

theorem keptOff_code {α} (rates) {tenant : Bytes} (ht : tenant.length < 2 ^ 20) (tested real)
    (win : ∀ {K St SK}, α → Raid.Site K St SK → Option (Raid.Site K St SK) → Prop)
    (hg : (keptOff X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first).Linear) :
    X.Same N (onKeptOff X rates tenant tested real win)
      (keptOff X.shapes (ratesV rates) tenant tested real fun a s => win a s.book s.first) :=
  X.same N hg (fun O => ⟨_, (@kept_follows _ O (X.hs O) _ _ _ _ _ (X.spec O) _ ht (X.tame O) rates _ tested real win).charged _
    fun _ _ _ ⟨h, e⟩ => have z := h.site
      ⟨{ h with eq := by rw [h.eq]; rfl, site := ⟨rfl, z.secrets, z.keys, z.pw, z.cache, z.jobs, z.opened, z.made⟩ }, e⟩⟩)
    fun _ _ => by constructor <;> simp only [onKeptOff, CodeGame.charged, onKept, kept, yard]

variable {o : Oprf M (Option Bool)} {work : Budget → ℕ} {μ δ : ℕ → ℕ → ℝ≥0∞}
theorem sealedOffOnCode (c : SealedOff X.shapes X.played o work μ δ) : SealedOffOnCode X N o work μ δ := by
  intro r t tested off g p A b T O ht h G _ _ _
  have k x := (keptOff_code X N r ht tested x (fun (x : Bool) b f => x ∧ b.Fair off g g p ∧ f = none)
    (sealedOff_linear _ _ _ _ off g p x) A).1 O true
  have e : (G true O).clip (M := M) (Leak := Option Bool) A = (G false O).clip A :=
    clip_congr (by simp only [G, onSealedOff, onKeptOff, CodeGame.charged, onKept, kept])
      (by simp only [G, onSealedOff, onKeptOff, CodeGame.charged, onKept, kept]) A
  exact (gap_of (k false) (k true) (by beta_reduce; erw [e]; rfl)).trans_le
    (c (ratesV r) t tested off g p ((G false O).clip A) b T (covers_of (clip_cost _) h))

end Sylvanite.Impl.Pw.YardPlay
