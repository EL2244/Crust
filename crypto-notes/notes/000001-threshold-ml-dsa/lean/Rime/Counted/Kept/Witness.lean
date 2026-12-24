import Rime.Counted.Kept.Proof.Library.SoundFit
import Rime.Counted.Witness.Proof.Code
open Common Cost Rime.Counted.Kept.Library
noncomputable section
namespace Rime.Counted.Kept.Witness
open Rime Rime.Counted Rime.Counted.Witness
open Common (Bytes Out)
open Cost.Data (code)

/-- A table of true answers that answers each code of a call below. -/
def Full (E : Library) {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ z, Data (R' z)] : Prop :=
  ∃ w, Kept.Truly E R' (2 ^ 23) w ∧ ∀ z : Q', ∃ a, w (.inl (code z)) = some a
/-- Such tables exist in the five libraries, so the clause on values in Chained binds each call. -/
theorem tables (x : Caps) (D y) (H : Hyps x D) : let E := library x D y
    Full (E 0) (Shake.Signs x.L Bytes) ∧ Full (E 1) Decaps ∧ Full (E 2) Use.Ans ∧ Full (E 3) Nothing ∧
    Full (E 4) fun _ : Bytes => Out := by
  obtain ⟨-, a, -, b, c, d⟩ := fits x D H
  refine ⟨Sound.truly_full ?_, Sound.truly_full fun _ => ⟨none, b _⟩, Sound.truly_full fun u => ?_, Sound.truly_full (·.elim), Sound.truly_full fun _ => ⟨0, d _⟩⟩
  · rintro ((z | z) | z)
    exacts [⟨0, a (.inl z) _⟩, ⟨0, a (.inr z) _⟩, ⟨none, show 1 ≤ 2 ^ 23 by decide⟩]
  · have : Nonempty u.Ans := by cases u <;> infer_instance
    exact ⟨this.some, c u _⟩
end Rime.Counted.Kept.Witness
