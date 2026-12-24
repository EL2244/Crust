import Moulin.UStep
import SpongeJoin.JStepE
import SpongeJoin.JCoinsA
/-! What depends on ML-KEM or on the pad in Moulin/UStep, with ML-KEM over its oracle and a table for the pad. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical Ty
variable [Kit]
variable {E : Env} {Ω : Pt → Big} {t t' t₁ : RWorld K} {b b' : BK} {u L : Lim} {U : Setup}

theorem play_ask {α : Type} {c : RCmd K} {k : RAns K → RC α} {r} (g : Gives Ω (playR codec L U E (.ask c k) t b) r) :
    ∃ a t₁ b₁, Gives Ω ((rctrl U L.cap E L.n false t c).via (boxP codec L.k L.r) b) ((a, t₁), b₁) ∧ Gives Ω (playR codec L U E (k a) t₁ b₁) r := by
  unfold playR at g
  rw [Prog.via, via_bind'] at g
  obtain ⟨⟨⟨a, t₁⟩, b₁⟩, g1, g2⟩ := Gives.bind_iff.1 g
  exact ⟨a, t₁, b₁, g1, g2⟩
theorem play_bind {α β : Type} {T : RC α} {f : α → RC β} {r} (g : Gives Ω (playR codec L U E (T.bind f) t b) r) :
    ∃ a t₁ b₁, Gives Ω (playR codec L U E T t b) ((a, t₁), b₁) ∧ Gives Ω (playR codec L U E (f a) t₁ b₁) r := by
  unfold playR at g
  rw [via_bind', via_bind'] at g
  obtain ⟨⟨⟨a, t₁⟩, b₁⟩, g1, g2⟩ := Gives.bind_iff.1 g
  exact ⟨a, t₁, b₁, g1, g2⟩

theorem play_all {α : Type} {p : α → Prop} {T : RC α} (h : SK.All p T) {a} (g : Gives Ω (playR codec L U E T t b) ((a, t'), b')) : p a :=
  all_gives (all_via h t) g
end Threshold.Moulin.Ora
