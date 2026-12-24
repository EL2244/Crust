import RimeEarned.Plain.Statement
import RimeEarned.Main
/-! # The wins with no condition on counts: proofs -/
noncomputable section
namespace RimeEarned
open Classical Finset Function Common RimeCapped Row

theorem below_support {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α}
    (h : ∀ (σ : Type) (g : (x : Q) → σ → PMF (R x × σ)) (s : σ), ∀ r ∈ (lawWith g p s).support, P r.1) {f f' : α → Prog Q R Prop}
    (e : ∀ a, P a → (f a).Below (f' a)) : (p >>= f).Below (p >>= f') := fun σ g s => by
  simp only [mean_lawWith_seq]; exact mean_mono _ fun r hr => e r.1 (h σ g s r hr) σ g r.2

theorem plain : Plain := by
  intro ρ pr D U i w 𝒜 o cp c k
  refine pr_aside_le _ (.right _ fun a => .right _ fun y => ?_)
  rcases y with _ | ⟨x, checks⟩
  · rfl
  simp only [Option.elim_some]
  refine below_support (P := fun r => r.2.1.books.att ≤ ρ.K * o ∧ r.2.2.copies ≤ cp)
    (fun σ g t r hr => Main.rationed.1 ρ pr D U i a x _ o cp (c _).1 (c _).2 σ g t r hr) fun ⟨f, s, p⟩ b => ?_
  dsimp only at b ⊢
  cases s.key with
  | none => rfl
  | some t => simpa using Prog.Below.map (forged (Code.hash D) (.of a t) f _) (A := id) fun _ z => ⟨⟨b.1.trans k, b.2⟩, z⟩
theorem plainUnforgeable : PlainUnforgeable := fun ρ κ F pr cp E D N U i w 𝒜 q n o c s k =>
  (plain ρ pr D U i w 𝒜 o cp s k).trans (Main.unforgeable ρ κ F pr cp E D N U i w 𝒜 q n c).1

namespace AnySet
theorem plain : Plain := by
  intro G pr D U late w 𝒜 o cp c k
  refine pr_aside_le _ (.right _ fun a => .right _ fun key => .right _ fun checks => ?_)
  refine below_support (P := fun r => (∀ i, (r.2.1.books i).att ≤ G.ρ.K * o) ∧ r.2.2.copies ≤ cp) (fun σ g t r hr =>
    ⟨fun i => (Main.rationed.2 G pr D U late a key checks _ i o cp ((c _).1 i) (c _).2 σ g t r hr).1,
      (rises (I := fun v => Run.Inv pr v.1 v.2) (μ := fun v => v.2.copies) (fun m v t => RimeCapped.Counts.leaves_mono
        (Run.keep (D := D) (late := late) (a := a) (key := key) (checks := checks) m v t) fun _ h => ⟨h.1, h.2.2⟩) (c _).2 Run.inv_start rfl g t r hr).trans_eq
        (Nat.one_mul _)⟩) fun ⟨f, s, p⟩ b => ?_
  dsimp only at b ⊢
  cases s.key with
  | none => rfl
  | some t => exact Prog.Below.map _ fun _ z => ⟨⟨z.1, fun i => (b.1 i).trans k, b.2⟩, z.2⟩
theorem plainUnforgeable : PlainUnforgeable := fun G κ ℓ F pr cp E D N U w 𝒜 q n o c s k =>
  (plain G pr D U false w 𝒜 o cp s k).trans (Main.unforgeableAny G κ ℓ F pr cp E D N U w 𝒜 q n c).1
end AnySet
end RimeEarned
