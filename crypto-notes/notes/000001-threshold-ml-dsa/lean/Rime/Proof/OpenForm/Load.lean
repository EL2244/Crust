import Rime.Proof.OpenForm.Step
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {τ : Table ℓ W} {α β : Type}
theorem can_then {p : Y (signer ℓ W) α} {f : α → Y (signer ℓ W) β} {b} (h : Can τ (p >>= f).run (some b)) :
    ∃ a, Can τ p.run (some a) ∧ Can τ (f a).run (some b) := by
  obtain ⟨a, h1, h2⟩ := (can_bind p.run _ _).1 h
  cases a with
  | none => cases h2
  | some a => exact ⟨a, h1, h2⟩
theorem can_test {p : Prop} {b} (h : Can τ (test p : Y (signer ℓ W) Unit).run (some b)) : p := by
  unfold test at h
  split at h
  · assumption
  · cases h
theorem can_top {x : Rime.Point (setting ℓ W)} {b} (h : Can τ (Rime.H x : Y (signer ℓ W) _).run (some b)) : b = τ (.h x) :=
  Option.some.inj h
def groupOf (τ : Table ℓ W) (x : Description (setting ℓ W) × RecoveryData (setting ℓ W)) : Group (setting ℓ W) :=
  ⟨τ (.h (.group (τ (.h (.description x.1))) x.2.view (τ (.h (.publicValues x.2.publicValues))))), x.2.publicValues.rho, τ (.a x.2.publicValues.rho), x.2.publicValues.img,
    fun j => (x.2.publicValues.ids j).2.2⟩
theorem can_check {p r g} (h : Can τ (check p r : Y (signer ℓ W) _).run (some g)) : g = groupOf τ (p, r) := by
  unfold check at h
  obtain ⟨-, -, h1⟩ := can_then h
  obtain ⟨a, ha, h2⟩ := can_then h1
  obtain ⟨b, hb, h3⟩ := can_then h2
  obtain ⟨c, hc, h4⟩ := can_then h3
  obtain ⟨-, -, h5⟩ := can_then h4
  obtain ⟨A, hA, h6⟩ := can_then h5
  obtain rfl := can_top ha; obtain rfl := can_top hb; obtain rfl := can_top hc
  obtain rfl : A = τ (.a r.publicValues.rho) := Option.some.inj hA
  exact Option.some.inj h6
theorem can_load {P i secret a} (h : Can τ (load P i secret : Y (signer ℓ W) _).run (some a)) :
    a.i = i ∧ (P.ids i).2.2 = some (W.identity.gen a.ks).1 := by
  unfold load at h
  obtain ⟨⟨K, ks⟩, -, h1⟩ := can_then h
  obtain ⟨A, -, h2⟩ := can_then h1
  obtain ⟨kid, -, h3⟩ := can_then h2
  obtain ⟨_, ht, h4⟩ := can_then h3
  rw [if_neg Bool.false_ne_true] at h4
  obtain ⟨E, -, h5⟩ := can_then h4
  obtain ⟨-, -, h6⟩ := can_then h5
  obtain ⟨-, -, h7⟩ := can_then h6
  obtain rfl := Option.some.inj h7
  exact ⟨rfl, (can_test ht).2 Bool.false_ne_true⟩
end Rime.OpenForm.Blame
