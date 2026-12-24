import Glaze.Game.Statement.Closed
import Glaze.Game.Statement.Forging
import Glaze.Game.Statement.Signing

/-! # Glaze: controls and a witness at the closed bound

* `StillLacks`: with no rotation the figure `Z` cannot be met. Cheaters who enter `κ = 0` and a direction along the pad prove a total far above the start of
  the window after each toss, so the lack has the mass 0.9 or more, where the bound allows `0.274 · 2⁻⁷²`. The factor `Z^Qa` then voids the bound from a few hundred attempts on.
* `ThresholdForges₃`: in the game of `Closed`, with pool and argument, `T` corrupt parties forge all but certainly, with four calls of the hash and no other move.
* `WrittenSigns`: in the setting of `Closed`, each listed set signs with a positive chance, and at the rate of `Blocks₃`.
* `Pinned`: `advantage₃` and `Counted₃` have content. Under a sound dealer that passes the key zero alone, a forger wins for certain beside fewer than `T` corrupt parties,
  and the counts are met exactly by the calls and the steps that are made. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Finset hiding image

/-- **The rotation is needed.** With the identity in its place, each `Z` that bounds the lack is at least 1.9. -/
def StillLacks : Prop := ∀ ρ ∈ rows, ∀ Z tail fail long,
  Chances ρ ⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩ Z tail fail long → 1.9 ≤ Z

/-- Sums the shares of the set `S`, takes off `u₀` and the scale `D`, and signs `M` with the nonce zero. -/
def pooling {Γ : Setting} (S : Finset (Party Γ.ρ)) (M : Bytes) : Adversary (scheme₃ Γ) (Option Sig) := fun (pub, st) =>
  let x := ∑ i ∈ S, (st i).elim 0 (·.1.1.2.2.key.share S i) - Γ.ρ.D • pub.2
  some <$> Untested.signZero (fun y => call (Q := Move (scheme₃ Γ)) (.oracle (.inl y))) pub.1.pk M fun k => x.1 k / Γ.ρ.D
/-- **`T` corrupt parties forge**, in the model that bears them. -/
def ThresholdForges₃ : Prop := ∀ (Γ : Setting) Qa Qs Qr (S : Finset (Party Γ.ρ)) M r, Γ.ρ ∈ rows → Γ.Δ.Sound r → #S = Γ.ρ.T →
  let 𝓜 := { model₃ Γ Qa Qs Qr with tolerates c B := #B ≤ c.T }
  1 - r / 2 ^ 700 ≤ 𝓜.adv (world₃ Γ).env S (𝓜.unapproved 0) (forging M (pooling S M))

/-- **The closed setting signs.** The honest network leads a pool on a listed set, with an honest member `last` and corrupt parties that follow the code. -/
def WrittenSigns : Prop := ∀ ρ ∈ rows, ∀ L Qa Qs Qr C (J : Job (ρ.written L)) last, J.Fits Qa Qs → 0 < J.B → ρ.T ≤ Qr → last ∈ J.S → last ∉ C →
  (∃ k, 0 < J.signs₃ Qa Qs Qr C last (· = k)) ∧ 1 - J.misses - 2⁻¹ ^ 340 ≤ J.signs₃ Qa Qs Qr C last

/-- A dealer that lists no set and passes the key zero alone. -/
def zeroOnly (ρ : Row) : Dealer ρ := ⟨fun _ _ _ => 0, fun _ => 0, (·.secret = 0), fun _ => False⟩
/-- Signs `M` under the key zero. -/
def unkeyed {Γ : Setting} (M : Bytes) : Adversary (scheme₃ Γ) (Option Sig) := fun x =>
  some <$> Untested.signZero (fun y => call (Q := Move (scheme₃ Γ)) (.oracle (.inl y))) x.1.1.pk M 0
/-- Makes a number of steps at party `i`, and outputs `f`. -/
def knocking {Γ : Setting} (i : Party Γ.ρ) (f : Forgery (types Γ)) : ℕ → Prog (Move (scheme₃ Γ)) Move.Reply (Forgery (types Γ))
  | 0 => pure f
  | m + 1 => do let _ ← call (Q := Move (scheme₃ Γ)) (R := Move.Reply) (.step i m (.inl (.other ()))); knocking i f m
/-- **The game and the counts of `Closed` are pinned.** -/
def Pinned : Prop := (∀ (Γ : Setting) C n Qr M, Γ.ρ ∈ rows → Γ.Δ = zeroOnly Γ.ρ → #C < Γ.ρ.T → let A := forging M (unkeyed (Γ := Γ) M)
    (∃ r, Γ.Δ.Sound r) ∧ advantage₃ C n Qr A = 1 ∧ (Counted₃ n A ↔ 4 ≤ n.q)) ∧
  ∀ (Γ : Setting) n i f m, Counted₃ (Γ := Γ) n (fun _ => knocking i f m) ↔ m ≤ n.qM

end Glaze.Game
