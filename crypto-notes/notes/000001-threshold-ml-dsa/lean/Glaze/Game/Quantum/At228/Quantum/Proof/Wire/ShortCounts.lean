import Glaze.Game.Quantum.At228.Quantum.Statement.ShortCounts
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.ShortEnd
import Glaze.Game.Quantum.Proof.Wire.ShortCounts
/-! # Counts pass on along a route of two calls, at 228 bits -/
namespace Glaze.Game.At228.Quantum.Tossing.Short
export Glaze.Game.Quantum.Tossing.Short (Twice caps_past clerk_routed fits_past plain_own reroute)
end Glaze.Game.At228.Quantum.Tossing.Short
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop Classical Function JointTest _root_.Quantum OnEngine Raising
open Sess (row_sizes)
namespace Short

variable {Γ : Setting} {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} {τ : (z : Z₀) → Prog Z V (V₀ z)} (C : Finset (Party Γ.ρ))
theorem probing_routed (Qa Qs Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) (x) : probing C Qa Qs Qr (routed τ 𝒜) x = reroute (toBench τ) (probing C Qa Qs Qr 𝒜 x) := by
  refine serve_commutes (ρ' := toBench τ) _ (fun y s => ?_) _ _
  rcases y with y | z
  · exact (serve_call ..).trans (measurer_via τ C ..).symm
  · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell Γ) (T := Tag Γ) Dig (Under₂ (Γ := Γ) V)) (.other (.inr (.inl y)))) (fun _ => by rfl) _).trans ?_
    simp only [measurer, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
variable {C} (t : Twice τ) (row : Γ.ρ ∈ rows) {𝒜 : Quantal (scheme₃ Γ) V₀} {𝒮 : Quantal (scheme₃ Γ) V} (e : 𝒮 = routed τ 𝒜) {q d h l : ℕ} (c : 𝒜.Counts q d h (2 * l))
include t row e c
theorem measures_routed (main : Measures) (Qa Qs Qr x) {o} (h₁ : ∀ y, o (.hash y) = false) (h₂ : ∀ y, o (.extract y) = true) (h₃ : ∀ y, o (.other y) = false) :
    (probing C Qa Qs Qr 𝒮 x).Caps o (Extract.Slot (Sum.elim Move.isOracle fun _ => true) 2) q d (extractions (2 ^ 6 * l)) := by
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, e, probing_routed]
  exact caps_past (plain_own t.wider _) h₁ h₂ h₃ (main Γ C Qa Qs Qr _ _ 𝒜 q d h _ row c x)
theorem stores_routed (main : Stores) {Qa} (a : Qa ≤ 2 ^ 72) (Qs Qr x) : Extract.Fits (Sum.elim Move.isOracle fun _ => true) 2 q d (h + 2 ^ 28 * l)
    (extractions (2 ^ 6 * l)) (probing C Qa Qs Qr 𝒮 x) := by
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, show 2 ^ 28 * l = 2 ^ 27 * (2 * l) by ring, e, probing_routed]
  exact fits_past (plain_own t.wider _) (main Γ C Qa Qs Qr _ _ 𝒜 q d h _ row a c x)
theorem stacked_counts (main : Game.Quantum.ClerkCosts) (u : Calling τ) (n : Numbers) (Qr) :
    let 𝒞 := measuring C n.Qa n.Qs Qr 𝒮; let ℬ := stacked n Qr C 𝒮; let h' := h + 2 ^ 22 * l; let M := 2 ^ 6 * l
    ℬ.Caps slotCall 2 q d (2 * poolReads h' M) ∧ ∀ x, Law.Calls deskCall (ℬ.tree x).skel (2 ^ 25 * M) ∧
      Law.Calls (Sum.elim (!·.isOracle) fun _ => false) (ℬ.tree x).skel M ∧ ℬ.tree x = Extract.compress mark₂ (atDesk C 𝒞 x) ∅ ∧
      Extract.Fits slotCall 2 q d (h' + 20 * (M + 1)) (40 * (M + 1)) (atDesk C 𝒞 x) := by
  obtain ⟨hK, hN⟩ := row_sizes row
  have := clerk_routed C main u.wider t.wider row (Argument.Reduce.measuring_counts C n.Qa n.Qs Qr hN hK (At228.Argument.eight_le row) c)
  rw [← measuring_routed C u, ← e] at this
  rw [show 2 ^ 6 * l = 2 ^ 5 * (2 * l) by ring, show 2 ^ 22 * l = 2 ^ 21 * (2 * l) by ring]
  exact this
end Short
open Short

theorem shortSummed_of (main : ShortInFigures) : ShortSummed := fun Γ P oneKey k C R n Qr Φ r U j Z V _ ν 𝒜 q d h l m sub c b hk meets z sp hq =>
  Game.Quantum.Summing.summed_of (zero_le_one.trans z.specified.1.caps.counts.2.2.2.2.2) z.specified.2.1 z.specified.1.caps.counts.1 sp (by positivity) (by norm_num)
    ((main Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m sub c b hk meets z).2.2.1 hq)
attribute [local irreducible] strippedShort
theorem shortMeasures_of (main : Measures) : ShortMeasures := fun _ _ _ _ _ _ _ _ _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row x =>
  ⟨rfl, measures_routed twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main _ _ _ x (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩
theorem shortStores_of (main : Stores) : ShortStores := fun _ _ _ _ _ _ _ _ _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row a x =>
  stores_routed twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main a _ _ x
theorem shortClerk_of (main : Game.Quantum.ClerkCosts) : ShortClerk := fun _ _ _ _ _ _ n Qr _ r _ _ _ _ _ ν 𝒜 _ _ _ _ _ _ u _ row =>
  stacked_counts twice_points.wider.own.wider row (stripped_short r 𝒜 ν) (free_counts r 𝒜 ν u) main calling_points.wider.own.wider n Qr
end Glaze.Game.At228.Quantum.Tossing
