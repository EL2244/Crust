import Adaptive.Witness.Openings
import Adaptive.Witness.Controls
import Adaptive.Witness.Masked
import Adaptive.Statement.Virtual
/-! # Closed instances: the types and premises of the claims are met, on events of chance 1 -/
namespace Adaptive.Witness
open Finset

/-- The points 1, 2 and 3 of the field of five elements. -/
def points : Fin 3 → (ZMod 5)ˣ := ![1, ⟨2, 3, rfl, rfl⟩, ⟨3, 2, rfl, rfl⟩]
theorem points_apart : Function.Injective fun i => (points i : ZMod 5) := by decide
/-- Three dealers at degree one, two outputs, and one label that opens their product among all three. -/
noncomputable def product := dealt 1 2 points points_apart (fun _ : Unit => univ) (fun _ => by decide)
  (fun _ u v => if u = 0 ∧ v = 1 then 1 else 0) fun _ _ => 0
/-- **A dealt program exists**, so a masked program does. Its label opens the product of the outputs, one corrupt party is a small
set that leaves an honest party, two are not small, and a run with one corruption has chance 1 in the real systems. -/
def Programs : Prop := (∀ σ, product.total () σ = σ 0 * σ 1) ∧ product.Small {0} ∧ ¬ product.Small {0, 1} ∧
  (∀ ℓ, ∃ j ∈ product.S ℓ, j ∉ ({0} : Finset (Fin 3))) ∧
  (∀ σ, chance (Openings.real product.toProgram σ) (fun _ => .corrupt 0) 1
    (fun v => Openings.corrupted (v.map Prod.fst) = {0}) = 1) ∧
  Dealt.joint (Dealt.real product) (fun t => product.extract t.1.1) (fun _ => .corrupt 0) 1
    (fun v _ => Openings.corrupted (v.map Prod.fst) = {0}) = 1
/-- **Masked sessions**: two of two meets the premises, and a run with one corruption has chance 1. -/
def Sessions : Prop := (Function.Injective Masked.two.point ∧ (∀ i, Masked.two.point i ≠ 0) ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧
    ∀ ℓ, (Masked.two.signers ℓ).card = 1 + Masked.two.core ℓ ∧ 1 < (Masked.two.signers ℓ).card) ∧
  ∀ s, chance (Adaptive.Masked.real (d := 1) Masked.two s) (fun _ => .corrupt 0) 1
    (fun v => (Session.order (Adaptive.Masked.falls (v.map Prod.fst))).length = 1) = 1
/-- **One survivor**: at each weight e, a game of one session meets all premises at the factor 1 and the error e, and its
bound holds with equality. -/
def Survives : Prop := ∀ e : ℝ, 0 ≤ e → let G : Survivor.Game Unit Unit Unit := { tight with weight := fun _ => e }
  (∀ ρ ω i, i < (G.trace ρ ω 1).length → G.At i (G.survivor ω (G.trace ρ ω 1) i) (G.trace ρ ω 1)) ∧
  (∀ (r : Unit) (w : ℕ → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ∑ i ∈ range 1, w i * G.chance 1 (G.before r) (G.Cell i r) ≤
    1 * ∑ i ∈ range 1, w i * G.chance 1 (G.upTo r) (G.Cell i r) + e) ∧
  G.chance 1 (Survivor.first 0) (fun ω tr => G.win ω tr = true) = e ∧
  G.chance 1 (Survivor.first 1) (fun ω tr => G.win ω tr = true) = 0
/-- **Chances are shares of tapes**: a system that shows a one-bit tape shows true with chance 1/2, on views and jointly. -/
def Halves : Prop := let sys : System Unit Bool Bool := fun _ _ t => t
  chance sys (fun _ => ()) 1 (· = [((), true)]) = 1 / 2 ∧ Dealt.joint sys id (fun _ => ()) 0 (fun _ t => t = true) = 1 / 2
/-- **A virtual party**: among two parties a read shows the total once both have posted and nothing before, and a second
corruption shows a state that the simulator does not have. -/
def Reads : Prop := ∀ total : ZMod 5, let f : Unit → ZMod 5 × Unit → ZMod 5 := fun _ e => e.1
  (∀ t, Virtual.real (m := 1) f total [.post 0 (), .post 1 ()] (.read ()) t = .sum total) ∧
  (∀ t, Virtual.real (m := 1) f total [.post 0 ()] (.read ()) t = .nothing) ∧
  (∀ t, ∃ e, Virtual.real (m := 1) f total [.corrupt 0] (.corrupt 1) t = .state e) ∧
  ∀ t, Virtual.ideal (m := 1) f total [.corrupt 0] (.corrupt 1) t = .nothing

theorem reads : Reads := fun total => by
  refine ⟨fun t => ?_, fun _ => ?_, fun _ => ⟨_, rfl⟩, fun _ => ?_⟩
  · rw [Virtual.real, if_pos (by decide)]; exact congrArg _ (by simpa [Virtual.order] using t.1.2)
  · rw [Virtual.real, if_neg (by decide)]
  · rw [Virtual.ideal, Virtual.simulator, dif_neg (by decide)]
theorem halves : Halves := by constructor <;> simp [chance, Dealt.joint, view]
theorem sure {T : Type} [Fintype T] [Nonempty T] {P : T → Prop} (h : ∀ t, P t) :
    (Nat.card {t // P t} : ℝ) / Fintype.card T = 1 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card]
  exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem programs : Programs := by
  refine ⟨fun σ => ?_, show ({0} : Finset (Fin 3)).card ≤ 1 by decide, show ¬ ({0, 1} : Finset (Fin 3)).card ≤ 1 by decide,
    fun _ => ⟨1, mem_univ _, by decide⟩, fun _ => sure fun _ => rfl, sure fun _ => rfl⟩
  simp [product, dealt, products, quadratic]
theorem sessions : Sessions := ⟨Masked.two_fits, fun _ => sure fun _ => rfl⟩
theorem survives : Survives := fun e he => by
  refine ⟨fun ρ ω i hi => ?_, fun r w hw => ?_, ?_, ?_⟩
  · obtain rfl : i = 0 := by simpa [Survivor.Game.trace, tight] using hi
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  · simp [Survivor.Game.chance, Survivor.Game.trace, Survivor.Game.Cell, Survivor.Game.At, Survivor.Game.before,
      Survivor.Game.upTo, tight]
    exact mul_le_of_le_one_left he (hw 0).2
  all_goals simp [Survivor.Game.chance, Survivor.Game.trace, tight, Survivor.first]
end Adaptive.Witness
