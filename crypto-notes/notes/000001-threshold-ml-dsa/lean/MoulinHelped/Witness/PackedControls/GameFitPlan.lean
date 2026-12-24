import MoulinHelped.Proof.EarlyTable
import MoulinHelped.Proof.Packed.Plan
import MoulinHelped.Witness.Controls.RunFitOk
import MoulinHelped.Witness.PackedControls.GamePlan
open Moulin.Engine MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member OpensC StopsC AlwaysC answerC stepC worthC Beats BeatsStop ρ0 P0 fits0)
open MoulinHelped.Ablation.Game.Fit (U3 pay3 above3)
open scoped ENNReal

def G5 : Setup := ⟨5, 5, 0, 1, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32, fun _ => 1⟩
def key5 : KeyInfo := ⟨0, 0, 0, default, 0⟩
def tq : Task G5 := .batch univ key5 ⟨4, 2, 3, {1, 2, 3}⟩
def aim5 : Aim G5 := fun _ _ _ => PMF.pure 0
abbrev noPlain : Member := memberG false true
abbrev μS5 : Mode G5 (Laws (U3 G5)) := mode' ρ0 (U3 G5) true aim5 0
abbrev μK5 : Mode G5 (Laws (U3 G5)) := mode' ρ0 (U3 G5) false aim5 0

def Keeps5 : Prop := ∀ A : Prog (Move G5) Move.Reply Unit, worthC noPlain true ρ0 μK5 (pay3 G5) A false = 1
def Loses5 : Prop := ∃ A : Prog (Move G5) Move.Reply Unit, worthC noPlain true ρ0 μS5 (pay3 G5) A false ≤ 2⁻¹

def LosesOn (A : Prog (Move G5) Move.Reply Unit) (Bad : Table G5 → Prop) : Prop :=
  (∀ T, ¬ Bad T → worthC noPlain true ρ0 (μS5.fixT 0 T) (pay3 G5) A false = 0) ∧
  avg (unif (Table G5)) (fun T => if Bad T then (1 : ℝ≥0∞) else 0) ≤ 2⁻¹

section Flights
variable {G : Setup} (t : Task G)
def gateG (y : Course) (i : Party G) (o : PartyState G) : Vals := let v := vals t i o; let c := c₅ t y v (G.point i); let c' := c₅' t y v
  cat (24, 0) (ofP (flatten (nth ![c.x 0, c.y 0, 0])))
    (if i ∈ t.holders then cat (24, 0) (ofP (flatten (nth ![c'.x 0, c'.y 0, c'.z]))) (fitOf t i y.r₀ true o) else 0)
def sentAtG (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) : Outgoing G (PartyState G) :=
  if n = 17 then listSent i t.parties (echo t i) (gateG t (course t γ) i) else sentAt t γ i n
def OffBlind (i : Party G) (o o' : PartyState G) : Prop := o'.streams = o.streams ∧ o'.dither = o.dither ∧ o'.received true = o.received true ∧
  ∀ j x, ¬ (j = i ∧ (count t false).1 - 8 ≤ x ∧ x < (count t false).1) → o'.received false j x = o.received false j x
end Flights
def StagesG : Prop := Each fun G t => ∀ (P : Plan) i (d : Transcript G), d.task = t → let n := d.past.length
  let p := noPlain P t i
  (n < 18 → Goes t d.reply n → (∃ k, p.after d.gots = .send (sentAtG t d.reply i (n + 1)) k) ∧
    p.sent d.gots = (List.range' 1 (n + 1)).map (sentAtG t d.reply i)) ∧
  (18 ≤ n → Goes t d.reply 17 → p.after d.gots = (if i ∈ t.holders then .done (ended t d.reply) else .fail) ∧
    p.sent d.gots = (List.range' 1 18).map (sentAtG t d.reply i)) ∧
  (¬ Goes t d.reply (min n 17) → p.after d.gots = .fail)
def BlindFree : Prop := Each fun G t => ∀ γ i n (o o' : PartyState G), (3 < n → Test t γ 3) → OffBlind t i o o' →
  (sentAtG t γ i n).body o' = (sentAtG t γ i n).body o

theorem fitBeats_of (ok5 : G5.Ok) (small5 : (2⁻¹ : ℝ≥0∞) + (G5.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 1)
    (keeps : Keeps5) (loses : Loses5) : FitBeats := by
  obtain ⟨A, hA⟩ := loses
  refine ⟨G5, Unit, ρ0, U3 G5, pay3 G5, A, false, aim5, ok5, fits0 G5 (Ablation.Game.small_of G5 (by decide)), above3 G5, ?_⟩
  rw [keeps A]
  calc _ ≤ 2⁻¹ + (G5.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) := add_le_add hA le_rfl
    _ < 1 := small5

end MoulinHelped.Packed.Ablation.Game.Fit
