import MoulinMajority.Adaptive.Counted.Proof.Code.GameTab
import MoulinMajority.Adaptive.Model.Simulator
/-! # The move of the deals, pair by pair -/
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Shifts
attribute [local instance] Bad.none
open Classical Finset Moulin.Proof MoulinMajority Cost.Val Function
open Cost.Data (code)
variable {G : Setup} (D : Finset (Party G)) (j : Party G) (t : Task G) (b : Bool) (a s : Party G)

/-- The old polynomial less the new one, at a party s outside D. -/
def gap : Twin := if s ∈ D then 0 else @zAt (Bad.of D) G t.committee (G.point s) * ((G.point s : Twin) * (G.point j : Twin)⁻¹)
/-- The point of s in the polynomials of dealer a comes from a stream. -/
def Seeds : Prop := ¬ t.slots = 0 ∨ s ∈ t.seeded b a
/-- The stream from a to s that moves for deal b, and the factor of a's part in its move. -/
def useOf : Use := if Seeds t b a s then .point b else .deal b
def scale (z : Twin) : Twin := if s = a then 0 else if Seeds t b a s then z else if t.Unseeded b a s then -z else 0
/-- The streams of a pair that move by x for the use u and by x' for the use u'. -/
def arcOf (u u' : Use) (x x' : Vals) : PairStreams := update (update 0 u (toArc x)) u' (toArc x')
/-- The move of the streams from a to s, for the factor z at s and the parts x of a. -/
def moveOf (z : Twin) (x : Bool → Vals) : PairStreams :=
  arcOf (useOf t false a s) (useOf t true a s) (scale t false a s z • x false) (scale t true a s z • x true)
/-- The number of outputs of a dealing. -/
def widthOf : ℕ := if t.slots = 0 then t.width else Packed.width t
variable {D j t a s}

theorem zAt_insert {ρ : ℕ} (h : G.committee j = ρ) (h' : j ∉ D) (e : ℕ) :
    @zAt (Bad.of D) G ρ e - @zAt (Bad.of (insert j D)) G ρ e = @zAt (Bad.of D) G ρ e * ((e : Twin) * (G.point j : Twin)⁻¹) := by
  simp only [zAt, mem_fallen]
  rw [inter_insert_of_mem (by simp [Setup.members, h]), prod_insert (by simp [h'])]; ring
theorem toArc_zero : toArc 0 = 0 := rfl
theorem mv_eq [Bad] (K : Finset (Party G)) (δ : Vals) : mv t b K δ a s = zAt G (t.land b) (G.point s) • lead K G.point t.width δ a :=
  funext fun _ => mul_comm ..
theorem dealMove_eq [Bad] (K : Finset (Party G)) {δ : Bool → Vals} (h : δ false = 0) (e : ℕ) :
    Packed.dealMove t K δ b a e = zAt G t.committee e • lead K G.point (Packed.width t) (δ b) a := by
  funext g; cases b
  · simp [Packed.dealMove, Packed.leadL, Packed.raw, lead, h]
  · exact lead_smul ..
theorem shift_eq {d : Transcript G} {δ : Bool → Vals} (ok : d.task.Ok) (home : G.committee j = d.task.committee) (none : d.task.receivers = ∅) (hj : j ∉ D)
    (hδ : d.task.slots ≠ 0 → δ false = 0) (ha : a ∈ Patch.carriers D j d → a ∈ d.task.parties \ D) (hs : s ∈ d.task.parties) :
    Patch.shift D j d δ a s = if a ∈ Patch.carriers D j d then
      moveOf d.task a s (gap D j d.task s) fun b => lead (Patch.carriers D j d) G.point (widthOf d.task) (δ b) a else 0 := by
  have land (b) : d.task.land b = d.task.committee := by
    generalize d.task = t at *
    cases t <;> cases b <;> first | rfl | exact absurd none ok.2.2.2.2.2.ne_empty
  have key := zAt_insert home hj (G.point s)
  funext u
  by_cases k : a ∈ Patch.carriers D j d
  · by_cases e : s ∈ D
    · simp [Patch.shift, Patch.within, e, k, moveOf, arcOf, gap, scale, toArc_zero]
    rw [if_pos k, Patch.shift, Patch.within, if_pos ⟨ha k, mem_sdiff.2 ⟨hs, e⟩⟩, gap, if_neg e, ← key]
    by_cases p : d.task.slots = 0
    · simp only [Patch.shiftAt, p, if_true, shiftL, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.add_apply, shiftArc, mv_eq, land, k, true_and,
        moveOf, arcOf, useOf, scale, Seeds, widthOf, not_true, false_or, toArc_smul, update_apply]
      by_cases q : s = a
      · simp [q]
      by_cases q₀ : s ∈ d.task.seeded false a <;> by_cases q₁ : s ∈ d.task.seeded true a <;> rcases u with (_ | _) | (_ | _) | _ | _ | _ <;>
        simp [q, q₀, q₁, Task.Unseeded, sub_smul] <;> split_ifs <;> simp <;> abel
    · simp only [Patch.shiftAt, p, if_false, Packed.shiftP, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Packed.shiftArcP, k, true_and,
        moveOf, arcOf, useOf, scale, Seeds, widthOf, not_false_iff, true_or, if_true, toArc_smul, update_apply]
      by_cases q : s = a <;> rcases u with (_ | _) | _ | _ | _ | _ <;> simp [q, dealMove_eq, hδ p, toArc_smul, sub_smul]
  · rw [if_neg k, Patch.shift, Patch.within]
    split_ifs
    · simp only [Patch.shiftAt]
      split_ifs
      · simp [shiftL, shiftArc, k]
      · cases u <;> simp [Packed.shiftP, Packed.shiftArcP, k]
    · rfl
end MoulinMajority.Adaptive.Code.Shifts
