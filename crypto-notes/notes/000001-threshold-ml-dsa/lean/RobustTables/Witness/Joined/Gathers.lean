import RobustTables.Statement.Joined.Run

/-! # The joined account of a run: the premise on the first reply can be met -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
variable {p : Profile} {X : Firm p} {J : X.Joint} {ε : ℝ} {b : Name}

variable (J) in
/-- Bundles of one element with the factor 1, for all groups and coefficients. -/
def singles : List J.Bundle := univ.toList.map fun x => [(1, x)]
/-- The factors of a bundle are independent over the values modulo `2^17`. -/
def Free (B : J.Bundle) : Prop := ∀ y : Fin J.R.most × Fin 256 → Short, (B.map fun z => z.1 * X.R.up₁ (y z.2)).sum = 0 → ∀ z ∈ B, y z.2 = 0
/-- No element lies in two bundles. -/
def Apart (θ : List J.Bundle) : Prop := ∀ B ∈ θ, ∀ B' ∈ θ, ∀ z ∈ B, ∀ z' ∈ B', z.2 = z'.2 → B = B'

theorem back (hX : X.Ok ε) (y : Short) : X.R.pr₁ (X.R.up₁ y) = y := by simpa [hX.rings.linear.2.1] using hX.rings.linear.1 y 1
/-- A group has one attempt in a slot. -/
theorem here_eq (ok : J.R.Ok) {g s a} (ha : a ∈ {a ∈ (X.attempts b).toFinset | J.R.group a = g ∧ J.R.slotOf a = s}) :
    {a ∈ (X.attempts b).toFinset | J.R.group a = g ∧ J.R.slotOf a = s} = {a} := eq_singleton_iff_unique_mem.2 ⟨ha, fun a' h => by
  simp only [mem_filter, List.mem_toFinset] at ha h
  exact ((ok.layout b).2 a' h.1).2.2 a ha.1 (h.2.1.trans ha.2.1.symm) (h.2.2.trans ha.2.2.symm)⟩

/-- **Each element of round 1 lies in one bundle of one element,** whose factor is independent. -/
theorem singles_cover (hX : X.Ok ε) : (∀ x, ∃ B ∈ singles J, ∃ z ∈ B, z.2 = x) ∧ (∀ B ∈ singles J, Free B) ∧ Apart (singles J) ∧
    (singles J).length = J.R.most * 256 := by
  refine ⟨fun x => ⟨[(1, x)], List.mem_map.2 ⟨x, by simp, rfl⟩, _, List.mem_singleton_self _, rfl⟩, fun B hB y e z hz => ?_, fun B hB B' hB' z hz z' hz' e => ?_,
    by simp [singles]⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hB
    obtain rfl := List.mem_singleton.1 hz
    simpa [back hX] using congrArg X.R.pr₁ e
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hB
    obtain ⟨x', -, rfl⟩ := List.mem_map.1 hB'
    obtain rfl := List.mem_singleton.1 hz
    obtain rfl := List.mem_singleton.1 hz'
    obtain rfl : x = x' := e
    rfl
/-- **On bundles of one element the replies of `RunCleared` are those of `JoinedCleared`.** -/
theorem adds_gathers (hX : X.Ok ε) (ok : J.R.Ok) (u : J.R.Sight) (m : p.Party → J.R.Msg) (y : J.R.Reply) (h : Adds b u m y) : Gathers (singles J) b u m y := by
  cases y with
  | first e K =>
    intro B hB s _ y B' here eq z hz a ha
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hB
    obtain ⟨hz, used⟩ := List.mem_filter.1 hz
    obtain rfl := List.mem_singleton.1 hz
    have one : B' = [(1, x)] := List.filter_eq_self.2 fun z hz => List.mem_singleton.1 hz ▸ used
    have k := mem_filter.1 ha
    simp only [one, Bundle.sum, List.map_singleton, List.sum_singleton, one_mul, here, here_eq ok ha, sum_singleton] at eq
    rw [h a (List.mem_toFinset.1 k.1), k.2.1, k.2.2, eq, back hX]
  | level g => exact h
  | opened x => exact h
theorem sum_filter {T R : Type} [AddCommMonoid R] (l : List T) (P : T → Prop) [DecidablePred P] (f : T → R) :
    ((l.filter fun z => decide (P z)).map f).sum = (l.map fun z => if P z then f z else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih]
/-- **On independent bundles that share no element, some first reply meets the premise,** for all messages and each set `K`. -/
theorem gathers_met (ok : J.R.Ok) {θ : List J.Bundle} (free : ∀ B ∈ θ, Free B) (apart : Apart θ) (u : J.R.Sight) (m : p.Party → J.R.Msg) (K : Finset Name) :
    ∃ e, Gathers θ b u m (.first e K) := by
  let cut (B : J.Bundle) : J.Bundle := B.filter fun z => decide (z.2.1.val < J.R.width b)
  let here (s : X.R.Slot) (g : Fin J.R.most) := {a ∈ (X.attempts b).toFinset | J.R.group a = g ∧ J.R.slotOf a = s}
  let Fits (B : J.Bundle) (s : X.R.Slot) (y : Name → Fin 256 → Short) : Prop :=
    J.R.slots₁.decode (X.crew b) (fun j => (cut B).sum (m j)) s = ((cut B).map fun z => z.1 * ∑ a ∈ here s z.2.1, X.R.up₁ (y a z.2.2)).sum
  let Found (a : Name) (c : Fin 256) (y : Name → Fin 256 → Short) : Prop := ∃ B ∈ θ, (∃ z ∈ B, z.2 = (J.R.group a, c)) ∧ Fits B (J.R.slotOf a) y
  refine ⟨fun a c => if h : ∃ y, Found a c y then h.choose a c else 0, fun B hB s _ y eq z hz a ha => ?_⟩
  have k := (mem_filter.1 ha).2
  obtain ⟨hz, used⟩ := List.mem_filter.1 hz
  have ez : z.2 = (J.R.group a, z.2.2) := by rw [k.1]
  have h : ∃ y, Found a z.2.2 y := ⟨y, B, hB, ⟨z, hz, ez⟩, k.2 ▸ eq⟩
  beta_reduce
  rw [dif_pos h]
  obtain ⟨B₀, h₀, ⟨z₀, hz₀, e₀⟩, eq₀⟩ := h.choose_spec
  obtain rfl : B₀ = B := apart _ h₀ _ hB _ hz₀ _ hz (e₀.trans ez.symm)
  generalize h.choose = y₀ at eq₀ ⊢
  rw [k.2] at eq₀
  have both := eq₀.symm.trans eq
  have := free _ hB (fun x => if x.1.val < J.R.width b then ∑ a ∈ here s x.1, (y₀ a x.2 - y a x.2) else 0) ?_ z hz
  · simpa only [if_pos (of_decide_eq_true used), here, here_eq ok ha, sum_singleton, sub_eq_zero] using this
  · rw [← sub_eq_zero, sub_eq_add_neg, List.sum_neg, List.map_map, ← List.sum_map_add, sum_filter B₀ fun z => z.2.1.val < J.R.width b] at both
    refine (congrArg List.sum (List.map_congr_left fun x _ => ?_)).trans both
    split_ifs
    · simp only [map_sum, comp_apply, here, sub_eq_add_neg, map_add, map_neg, sum_add_distrib, sum_neg_distrib, mul_add, mul_neg]
    · rw [map_zero, mul_zero]

end RobustTables.Witness.Knitted
