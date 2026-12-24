import Seed.OwnKeys.Timed.Statement
import Seed.OwnKeys.Witness.Late
import Seed.OwnKeys.Witness.Real
/-! # The game on votes can be played to an opening, and the rule is needed

Four parties, f = 1, a rule that asks for three votes, slots for parties 0 to 2 at threshold 2, and any KEM that never fails. -/
noncomputable section
namespace Seed.OwnKeys.Timed.Witness
open Classical Common Finset Late
open OwnKeys.Witness (B point)
variable {Sd EK DK C : Type} (k : Kem Sd B EK DK C B)

abbrev Thief (Sd EK C : Type) := Adversary 4 B B (B × B) Unit Sd EK C
/-- Unwraps slots 0 and 1 of b with the releases r₀ and r₁, interpolates and unmasks. -/
def unwrap (h : B × B × B) (s₀ s₁ : C × B × B) (r₀ r₁ : B) : Thief Sd EK C :=
  .ask (.play (.seed (0, 0, r₀))) fun d₀ => .ask (.play (.seed (0, 1, r₁))) fun d₁ =>
  .ask (.play (.wrap (((), h), 0, s₀.1, k.decaps (k.keygen d₀).2 s₀.1))) fun p₀ =>
  .ask (.play (.wrap (((), h), 1, s₁.1, k.decaps (k.keygen d₁).2 s₁.1))) fun p₁ =>
  .ask (.play (.mask ((), 2 * (s₀.2.1 - p₀.1) - (s₁.2.1 - p₁.1)))) fun m => .ret (decide (h.1 - m.1 = 1))
/-- Takes the challenge, corrupts party 0, asks for the vote v and opens with the two releases. -/
def thief (v : Vote 4) : Thief Sd EK C :=
  .ask (.play (.keys 0)) fun _ => .ask (.play (.fix (fun j => if j = 3 then .none else .own) 2)) fun _ =>
  .ask (.play (.challenge () 0 1)) fun b => .ask (.play (.corrupt 0)) fun r₀ => .ask (.vote v) fun r₁ =>
    (b.bind fun b => (b.1 0).bind fun s₀ => (b.1 1).bind fun s₁ => r₀.bind fun r₀ => r₁.map fun r₁ =>
      unwrap k b.2 s₀ s₁ r₀ r₁).getD (.ret false)
/-- The same after notarize votes of parties 0, 1 and 2 on view 0. -/
def patient : Thief Sd EK C :=
  .ask (.vote ⟨0, .notarize, 0, 0⟩) fun _ => .ask (.vote ⟨1, .notarize, 0, 0⟩) fun _ =>
  .ask (.vote ⟨2, .notarize, 0, 0⟩) fun _ => thief k ⟨1, .finalize, 0, 0⟩

theorem poly_two (σ : B) (a : Fin 4 → B) (z : B) : poly 2 σ a z = σ + z * a 0 := by
  have : (univ.filter fun i : Fin 4 => i.val + 1 < 2) = {0} := by decide
  rw [poly, this]; simp
theorem solve (σ a p q : B) : 2 * (σ + point 4 0 * a + p - p) - (σ + point 4 1 * a + q - q) = σ := by
  simp only [point]; push_cast; simp; ring

variable [Fintype Sd] [Fintype C] [Nonempty Sd]
/-- A run whose outcome is the same on all draws. -/
theorem guess_const {rule : List (Vote 4) → Vote 4 → Prop} {T : ℕ} {𝒜 : Thief Sd EK C} {β : Bool} (P : Prop)
    (h : ∀ r σ H, (lawWith (fun c s => .pure (move rule 0 (step 1) (answer (point 4) k β r σ H) r c s)) 𝒜 ({}, [])).map
      (fun o => (o.1 = true ∧ ¬ Certified T o.2.2 0)) = .pure P) :
    guess (point 4) k rule T 1 0 𝒜 β = if P then 1 else 0 := by
  unfold guess closed chance
  simp only [h, PMF.bind_const]
  by_cases e : P <;> simp [e]
theorem table_fits : ∀ j : Fin 4, ∀ e, ¬ (if j = 3 then (.none : Entry B EK) else .own) = .other e := by
  intro j e; split_ifs <;> simp
variable (hk : ∀ s m, k.decaps (k.keygen s).2 (k.encaps (k.keygen s).1 m).1 = (k.encaps (k.keygen s).1 m).2)
include hk in
/-- From any log on which v is admitted, the thief reads the bit. -/
theorem thief_law {rule : List (Vote 4) → Vote 4 → Prop} {log : List (Vote 4)} {v : Vote 4} (h1 : v.party = 1)
    (h2 : rule log v) (h3 : v.Carries 0) (β : Bool) (r : Fin 4 → B) (σ : B) (H : Hashes 4 B B (B × B) Unit Sd C) :
    (lawWith (fun c s => .pure (move rule 0 (step 1) (answer (point 4) k β r σ H) r c s)) (thief k v) ({}, log)).map
      (fun o => (o.1, o.2.2)) = .pure (β, v :: log) := by
  have e : ∀ a : B, 1 + a - a = 1 := fun a => by ring
  cases β <;> simp [e, thief, unwrap, lawWith, move, answer, step, OwnKeys.Call.step, State.view, sealWith, poly_two,
    table_fits, hk, solve, h1, h2, h3, PMF.pure_map, -add_sub_cancel_right]
theorem map_of {α σ : Type} {p : PMF (Bool × σ × α)} {y : Bool × α} (h : p.map (fun o => (o.1, o.2.2)) = .pure y)
    (E : α → Prop) : p.map (fun o => (o.1 = true ∧ E o.2.2)) = .pure (y.1 = true ∧ E y.2) := by
  have := congrArg (PMF.map fun o : Bool × α => (o.1 = true ∧ E o.2)) h
  rwa [PMF.map_comp, PMF.pure_map] at this
include hk in
/-- Control: if honest parties vote by no rule, one vote on view 1 opens view 0, which has no certificate. -/
theorem ahead (β : Bool) : guess (point 4) k (fun _ _ => True) 3 1 0 (thief k ⟨1, .notarize, 1, 0⟩) β = if β then 1 else 0 := by
  have hc : ¬ Certified 3 [(⟨1, .notarize, 1, 0⟩ : Vote 4)] 0 := by simp [Certified, voters]
  rw [guess_const k _ fun r σ H => map_of (thief_law k hk (rule := fun _ _ => True) (v := ⟨1, .notarize, 1, 0⟩) rfl trivial rfl β r σ H)
    fun log => ¬ Certified 3 log 0]
  simp [hc]
include hk in
/-- Under the rule at T = 3 the same opening works once view 0 has a certificate: one honest release beside one corrupt
party opens the message. Here each answer counts, since no view of four parties has five voters. -/
theorem after (β : Bool) : guess (point 4) k (Obeys 3) 5 1 0 (patient k) β = if β then 1 else 0 := by
  have hc : ∀ log : List (Vote 4), ¬ Certified 5 log 0 := fun log ⟨c, b, h⟩ => by
    have := card_le_univ (voters log (Vote.For c b) 0)
    simp at this; omega
  rw [guess_const k (β = true ∧ ¬ Certified 5 (⟨1, .finalize, 0, 0⟩ :: Late.Witness.start) 0) fun r σ H => ?_]
  · simp [hc]
  · refine Eq.trans ?_ (map_of (thief_law k hk (rule := Obeys 3) (v := ⟨1, .finalize, 0, 0⟩) rfl Late.Witness.certified rfl
      β r σ H) fun log => ¬ Certified 5 log 0)
    simp [patient, lawWith, move, Obeys, Late.Witness.start]
/-- Under the rule the vote ahead is not cast, and the thief learns nothing. -/
theorem barred (β : Bool) : guess (point 4) k (Obeys 3) 3 1 0 (thief k ⟨1, .notarize, 1, 0⟩) β = 0 := by
  have hc : ∀ u, ¬ Certified 3 ([] : List (Vote 4)) u := by simp [Certified, voters]
  rw [guess_const k False fun r σ H => ?_]
  · simp
  · simp [thief, lawWith, move, answer, step, OwnKeys.Call.step, State.view, sealWith, table_fits, Obeys, hc, PMF.pure_map]
end Seed.OwnKeys.Timed.Witness
