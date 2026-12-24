import Pingo.Seeds.Proof.Shut
import Pingo.Seeds.Witness.Responses

/-! # The step Answer can be played: a true check releases the sum of the values -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Answer

variable {F Γ : Type} [Field F] [AddCommGroup Γ]

/-- Three active signers, place 0 corrupt, keepers at places 0 and 1, and a check value with the pieces `p`. -/
def trioView (π : Places 3 F) (Γ : Type) [Zero Γ] (p : Sets 3 1 → F) : View π 1 Γ :=
  ⟨trio Γ, le_rfl, le_rfl, π.point p, value p, Proof.shares_point π p, 0, 0, 0⟩

/-- The coordinator: it sums the honest parts toward the keeper at place 1 to a key, and takes the lock at this key off the
responses. -/
def combine {π : Places 3 F} (s : View π 1 Γ) (y y' : Γ) : Prog (Call Unit π 1 Γ) Call.Reply (Option Γ) :=
  .ask (.name () s) fun _ => .ask (.answer () 1 y) fun a => .ask (.answer () 2 y') fun a' =>
    .ask (.lock () 1 ((a.getD 0).1 1 + (a'.getD 0).1 1)) fun l => .ret (l.map fun l => (a.getD 0).2 + (a'.getD 0).2 - l)

/-- **The step can be played, and `Δ ≠ 0` is needed to keep the values hidden.** With `Δ = 0` the coordinator gets the sum of the
two honest values. -/
theorem release_shows [Fintype Γ] {B : Type} [Fintype B] [Nonempty B] (π : Places 3 F) (fe : B → F)
    (table : PMF (Table Unit 3 F Γ)) (p : Sets 3 1 → F) (h : value p = 0) (y y' : Γ) :
    (realOn π 1 fe table).law (combine (trioView π Γ p) y y') = .pure (some (y + y')) := by
  have e : ∀ t m L, (lawWith (fun x r => .pure (step t m L r x)) (combine (trioView π Γ p) y y') Proof.Answer.start).map
      Prod.fst = .pure (some (y + y')) := fun t m L => by
    have c := Proof.closing _ F 3 1 π ((trioView π Γ p).scene 1) t ((), 1) le_rfl
    have z : ((trioView π Γ p).scene 1).term = 0 := by
      simp [Lock.Scene.term, View.scene, trioView, part, Proof.without_zero, Proof.point_zero, Proof.pads_zero]
    rw [z, zero_add, show ((trioView π Γ p).scene 1).delta = 0 from h, mul_zero, add_zero,
      show ((trioView π Γ p).scene 1).corruptᶜ = {1, 2} from (by decide : ({0} : Finset (Fin 3))ᶜ = {1, 2}),
      sum_pair (by decide)] at c
    have k : (trioView π Γ p).crew = trio Γ := rfl
    simp [combine, lawWith, step, k, trio, c, response, pads, mixPairs, Fin.sum_univ_three, PMF.pure_map]
    congr 2
    abel
  simp only [Proof.Answer.realOn_eq, e, PMF.bind_const]

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- One place in the field of two elements. -/
def onePlace : Places 1 (ZMod 2) := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b, fun _ => one_ne_zero⟩

/-- One honest signer, its own keeper, and a false check. -/
def lone : View onePlace 0 (ZMod 2) :=
  ⟨⟨{0}, ∅, {0}, subset_rfl, ⟨0, by decide⟩, 0⟩, le_rfl, le_rfl, fun _ => 1, 1,
    ⟨Polynomial.C 1, by simp, by simp, by simp⟩, 0, 0, 0⟩

/-- Asks for the answer on the value 0, tries both keys, and says whether one of the two locks is the response. -/
def bothKeys : Prog (Call Unit onePlace 0 (ZMod 2)) Call.Reply Bool :=
  .ask (.name () lone) fun _ => .ask (.answer () 0 0) fun a => .ask (.lock () 0 0) fun l => .ask (.lock () 0 1) fun l' =>
    .ret (decide (l = some (a.getD 0).2 ∨ l' = some (a.getD 0).2))

/-- **Control: calls under `lock` must be paid for.** With uniform pieces in a field of two elements, a program that tries both keys
always finds the lock in the protocol, and not always in the simulator. -/
theorem calls_cost : (realOn onePlace 0 id (unif _)).law bothKeys = .pure true ∧
    false ∈ ((simulated onePlace 0 (unif _)).law bothKeys).support := by
  have k : lone.crew = ⟨{0}, ∅, {0}, subset_rfl, ⟨0, by decide⟩, 0⟩ := rfl
  constructor
  · have e : ∀ t m L, (lawWith (fun x r => .pure (step t m L r x)) bothKeys Proof.Answer.start).map Prod.fst = .pure true :=
      fun t m L => by
        have z : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
        rcases z ((lone.scene 0).secret t ((), 0)) with h | h
        · simp [bothKeys, lawWith, step, k, h, response, pads, PMF.pure_map]
          congr 1
          exact (Bool.or_eq_true _ _).mpr (.inl (decide_eq_true rfl))
        · simp [bothKeys, lawWith, step, k, h, response, pads, PMF.pure_map]
          congr 1
          exact (Bool.or_eq_true _ _).mpr (.inr (decide_eq_true rfl))
    simp only [Proof.Answer.realOn_eq, e, PMF.bind_const]
  · have d : lone.delta = 1 := rfl
    simp [Env.law, simulated, bothKeys, lawWith, simulate, k, d, names, parts, Prog.bind, Lock.simulate, Responses.simulate,
      View.scene, Responses.Crew.honest, Responses.Crew.locked, Lock.Book.noted, PMF.bind_map, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def]
    exact ⟨0, 1, fun h => zero_ne_one (Option.some.inj h), fun h => zero_ne_one (Option.some.inj h)⟩

end Pingo.Seeds.Witness
