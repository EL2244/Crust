import Ogive.Witness.Pins.Statement
import Ogive.Witness.Won
/-! # The wins and the budget are wide -/
noncomputable section
namespace Ogive.Witness
open Classical Common Common.Hop Function
open Finset hiding image
open Shared.Games.Roster.Core.Wit
open AllLive.Witness (Can muAt path_true)
variable {f : Form} {Γ : Setting}

theorem fresh : Fresh := fun f Γ log msg => ⟨fun h ⟨e, he, m, _⟩ => h e he m, fun s h c => by
  refine lt_of_le_of_lt (card_le_card (t := insert Γ.u s) fun i hi => ?_) ((card_insert_le ..).trans_lt c)
  rcases (mem_filter.1 hi).2 with rfl | ⟨e, he, rfl, m, a⟩
  exacts [mem_insert_self .., mem_insert_of_mem (h e he m a)]⟩
theorem budget : Budget := fun f Γ Q R q n => by
  refine ⟨fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun β p k h => ⟨fun a b _ => (h b).1 a, fun a b _ => (h b).2 a⟩,
    fun z k => ⟨⟨fun h y => ⟨fun a => (h.1 a).2 y, fun a => (h.2 a).2 y⟩, fun h => ⟨fun a => ⟨Nat.le_add_left .., fun y => (h y).1 a⟩, fun a => ⟨Nat.zero_le _, fun y => (h y).2 a⟩⟩⟩,
      fun h => Nat.not_succ_le_zero 0 (h.1 0).1⟩,
    fun m k => ⟨⟨fun h y => ⟨fun a => (h.1 a).2 y, fun a => (h.2 a).2 y⟩, fun h => ⟨fun a => ⟨Nat.zero_le _, fun y => (h y).1 a⟩, fun a => ⟨Nat.le_add_left .., fun y => (h y).2 a⟩⟩⟩,
      fun h => Nat.not_succ_le_zero 0 (h.2 0).1⟩⟩
theorem zero_wins' {G : Goal f Γ} (hG : G [] []) (g : (z : Ora f Γ) → z.Ans) (a : Rho × Mat) :
    Can g (wins G (.of a 0) [] ([], ⟨take 48 (g (.inl (muAt (fun y => g (.inl y)) (.of a 0) [] ++ w1Encode 0))), 0, fun _ => false⟩)) (· = true) := by
  refine .map (can_accepts 0 ?_ ?_ (by simp only []) ?_ fun p hp => decide_eq_true ⟨hp, hG⟩)
  · funext i; simp [PK.of, high_form, Mat.app, ringMul, scale, useHint_form, decompose_form, modpm]
  · simp [size, centred]
  · simp [weight]
theorem wins_eval' {G : Goal f Γ} (hG : G [] []) (g : (z : Ora f Γ) → z.Ans) (a : Rho × Mat) {b}
    (h : Shared.Games.Lifted.OneH.Live.Path g (wins G (.of a 0) []
      ([], ⟨take 48 (g (.inl (muAt (fun y => g (.inl y)) (.of a 0) [] ++ w1Encode 0))), 0, fun _ => false⟩)) b) : b = true := by
  have nd (o : Forgery) : NoDraw (wins (f := f) (Γ := Γ) G (.of a 0) [] o) := by
    unfold wins accepts verify recompute digest fips
    exact fun _ _ _ _ => trivial
  have := path_iff.1 (path_true (zero_wins' hG g a))
  rw [fixed_eval g (nd _)] at this
  have h' := path_iff.1 h
  rw [fixed_eval g (nd _)] at h'
  exact ((PMF.mem_support_pure_iff ..).1 h').trans ((PMF.mem_support_pure_iff ..).1 this).symm
attribute [local irreducible] wins
theorem wonApproved : WonApproved := by
  intro Γ T h0
  have hG (f) : Unapproved (f := f) (Γ := Γ) [] [] := (fresh f Γ [] []).2 ∅ (by simp) (by rw [card_empty]; omega)
  refine ⟨fun ok => chance_one fun g => ?_, fun slots ok => chance_one fun g => ?_⟩
  · have z : update (0 : Γ.Party → Pair) Γ.u 0 = 0 := update_eq_self ..
    have c : Three.Checked (0 : Γ.Party → Pair) := fun S _ g => by simpa [Three.triple] using ok
    rintro ⟨_, y, ⟨a, -, x, hx, rfl⟩, run, fin⟩
    rw [h0] at hx; obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    obtain ⟨_, h1, h2⟩ := path_bind_iff.1 run
    obtain ⟨⟨_, _⟩, h1, rfl⟩ := path_map_iff.1 h1
    simp only [Three.answer, Three.State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, c, decide_true, if_true] at h1
    cases h1; cases h2
    simp only [Option.elim_some, Three.vector, Pi.zero_apply, sum_const_zero, image_zero'] at fin
    exact Bool.noConfusion (wins_eval' (hG _) g a fin)
  · have z : update (fun _ : Fin 2 => (0 : Pair)) (Pairs.hidden Γ) 0 = 0 := update_eq_self ..
    rintro ⟨_, y, ⟨a, -, x, hx, rfl⟩, run, fin⟩
    rw [h0] at hx; obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
    obtain ⟨_, h1, h2⟩ := path_bind_iff.1 run
    obtain ⟨⟨_, _⟩, h1, rfl⟩ := path_map_iff.1 h1
    simp only [Pairs.answer, Pairs.State.start, Bool.false_eq_true, if_false, Option.map_some, z, Option.filter, Pi.zero_apply, ok, implies_true,
      decide_true, if_true] at h1
    cases h1; cases h2
    have v : Pairs.vector a.2 0 = 0 := by simp [Pairs.vector, image_zero']
    simp only [Option.elim_some, v] at fin
    exact Bool.noConfusion (wins_eval' (f := .pairs slots) (hG _) g a fin)
end Ogive.Witness
