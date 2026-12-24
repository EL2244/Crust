import Nunatak.Whole.Later.Statement
import Nunatak.Whole.Bound.Proof.Top
import Nunatak.Engine.Keygen.Proof.Bind.Order
/-! # The wider win, from the claim on older digests -/
noncomputable section
namespace Nunatak.Whole.Later
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Keygen.Bind
open Nunatak.Whole.Bound (outside outside_calls)
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

theorem wider : Wider := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J n hn
  have hn := outside_calls c expandA e e' Fw H C strong B (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) hn
  have a := timed_le c D nm Mac prf expandA dg (outside c e e' Fw expandA H C strong B)
    (A := fun y past N => Wins c y past N ∧ y.1 ∈ J) (A₁ := fun y _ N => Bound.Wins c y N ∧ y.1 ∈ J) (A₂ := fun _ => Stale c)
    fun y past s t ⟨⟨g, i, m, e, pa, no, h⟩, j⟩ => (Classical.em _).elim .inr fun ns =>
      .inl ⟨⟨g, i, m, e, pa, no, fun a n' p e' o => ns ⟨_, _, a, (passed_cases t e pa).1, p, h a n' p e' o⟩⟩, j⟩
  rw [same_game G κ _ L' D nm Mac prf expandA c dg _ fun y N => Bound.Wins c y N ∧ y.1 ∈ J] at a
  exact a.trans (add_le_add le_rfl (recent G κ _ L' D nm Mac prf expandA c dg _ _ n
    (hn.of_le (by rintro (_ | _ | _ | _ | _ | _ | _) h <;> exact h))))

theorem narrower : Narrower := by
  intro _ H expandA G κ F M e e' L L' C D nm Mac Fw prf c dg strong B J
  unfold Bound.chance chance
  rw [← same_game G κ _ L' D nm Mac prf expandA c dg _ fun y N => Bound.Wins c y N ∧ y.1 ∈ J]
  have a := timed_le c D nm Mac prf expandA dg (outside c e e' Fw expandA H C strong B)
    (A := fun y _ N => Bound.Wins c y N ∧ y.1 ∈ J) (A₁ := fun y past N => Wins c y past N ∧ y.1 ∈ J) (A₂ := fun _ _ _ => False)
    fun y past s t ⟨⟨g, i, m, e, pa, no, h⟩, j⟩ => .inl ⟨⟨g, i, m, e, pa, no, fun a n' p e' o => (h a n' p e' o).elim⟩, j⟩
  have z : timed c D nm Mac prf expandA dg (fun _ _ _ => False) (outside c e e' Fw expandA H C strong B) = 0 := by
    rw [timed_eq, Env.Pr, ← mean_ind_true, Env.law_map, mean_map]
    simp [ind, mean_const]
  rwa [z, add_zero] at a

theorem inTime : InTime := by
  intro κ c y past N ⟨g, i, n, en, pa, no, t⟩
  refine ⟨g, i, n, en, pa, no, fun a n' p e' o => (t a n' e' o).resolve_right fun x => x ?_⟩
  obtain ⟨_, m, _, em, _, d, _⟩ := p
  exact ⟨m, em, d⟩
end Nunatak.Whole.Later
