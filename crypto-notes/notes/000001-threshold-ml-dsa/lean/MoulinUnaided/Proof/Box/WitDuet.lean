import MoulinUnaided.Proof.Box.WitMake
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Wit
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {c : Moulin.Proof.Class} {ρ : ℕ} {s s₀ : State (duet c)} {key : StoredShare} {rid : Dig} {P : Finset (Party (duet c))}

theorem mem_on {j : Party (duet c)} : j ∈ (duet c).on ρ ↔ j.val / 3 = ρ := by simp [Setup.on]
theorem on_zero : (duet c).on 0 = {0, 1, 2} :=
  Finset.ext fun j => mem_on.trans ((by decide : ∀ j : Fin 5, j.val / 3 = 0 ↔ j ∈ ({0, 1, 2} : Finset (Fin 5))) j)
theorem on_one : (duet c).on 1 = {3, 4} :=
  Finset.ext fun j => mem_on.trans ((by decide : ∀ j : Fin 5, j.val / 3 = 1 ↔ j ∈ ({3, 4} : Finset (Fin 5))) j)
theorem card_zero : #((duet c).on 0) = 3 := on_zero ▸ (by decide : #({0, 1, 2} : Finset (Fin 5)) = 3)
theorem card_one : #((duet c).on 1) = 2 := on_one ▸ (by decide : #({3, 4} : Finset (Fin 5)) = 2)
theorem most_ge (c : Moulin.Proof.Class) : 32 ≤ most c := by cases c <;> decide
theorem duet_ok (c : Moulin.Proof.Class) : (duet c).Ok := by
  refine ⟨fun j => ⟨Nat.le_add_left _ _, by show j.val % 3 + 1 ≤ 128; omega⟩, fun ρ => ⟨fun i hi j hj l => ?_, le_rfl,
    (by norm_num : 2 ≤ 32).trans (most_ge c), by simp, ?_⟩⟩
  · have := mem_on.1 hi; have := mem_on.1 hj; have : i.val < j.val := l
    show i.val % 3 + 1 < j.val % 3 + 1
    omega
  · rcases ρ with _ | _ | ρ
    · exact .inr (card_zero.symm ▸ Nat.le_succ 2)
    · exact .inr card_one.ge
    · exact .inl (eq_empty_of_forall_notMem fun j hj => by have := mem_on.1 hj; have := j.2; simp only at this; omega)
theorem least_zero (P : Finset (Party (duet c))) : Least P 0 := fun _ _ => Fin.zero_le _
theorem zero_on : (0 : Party (duet c)) ∈ (duet c).on 0 := on_zero ▸ mem_insert_self _ _
structure Ready (s : State (duet c)) (key : StoredShare) (rid : Dig) : Prop where
  early : Early rid s
  whole : s.Whole (table (.a key.rho)) key key1
  at0 : key.run = 0 ∧ key.home = 0
  recs : ∀ x, x ∈ s.stored ↔ x.1 ∈ (duet c).on 0 \ ∅ ∧ x.2 = key
  reports : ∀ x, x ∈ s.reports ↔ x.1 ∈ (duet c).on 0 \ ∅ ∧ x.2 = key
theorem made (c : Moulin.Proof.Class) : ∃ x, ∃ s : State (duet c), ∃ key rid, Makes table ⟨fun _ => 1, 0, x, named1 _⟩ s key key1 ∧
    Ready s key rid ∧ Spread s key key1 ∧ fixed table (broken () s) = PMF.pure false ∧ ∃ j ∈ (duet c).on 0 \ ∅,
      s.stored[0]? = some (j, key) := by
  obtain ⟨x, s₀, s, key, y, rid, m, w, br, h0, h1, dq, hq, e⟩ := makes (duet_ok c) (lead_eq rfl zero_on (least_zero _))
    (least_zero _) Nat.one_pos two_pos (by rw [card_zero]; decide)
  have ⟨_, _, _, _, _, kd, _⟩ := m
  refine ⟨x, s, key, rid, m, ⟨w.early, kd.2.1, ⟨h0, h1⟩, w.recs, w.reports⟩, fun j _ => ?_, br,
    w.first (mem_sdiff.2 ⟨zero_on, notMem_empty _⟩)⟩
  rw [State.sq, h0, hq, dq]
  exact spread_of (duet_ok c) rfl rfl zero_on e j
theorem few (P : Finset (Party (duet c))) : #P ≤ most c := (card_le_univ P).trans (by
  rw [Fintype.card_fin]; exact (by norm_num : 5 ≤ 32).trans (most_ge c))
end MoulinUnaided.Box.Wit
