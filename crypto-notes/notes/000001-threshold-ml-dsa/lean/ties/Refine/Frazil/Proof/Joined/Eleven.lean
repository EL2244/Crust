import Refine.Frazil.Statement.Joined
import Refine.Frazil.Proof.Profile.Facts
import Refine.Frazil.Proof.Sources.Base
import Refine.Frazil.Proof.View.Base
/-! # Facts on the eleven rows with options -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Classical Refine.Frazil.Proof
open frazil.profile (Profile)
variable {p : Profile}

theorem _root_.Refine.Frazil.Listed.eleven (h : Listed p) : Eleven p := ⟨h.toLoose, h.all, h.flat, h.bare.1⟩
instance : Coe (Listed p) (Eleven p) := ⟨Listed.eleven⟩
instance : Coe (Eleven p) (Loose p) := ⟨Eleven.toLoose⟩
instance {g : key.Group} : Coe (FitGroup g) (GroupOn Eleven g) := ⟨fun h => h.mono h.row.eleven⟩
instance {sh : key.Share} : Coe (FitShare sh) (ShareOn Eleven sh) := ⟨fun h => h.mono h.group.row.eleven⟩
theorem loosened {sh : key.Share} (h : ShareOn Eleven sh) : ShareOn Loose sh := h.mono h.group.row.toLoose
theorem _root_.Refine.SeedEngine.Either.seeded' {k : seed_engine.keys.Keys} (h : Either k) : Seeded k :=
  have a := h.fit.seeded
  ⟨a.valid, a.me, a.seeds, a.sets, a.signed⟩
namespace Eleven
variable (h : Eleven p)
include h
theorem mem : (decide (Three p), p.t.val, p.n.val, p.f.val, p.slots.val, constants p) ∈ allRows := by
  refine (List.mem_append.1 (h.toTabled.mem_loose h.loosely)).resolve_right fun m => h.flat ?_
  exact (by decide : ∀ x ∈ newRows, x.2.2.1 ≤ 3 * x.2.2.2.1 ∧ 1 < x.2.2.2.2.1) _ m
theorem sizes : 1 ≤ p.f.val ∧ p.f.val ≤ 8 ∧ p.t.val = 2 * p.f.val + 1 ∧ p.t.val ≤ p.n.val ∧ p.n.val ≤ 25 ∧
    p.n.val ≤ 3 * p.f.val + 1 ∧ 1 ≤ p.slots.val ∧ p.slots.val ≤ p.f.val + 1 :=
  (by decide : ∀ x ∈ allRows, 1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 8 ∧ x.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 25 ∧
    x.2.2.1 ≤ 3 * x.2.2.2.1 + 1 ∧ 1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ x.2.2.2.1 + 1) _ h.mem
theorem shape : (p.n.val = 2 * p.f.val + 1 ∧ p.slots.val = 1) ∨ (p.n.val = 3 * p.f.val + 1 ∧ p.slots.val = p.f.val + 1) :=
  (by decide : ∀ x ∈ allRows, (x.2.2.1 = 2 * x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 = 1) ∨ (x.2.2.1 = 3 * x.2.2.2.1 + 1 ∧ x.2.2.2.2.1 = x.2.2.2.1 + 1)) _ h.mem
theorem sets_le : (p.n.val - 1).choose p.f.val ≤ 735471 ∧ p.n.val.choose p.f.val ≤ 1081575 ∧ 3 ≤ p.n.val.choose p.f.val :=
  (by decide +kernel : ∀ x ∈ allRows, (x.2.2.1 - 1).choose x.2.2.2.1 ≤ 735471 ∧ x.2.2.1.choose x.2.2.2.1 ≤ 1081575 ∧ 3 ≤ x.2.2.1.choose x.2.2.2.1) _ h.mem
theorem valid {t} (s : Serves t p) : Valid t := by
  have := h.sizes; have := h.shape; have := h.sets_le
  obtain ⟨a, b, c⟩ := s
  unfold Valid; rw [a, b, c]; omega
theorem one_slot {t} (s : Serves t p) : t.slots.val = 1 ∨ decide (Folds p) = false := by
  have := h.sizes
  by_cases f : Folds p
  · exact .inl (by have := h.flat; unfold Spreads at this; rw [s.2.2]; by_contra c; exact this ⟨f, by omega⟩)
  · exact .inr (decide_eq_false f)
/-- The same row, with the signers of a batch named. -/
theorem named (c : Naming p) {S : U32} (q : S.val = 0 ∨ Quorum p S.val) : Eleven { p with guards := .Signers S } :=
  ⟨⟨⟨h.row, h.kind, h.seeds, h.signers, h.approval, fun e => absurd (h.loosely.symm.trans e) (by simp),
    fun _ => ⟨h.all, h.flat, fun _ => ⟨((h.guards c.guarded).2.2 c).1, q⟩⟩, fun e => absurd c.guarded (h.levers e).2.2.2.1⟩, h.loose⟩, h.all, h.flat, h.loosely⟩
end Eleven
theorem _root_.Refine.Frazil.Listed.onAllSets (h : Listed p) : OnAllSets p := ⟨h.toLoose, h.all, h.flat⟩
instance : Coe (OnAllSets p) (Loose p) := ⟨OnAllSets.toLoose⟩
theorem OnAllSets.valid (h : OnAllSets p) {t} (s : Serves t p) : Valid t := by
  have := h.toTabled.sizes; have := h.sizes; have := h.sets_le
  obtain ⟨a, b, c⟩ := s
  unfold Valid; rw [a, b, c]; omega
theorem OnAllSets.one_slot (h : OnAllSets p) {t} (s : Serves t p) : t.slots.val = 1 ∨ decide (Folds p) = false := by
  have := h.sizes
  by_cases f : Folds p
  · exact .inl (by have := h.flat; unfold Spreads at this; rw [s.2.2]; by_contra c; exact this ⟨f, by omega⟩)
  · exact .inr (decide_eq_false f)
/-- The rows of the robust form lie on all sets and do not fold. -/
theorem firm_onAllSets (h : Tabled p) (e : p.firm = true) : OnAllSets p := by
  have m := (h.mem_firm e).2
  have a : p.seeds = .All := h.seeds_eq.trans ((by decide : ∀ x ∈ firmRows, (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).1 = .All) _ m)
  have f : 3 * p.f.val < p.n.val := (by decide : ∀ x ∈ firmRows, 3 * x.2.2.2.1 < x.2.2.1) _ m
  exact ⟨⟨h, by simp [Fixed, a]⟩, a, fun c => absurd c.1 (by unfold Folds; omega)⟩
theorem everyone_le (h : Tabled p) : everyone p < 2 ^ 32 :=
  (everyone_lt p).trans_le (Nat.pow_le_pow_right (by norm_num) (by have := h.sizes; omega))
/-- The profile for the batch of a body is the profile itself, or names a set of T holders. -/
theorem asked_ok (h : Eleven p) {b x} (e : asked p b = .ok x) : Eleven x.1 ∧ x.2.length ≤ b.length ∧ b.length ≤ x.2.length + 4 ∧
    (x.1 = p ∨ Naming p ∧ ∃ S, x.1 = { p with guards := .Signers S }) := by
  unfold asked at e
  dsimp only at e
  split at e
  · cases e; exact ⟨h, le_rfl, by simp, .inl rfl⟩
  rename_i c
  split at e
  · cases e
  split at e
  swap
  · cases e
  rename_i l q
  cases e
  have lt : number (b.drop 8) < 2 ^ 32 := q.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by have := h.sizes; omega))
  exact ⟨h.named (not_not.1 c) (.inr (by rwa [show (⟨.ofNat _ (number (b.drop 8))⟩ : U32).val = _ from Nat.mod_eq_of_lt lt])), by simp,
    by simp; omega, .inr ⟨not_not.1 c, _, rfl⟩⟩

end Refine.Frazil.Joined
