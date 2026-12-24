import Sylvanite.Spec.Math.Quantum.SparseDb
/-!
Sorted entry lists give every database: `setAt` is pointwise update, `raw` is list length. `SDb` holds exactly the
databases with `raw` ≤ `T`; `set` is update given `Room`.
-/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q K : Type} {R : Q → Type} [DecidableEq Q] {M : Reg Q} [LinearOrder K] (κ : M.D ↪ K)

variable {κ} {l : List (Entry R M)}
theorem Sorted.toDb_setAt (h : Sorted κ l) (x o) :
    toDb (Quantum.setAt κ l x o) = update (toDb l) x o := by
  funext y
  refine Option.ext fun r => ?_
  rw [(h.setAt x o).toDb_eq]
  by_cases e : y = x
  · subst e
    cases o <;> simp [Quantum.setAt, eq_comm]
  · have : κ y < κ x ∨ κ x < κ y := lt_or_gt_of_ne fun e' => e (κ.injective e')
    rw [update_of_ne e, h.toDb_eq]
    cases o <;> simp [Quantum.setAt, e] <;> tauto

theorem Sorted.raw_toDb (h : Sorted κ l) : raw (toDb l) = l.length := by
  have : (Finset.univ.filter fun x => (toDb l x).isSome) = l.keys.toFinset := by
    ext x; simp [toDb, List.dlookup_isSome]
  rw [raw, this, List.toFinset_card_of_nodup h.nodupKeys, List.keys, List.length_map]

variable (κ) in
theorem exists_sorted (db : Db R M) : ∃ l, Sorted κ l ∧ toDb l = db := by
  induction h : raw db generalizing db with
  | zero =>
    refine ⟨[], .nil, funext fun x => ?_⟩
    have := Finset.card_eq_zero.1 h
    have := Finset.filter_eq_empty_iff.1 this (Finset.mem_univ x)
    exact (Option.not_isSome_iff_eq_none.1 this).symm
  | succ n ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < raw db by omega)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hx).2
    have e : update db x (some r) = db := by rw [← hr, update_eq_self]
    obtain ⟨l, hl, el⟩ := ih (update db x none) (by
      have := raw_update_some db x r
      rw [e] at this; omega)
    exact ⟨_, hl.setAt x (some r), by rw [hl.toDb_setAt, el, update_idem, e]⟩

namespace SDb
variable {T : ℕ}

theorem raw_db (s : SDb R κ T) : raw s.db ≤ T := s.2.1.raw_toDb.trans_le s.2.2

theorem exists_db {d : Db R M} (h : raw d ≤ T) : ∃ s : SDb R κ T, s.db = d := by
  obtain ⟨l, hl, rfl⟩ := exists_sorted κ d
  exact ⟨⟨l, hl, hl.raw_toDb ▸ h⟩, rfl⟩

theorem room_iff (s : SDb R κ T) (x) : s.Room x ↔ raw (update s.db x none) < T := by
  rw [Room, ← (s.2.1.setAt x none).raw_toDb, s.2.1.toDb_setAt]; rfl

theorem db_set {s : SDb R κ T} {x} (h : s.Room x) (o) : (s.set x o).db = update s.db x o := by
  have : (setAt κ s.1 x o).length ≤ T := by
    rw [← (s.2.1.setAt x o).raw_toDb, s.2.1.toDb_setAt]
    exact (raw_update_le _ x o).trans ((s.room_iff x).1 h)
  exact (congrArg db (dif_pos this)).trans (s.2.1.toDb_setAt x o)

end SDb
end Sylvanite.Quantum
