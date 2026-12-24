import Sylvanite.Spec.Math.Quantum.AlgDefs
/-! The database as a sorted list of at most `T` pairs. -/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q K : Type} {R : Q → Type} [DecidableEq Q] {M : Reg Q} [LinearOrder K] (κ : M.D ↪ K)

variable (R M) in
/-- An input with its value. -/
abbrev Entry := Σ x : M.D, R x

/-- Strictly increasing in the key `κ` of the input. -/
def Sorted (l : List (Entry R M)) : Prop := l.Pairwise fun a b => κ a.1 < κ b.1

/-- The database that a list stands for. -/
def toDb (l : List (Entry R M)) : Db R M := fun x => l.dlookup x

/-- Writes `o` at `x`: the entries before `x`, the new entry if any, the entries after `x`. -/
def setAt (l : List (Entry R M)) (x : M.D) (o : Option (R x)) : List (Entry R M) :=
  l.filter (κ ·.1 < κ x) ++ (o.map (⟨x, ·⟩)).toList ++ l.filter (κ x < κ ·.1)

/-- The number of entries of a database. -/
def raw (db : Db R M) : ℕ := (Finset.univ.filter fun x => (db x).isSome).card

variable {κ} {l l' : List (Entry R M)}

theorem Sorted.nodupKeys (h : Sorted κ l) : l.NodupKeys := by
  rw [List.nodupKeys_iff_pairwise]
  exact h.imp fun e e' => by rw [e'] at e; exact lt_irrefl _ e

theorem Sorted.toDb_eq (h : Sorted κ l) {x r} : toDb l x = some r ↔ ⟨x, r⟩ ∈ l :=
  List.mem_dlookup_iff h.nodupKeys

theorem Sorted.setAt (h : Sorted κ l) (x o) : Sorted κ (setAt κ l x o) := by
  unfold Sorted Quantum.setAt
  cases o <;>
  simp only [List.pairwise_append, List.mem_filter, Option.map_none, Option.map_some,
    Option.toList_none, Option.toList_some, List.append_nil, List.mem_append, List.mem_singleton,
    decide_eq_true_eq, List.pairwise_singleton]
  · exact ⟨h.filter _, h.filter _, fun a ha b hb => ha.2.trans hb.2⟩
  · refine ⟨⟨h.filter _, trivial, fun a ha b hb => hb ▸ ha.2⟩, h.filter _, ?_⟩
    rintro a (ha | rfl) b hb
    · exact ha.2.trans hb.2
    · exact hb.2

theorem Sorted.ext (h : Sorted κ l) (h' : Sorted κ l') (e : toDb l = toDb l') : l = l' := by
  refine List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => absurd h₁ (lt_asymm h₂)) h h' ?_
  rw [List.perm_ext_iff_of_nodup h.nodupKeys.nodup h'.nodupKeys.nodup]
  intro ⟨x, r⟩
  rw [← h.toDb_eq, ← h'.toDb_eq, e]

theorem raw_mono {db db' : Db R M} (h : ∀ x, (db x).isSome → (db' x).isSome) : raw db ≤ raw db' :=
  Finset.card_le_card fun x => by simpa using h x

theorem raw_erase_le (db : Db R M) (x o) : raw (update db x none) ≤ raw (update db x o) :=
  raw_mono fun y => by by_cases e : y = x <;> [subst e; skip] <;> simp [*]

theorem raw_update_le (db : Db R M) (x o) : raw (update db x o) ≤ raw (update db x none) + 1 := by
  refine le_trans (Finset.card_le_card fun y => ?_) (Finset.card_insert_le x _)
  by_cases e : y = x <;> [subst e; skip] <;> simp [*]

theorem raw_update_some (db : Db R M) (x r) :
    raw (update db x (some r)) = raw (update db x none) + 1 := by
  rw [raw, raw, ← Finset.card_insert_of_notMem (a := x) (by simp)]
  congr 1
  ext y
  by_cases e : y = x <;> [subst e; skip] <;> simp [*]

variable (R κ) in
/-- Sorted lists of at most `T` entries. -/
def SDb (T : ℕ) := {l : List (Entry R M) // Sorted κ l ∧ l.length ≤ T}

namespace SDb
variable {T : ℕ}

def db (s : SDb R κ T) : Db R M := toDb s.1

theorem db_injective : Injective (db : SDb R κ T → Db R M) :=
  fun s s' e => Subtype.ext (s.2.1.ext s'.2.1 e)

/-- The list without `x` has room for one more entry. -/
def Room (s : SDb R κ T) (x : M.D) : Prop := (setAt κ s.1 x none).length < T
instance (s : SDb R κ T) (x) : Decidable (s.Room x) := Nat.decLt _ _

/-- Writes `o` at `x` if the result fits. -/
def set (s : SDb R κ T) (x : M.D) (o : Option (R x)) : SDb R κ T :=
  if h : (setAt κ s.1 x o).length ≤ T then ⟨_, s.2.1.setAt x o, h⟩ else s

variable [∀ q, Fintype (R q)]

noncomputable instance : Fintype (SDb R κ T) := Fintype.ofInjective _ db_injective

end SDb
end Sylvanite.Quantum
