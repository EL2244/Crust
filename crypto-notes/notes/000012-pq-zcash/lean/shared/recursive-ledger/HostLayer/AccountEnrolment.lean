/-! Enrolment of a shared account on the host. The roster file is the one durable item: written once, after all n cards fit. -/
namespace LedgerRules.HostCore
structure En (R : Type) where
  private mk ::
  (file ros : Option R) (seen : List String)
variable {R : Type}
def En.start (file : Option R) : En R := ⟨file, file, []⟩
/-- a roster put together from the members' parts, whatever they are -/
def En.offer (e : En R) (r : R) : En R := if e.ros.isNone then { e with ros := r } else e
/-- member m's card; none: dropped; else the roster whose keys boot the host, once -/
def En.card (e : En R) (n : Nat) (t : R → Nat) (m : String) (fits : R → Bool) : Option (En R × Option R) := (e.ros.filter fun r => fits r && !e.seen.contains m).map fun r =>
  if e.seen.length + 1 = (if e.file.isNone then n else t r) then (⟨r, r, m :: e.seen⟩, r) else ({ e with seen := m :: e.seen }, none)
/-- all lives on one file; O: the rosters whose keys were used -/
inductive En.Run (n : Nat) (t : R → Nat) : En R → List R → Prop
  | new : Run n t (start none) []
  | again {e O} : Run n t e O → Run n t (start e.file) O
  | offer {e O} (r) : Run n t e O → Run n t (e.offer r) O
  | card {e e' O m f o} : Run n t e O → e.card n t m f = some (e', o) → Run n t e' (o.toList ++ O)
theorem En.card_file {e e' : En R} {n t m f o} (h : e.card n t m f = some (e', o)) : ∃ r ∈ e.ros, f r = true ∧ m ∉ e.seen ∧ e'.ros = e.ros ∧ e'.seen = m :: e.seen ∧
    (o = none ∧ e'.file = e.file ∨ o = some r ∧ e'.file = some r ∧ (e.file = none → e'.seen.length = n)) := by
  simp only [card, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h; obtain ⟨r, ⟨a, b⟩, c⟩ := h
  refine ⟨r, a, by simp_all, by simp_all, ?_⟩; split at c <;> split at c <;> cases c <;> simp_all
/-- keys come from the file only, so avk and vr never change -/
theorem En.once {n t} {e : En R} {O} (h : Run n t e O) : (∀ r ∈ e.file, e.ros = some r) ∧ e.seen.Nodup ∧ ∀ r ∈ O, e.file = some r := by
  induction h with
  | new => exact ⟨nofun, .nil, nofun⟩
  | again _ i => exact ⟨fun _ => id, .nil, i.2.2⟩
  | offer r _ i => unfold offer; split; exact ⟨fun x u => by simp_all [i.1 x u], i.2⟩; exact i
  | card _ c i =>
    obtain ⟨r, a, -, n, b, s, ⟨rfl, d⟩ | ⟨rfl, d, -⟩⟩ := card_file c <;> rw [b, d, s]
    · exact ⟨i.1, .cons (fun _ u e => n (e ▸ u)) i.2.1, i.2.2⟩
    · refine ⟨fun _ u => u ▸ a, .cons (fun _ u e => n (e ▸ u)) i.2.1, fun x u => ?_⟩
      rcases List.mem_cons.1 u with rfl | u; rfl; exact a.symm.trans (i.1 x (i.2.2 x u))
end LedgerRules.HostCore
