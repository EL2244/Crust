import Block.Played.Proof.Board
import Block.Joined.Proof.Path.Game
/-! # The committees and tasks of the path -/
noncomputable section
namespace Block.Played
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Block.Joined Block.Joined.Path
set_option linter.unusedSectionVars false
variable [Params] {Q : Caps}

abbrev str : MoulinBlock.Engine.Crs (four.setup {1, 3} 3) := pathString (box four {1, 3} 3)
theorem com_old : four.com 0 = old.com := congrArg (fun s => (⟨2, s, 0⟩ : Committee τ)) (show Finset.image four.card {j | four.home j = 0} = {0, 1} by decide)
theorem com_new : four.com 1 = new.com := congrArg (fun s => (⟨2, s, 1⟩ : Committee τ)) (show Finset.image four.card {j | four.home j = 1} = {2, 3} by decide)
theorem fit_old : Fit (· ∈ ({1, 3} : Finset ℕ)) old.com := ⟨le_rfl, by simp [old], by simp [old], by simp [old, filter_insert, filter_singleton]⟩
theorem fit_new : Fit (· ∈ ({1, 3} : Finset ℕ)) new.com := ⟨le_rfl, by simp [new], by simp [new], by simp [new, filter_insert, filter_singleton]⟩
theorem four_ok : four.Ok {1, 3} := ⟨fun _ _ _ h => h, fun ρ => by
  rcases ρ with _ | _ | ρ
  exacts [.inl (com_old ▸ fit_old), .inl (com_new ▸ fit_new),
    .inr ⟨image_eq_empty.2 (filter_eq_empty_iff.2 fun j _ => by fin_cases j <;> simp), le_rfl, by show 2 ≤ 128; omega⟩]⟩
theorem task_made (k) : Joined.taskOf key k made = .keygen old.com := congrArg Task.keygen com_old
theorem task_moved (k) : Joined.taskOf key k moved = .reshare 0 old {0, 1} new.com := by
  simp only [Joined.taskOf, com_old, com_new]; exact congrArg (Task.reshare 0 _ · _) (by decide)
theorem task_drawn (k) : Joined.taskOf key k drawn = .batch 1 new {2, 3} k := by
  simp only [Joined.taskOf, com_new]; exact congrArg (Task.batch 1 _ · k) (by decide)
theorem sets : (four.setup {1, 3} 3).on 0 = ({0, 1} : Finset (Fin 4)) ∧ (four.setup {1, 3} 3).on 1 = ({2, 3} : Finset (Fin 4)) ∧
    (four.setup {1, 3} 3).C = ({1, 3} : Finset (Fin 4)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [Engine.Setup.on]
theorem sorted (a b : Fin 4) (h : a < b) : ({a, b} : Finset (Fin 4)).sort (· ≤ ·) = [a, b] := by
  rw [sort_insert _ (by simpa using h.le) (by simpa using h.ne), sort_singleton]
theorem lone {S : Finset (Fin 4)} {l : List (Fin 4)} (h : S \ {1, 3} = l.toFinset) (hl : l.length ≤ 1) : Engine.honest (G := four.setup {1, 3} 3) S = l := by
  rw [Engine.honest, sets.2.2]
  erw [h]
  rcases l with _ | ⟨a, _ | _⟩
  exacts [sort_empty _, by simp, absurd hl (by simp)]
/-- What `leads_session` asks of the three tasks. -/
def Cast (t : Job four {1, 3} 3) (h : Fin 4) (l : List (Fin 4)) : Prop :=
  t.Ok ∧ (t.old.sort (· ≤ ·)).head? = some h ∧ (Engine.honest t.old).head? = some h ∧ crowd t = l
theorem cast_made : Cast made 0 [0] := by
  have o : made.old = ({0, 1} : Finset (Fin 4)) := sets.1
  have a : Engine.honest made.old = [0] := o ▸ lone (S := {0, 1}) (l := [0]) (by decide) le_rfl
  exact ⟨⟨fun _ h => by cases h; exact sets.1 ▸ le_rfl, trivial⟩, by rw [o]; erw [sorted 0 1 (by decide)]; rfl, by rw [a]; rfl,
    by rw [crowd, a, show made.new \ made.old = ∅ from Finset.sdiff_self _, lone (l := []) (empty_sdiff _) zero_le_one]; rfl⟩
theorem cast_moved : Cast moved 0 [0, 2] := by
  have a : Engine.honest moved.old = [0] := lone (S := {0, 1}) (l := [0]) (by decide) le_rfl
  have n : moved.new = ({2, 3} : Finset (Fin 4)) := sets.2.1
  exact ⟨⟨fun _ h => by cases h; exact sets.2.1 ▸ le_rfl, sets.1.ge, le_rfl, one_ne_zero⟩, by erw [sorted 0 1 (by decide)]; rfl, by rw [a]; rfl,
    by rw [crowd, a, n, lone (l := [2]) (by ext j; fin_cases j <;> simp [MoulinBlock.Engine.Task.old]) le_rfl]; rfl⟩
theorem cast_drawn : Cast drawn 2 [2] := by
  have a : Engine.honest drawn.old = [2] := lone (S := {2, 3}) (l := [2]) (by decide) le_rfl
  exact ⟨⟨nofun, sets.2.1.ge, le_rfl, rfl⟩, by erw [sorted 2 3 (by decide)]; rfl, by rw [a]; rfl,
    by rw [crowd, a, lone (l := []) (S := drawn.new \ drawn.old) (by simp [MoulinBlock.Engine.Task.new, MoulinBlock.Engine.Task.to]) zero_le_one]; rfl⟩
def more : Task → ℕ × ℕ × ℕ | .keygen _ => (1, 0, 0) | .reshare .. => (0, 1, 0) | .batch .. => (0, 0, 1)
theorem enrol_eq {b : Prep} {sid t n} (h : b.named sid = none) (f : t.Fit (· ∈ ({1, 3} : Finset ℕ)))
    (e : n = b.count + more t) (c : n ≤ (1, Q.resharings, Q.blocks)) :
    enrol Q false {1, 3} b sid t = { b with named := update b.named sid (some (t, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := n } := by
  subst e
  cases t <;> simp only [enrol, Prep.name] <;> rw [if_pos ⟨h, f, c, by simp [Prep.Tossed]⟩] <;> rfl
theorem takes {b : Prep} {sid t n} (h : b.named sid = none)
    (e : enrol Q false {1, 3} b sid t = { b with named := update b.named sid (some (t, ⟨0, 0, 0, 0, 0, 0, 0⟩)), count := n }) : Takes Q false {1, 3} b sid t :=
  ⟨h, by rw [e]; simp⟩
def zero : Named := ⟨0, 0, 0, 0, 0, 0, 0⟩
/-- The resource after the session `sid` entered. -/
def filed (b : Prep) (sid : ℕ) (t : Task) (n : ℕ × ℕ × ℕ) (f : ℕ → Fetched) : Prep :=
  { b with named := update b.named sid (some (t, zero)), count := n, drawn := update b.drawn sid (some f) }
def prep₁ (f : ℕ → Fetched) : Prep := (filed .empty 0 (.keygen old.com) (1, 0, 0) f).give 0 0 false f
def prep₂ (f g : ℕ → Fetched) : Prep := (((filed (prep₁ f) 1 (.reshare 0 old {0, 1} new.com) (1, 1, 0) g).give 0 1 false g).give 2 1 true g).join 3
variable {f g : ℕ → Fetched}
theorem enrol₀ (k) : enrol Q false {1, 3} .empty 0 (Joined.taskOf key k made) =
    { Prep.empty with named := update Prep.empty.named 0 (some (Joined.taskOf key k made, zero)), count := (1, 0, 0) } := by
  rw [task_made]; exact enrol_eq rfl fit_old rfl ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
theorem enrol₁ (h : 1 ≤ Q.resharings) (k) : enrol Q false {1, 3} (prep₁ f) 1 (Joined.taskOf key k moved) =
    { prep₁ f with named := update (prep₁ f).named 1 (some (Joined.taskOf key k moved, zero)), count := (1, 1, 0) } := by
  rw [task_moved]; exact enrol_eq rfl ⟨fit_old, Subset.rfl, le_rfl, fit_new⟩ rfl ⟨le_rfl, h, Nat.zero_le _⟩
theorem enrol₂ (h : 1 ≤ Q.resharings) (h' : 1 ≤ Q.blocks) (k) : enrol Q false {1, 3} (prep₂ f g) 3 (Joined.taskOf key k drawn) =
    { prep₂ f g with named := update (prep₂ f g).named 3 (some (Joined.taskOf key k drawn, zero)), count := (1, 1, 1) } := by
  rw [task_drawn]; exact enrol_eq rfl ⟨fit_new, Subset.rfl, le_rfl⟩ rfl ⟨le_rfl, h, h'⟩
end Block.Played
