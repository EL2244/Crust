import Cost.Proof.Control.Size
import Cost.Statement.Sponge
import Moulin.Counted.ControlFloors
import Moulin.Counted.ControlLaws
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 600
set_option maxRecDepth 20000
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val Cost.Core Cost.Circuit.Shape
open Cost.Data (code)
variable {n z ρ σ : ℕ} {t u : Shape} {v w : Val} {α : Type}

theorem bits_iff' : (Shape.bits z).Holds (num n) ↔ n.size ≤ z := by
  cases z with
  | zero => exact ⟨fun h => by rw [num.inj h]; exact Nat.le_refl 0, fun h => congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 h))⟩
  | succ z => exact Iff.rfl
theorem value_eq' : ∀ {t : Shape}, t.value = some v → t.Holds w → w = v
  | .known _, e, h => h.trans (Option.some.inj e) | .table .., e, h => h.1.trans (Option.some.inj e)
  | .node .., e, _ | .cell .., e, _ => nomatch e
theorem width_le : ∀ {t : Shape} {v : Val}, t.Holds v → v.nat.size ≤ t.width
  | .known _, _, h => h ▸ le_rfl | .table .., _, h => h.1 ▸ le_rfl
  | .node .., .pair .., _ | .cell .., .pair .., _ => Nat.zero_le _
  | .node .., .num _, h => h.elim | .cell .., .num _, h => h
theorem parts_hold' {p q : Val} : ∀ {t : Shape}, t.Holds (pair p q) → t.left.Holds p ∧ t.right.Holds q
  | .known _, h => by subst h; exact ⟨rfl, rfl⟩ | .table .., h => by obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl⟩
  | .node .., h | .cell .., h => h
theorem rows_list {l : List Val} (h : ∀ v ∈ l, t.Holds v) : (rows l.length t).Holds (l.foldr pair (num 0)) := by
  induction l with
  | nil => rfl
  | cons v l ih => exact ⟨h v (by simp), ih fun w hw => h w (by simp [hw])⟩
theorem rows_holds [Data α] (f : Fin n → α) (h : ∀ i, t.Holds (code (f i))) : (rows n t).Holds (code f) := by
  rw [Cost.Shape.code_rows f]
  simpa using rows_list (t := t) (l := List.ofFn fun i => code (f i)) fun v hv => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv; exact h i
theorem out_holds (o : Out) : (answer ρ 0).Holds (code o) := bits_iff'.2 (Nat.le_of_succ_le_succ (out_size o).le)
theorem matrix_holds (A : Mat) : (answer ρ 1).Holds (code A) := rows_holds A fun i => rows_holds (A i) fun j =>
  rows_holds (A i j) fun _ => bits_iff'.2 (Nat.le_of_succ_le_succ (fq_size _))
theorem answer_two : answer ρ 2 = rows 3840 (.bits 513) := by simp only [answer]

theorem tagged_some {i : ℕ} (h : tagged t = some i) : (i = 0 ∨ t.width = 0) ∧ t.left.value = some (num 0) ∧
    (t.right.left.value = some (num 0) ∧ t.right.right.left.value = some (num i) ∨ t.right.left.value = some (num 1) ∧ i = 3) := by
  obtain ⟨h, f⟩ := Option.filter_eq_some_iff.1 h
  refine ⟨by simpa using f, ?_⟩
  split at h
  · next a b c => exact ⟨a, .inl ⟨b, c.trans (congrArg (fun j => some (num j)) (Option.some.inj h))⟩⟩
  · next a b => exact ⟨a, .inr ⟨b, (Option.some.inj h).symm⟩⟩
  · cases h
theorem lent_hash (hu : (lent ρ σ).out none t = some u) (x : Bytes) (hx : t.Holds (code x)) (r : Out) : u.Holds (code r) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hu
  obtain rfl | h := (tagged_some hi).1
  · exact out_holds r
  · have := (width_le hx).trans h.le
    have s := bytes_size x
    change (code x).nat.size + 1 = _ at s
    omega
end Cost.Circuit
