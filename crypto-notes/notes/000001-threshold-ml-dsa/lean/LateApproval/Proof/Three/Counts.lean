import LateApproval.Proof.Three.Defs
import LateApproval.Proof.Opens

/-! # Three rounds: the steps of the simulator are short, its attempts fit, and the calls of the forger -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables Opens
open MoulinCores (bits Costs costs_iff)
variable {p : Profile}

theorem calls_walk (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) (i live s) :
    (walk A l κ xs i live s).Calls (fun _ => true) (17 * xs.length) := by
  induction xs generalizing i live s with
  | nil => trivial
  | cons x xs ih =>
    rw [walk]
    refine Prog.Calls.bind_le (b := 17 * xs.length) (calls_opens ..) (fun r => ?_) (by simp only [List.length_cons]; omega)
    rcases r with _ | ⟨y, c⟩
    · trivial
    · exact fun _ _ => ih ..
theorem costs_walk (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) (i live s) :
    Costs toll (walk A l κ xs i live s) (34 * xs.length) := by
  induction xs generalizing i live s with
  | nil => trivial
  | cons x xs ih =>
    rw [walk]
    refine Costs.bind (b := 34 * xs.length) (costs_opens ..) (fun r => ?_) (by simp only [List.length_cons]; omega)
    rcases r with _ | ⟨y, c⟩
    · trivial
    · exact fun _ _ _ _ => ih ..
theorem only_walk (ok : ∀ A w, Injective (p.rank A w)) {A : Mat} (hA : Spread A) (Q : ℕ) (l : Listing p) (κ : Toss) (xs : List Position) (i live s) :
    Only (Caps.Fit ⟨Q, 16, bits 500⟩) (walk A l κ xs i live s) := by
  induction xs generalizing i live s with
  | nil => trivial
  | cons x xs ih =>
    rw [walk]
    refine Fresh.only_bind (only_opens ok hA ..) fun r => ?_
    rcases r with _ | ⟨y, c⟩
    · trivial
    · exact fun _ _ _ _ => ih ..

/-- A step of the simulator makes at most 272 calls. -/
theorem calls_simulate (k : Public) (x : Ask p) (s : Sim p) : (simulate k x s).Calls (fun _ => true) 272 := by
  cases x with
  | key | coin | verdict => trivial
  | nonce => exact fun _ _ => trivial
  | kit | plus | mask => exact fun _ => trivial
  | commit a C v =>
    rw [simulate]
    exact Prog.Calls.sample_bind fun o => Prog.Calls.bind_le (b := 0) (calls_picked o) (fun _ _ _ _ => trivial) (by norm_num)
  | complete l =>
    rw [simulate]
    refine Prog.Calls.sample_bind fun κ => Prog.Calls.ite trivial ((calls_walk ..).map.mono ?_)
    have := List.length_take_le 16 l.positions
    omega
/-- Each attempt of the simulator fits. -/
theorem only_simulate (ok : ∀ A w, Injective (p.rank A w)) (Q : ℕ) (k : Public) (hA : Spread k.1.2) (x : Ask p) (s : Sim p) :
    Only (Caps.Fit ⟨Q, 16, bits 500⟩) (simulate k x s) := by
  cases x with
  | key | coin | verdict => trivial
  | nonce => exact fun _ _ _ _ => trivial
  | kit | plus | mask => exact fun _ _ => trivial
  | commit a C v =>
    rw [simulate]
    intro o _
    exact Fresh.only_bind (u := picked o) (only_picked _ o) fun _ _ _ _ _ _ _ => trivial
  | complete l =>
    rw [simulate]
    intro κ _
    exact Counted.ite_of (P := Only _) trivial (Fresh.only_map (only_walk ok hA ..))

/-- The calls of the hash that the forger makes for one call of the vault. -/
def price : Ask p → ℕ | .commit .. => 16 | .complete _ => 544 | _ => 0
theorem costs_simulate (k : Public) (x : Ask p) (s : Sim p) : Costs toll (simulate k x s) (price x) := by
  cases x with
  | key | coin | verdict => trivial
  | nonce => exact fun _ _ _ _ => trivial
  | kit | plus | mask => exact fun _ _ => trivial
  | commit a C v =>
    rw [simulate]
    intro o _
    exact Costs.bind (p := picked o) (b := 0) (costs_picked o) (fun _ _ _ _ _ _ _ => trivial) le_rfl
  | complete l =>
    rw [simulate]
    intro κ _
    refine Costs.ite trivial ((costs_walk ..).map.le ?_)
    have := List.length_take_le 16 l.positions
    show _ ≤ 544
    omega
theorem forgerCalls : ForgerCalls := by
  intro p C C' Q n A h m k hA
  have one : Costs (Sum.elim (fun _ => 1) price) (around C C' Q A) (1 * h + 544 * m) :=
    Counted.costs_around C C' Q (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun x => by cases x <;> simp [price]) le_rfl hA
  rw [one_mul] at one
  have := Costs.serve (costs_host (S := bare p) (start := ({} : Sim p)) (step := simulate) (caps n) rfl k (costs_simulate k)) (one.map (f := Prod.fst))
    (({} : Sim p), [], [], fun _ => none)
  exact costs_iff.1 (this.map (f := Prod.fst))

end LateApproval.Three
