import Gyre.Late.Proof.StepCall
/-! # Helpers for the steps of processes -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

theorem blank_at {s : State κ} {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) : s.blank.procs[n]? = some x.blank := by
  simp [hx]
theorem blank_none {s : State κ} {n : ℕ} (hx : s.procs[n]? = none) : s.blank.procs[n]? = none := by simp [hx]
theorem engine_at {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Engine.State p} (hr : Rel ρ ω s s') {n : ℕ} {x : Proc κ}
    (hx : s.procs[n]? = some x) : s'.procs[n]? = some (proc' ρ x) := by simp [hr.procs, hx]
theorem engine_none {ρ : Record κ} {ω : Coins p} {s : State κ} {s' : Engine.State p} (hr : Rel ρ ω s s') {n : ℕ}
    (hx : s.procs[n]? = none) : s'.procs[n]? = none := by simp [hr.procs, hx]
@[simp] theorem proc'_party (ρ : Record κ) (x : Proc κ) : (proc' ρ x).party = x.party := rfl
@[simp] theorem proc'_task (ρ : Record κ) (x : Proc κ) : (proc' ρ x).task = task' ρ x.job := rfl
@[simp] theorem proc'_halted (ρ : Record κ) (x : Proc κ) : (proc' ρ x).halted = x.halted := rfl
@[simp] theorem proc'_members (ρ : Record κ) (x : Proc κ) : (proc' ρ x).members = x.batch.map (members ρ ·.1) := rfl
theorem proc'_view (ρ : Record κ) (x : Proc κ) : (proc' ρ x).view = x.seen.elim [] fun V => view ρ V.head V.rest := rfl
@[simp] theorem blank_party (x : Proc κ) : x.blank.party = x.party := rfl
@[simp] theorem blank_batch (x : Proc κ) : x.blank.batch = x.batch := rfl
@[simp] theorem blank_halted (x : Proc κ) : x.blank.halted = x.halted := rfl
@[simp] theorem blank_seen (x : Proc κ) : x.blank.seen = x.seen := rfl
@[simp] theorem blank_said (x : Proc κ) : x.blank.said = x.said := rfl
@[simp] theorem blank_own (x : Proc κ) : x.blank.own = x.own := rfl
@[simp] theorem blank_job (x : Proc κ) : x.blank.job = x.job := rfl

section
variable {ν : Fin p.procs → κ.Digest} {ρ : Record κ} (hf : Facts F Γ H E ν ρ)
include hf
/-- The node of `Gyre.Engine` at the translated process is its place in the late game. -/
theorem engine_node {s : State κ} {s' : Engine.State p} {ω : Coins p} (hr : Rel ρ ω s s') (hu : Under ρ s) (hi : Inv ν s)
    (hB : Bound ρ.log) {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {b} (hb : x.batch = some b) :
    Engine.node Γ H E ω s' (task' ρ x.job, members ρ b.1) x.party (proc' ρ x).view = place Γ H E s x := by
  obtain ⟨obj, hlist, -⟩ := hi.joined x (List.mem_of_getElem? hx) b.1 b.2 hb
  rw [← sid'_eq hf (log_sub hu hlist), proc'_view]
  cases hV : x.seen with
  | none => simp [place, hV, Engine.node]
  | some V => simp only [Option.elim, place, hV]; exact node_eq hf hr hu hi hB hx hb hV V.rest
end
end Gyre.Late
