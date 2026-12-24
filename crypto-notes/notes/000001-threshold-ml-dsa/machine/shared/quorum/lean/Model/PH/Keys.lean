import Model.RO.RGame
/-! The keys of a batch against those of the newest stored share of its name. -/
namespace E2E.RO
open Classical Skel E2E
variable {K : Kem1}

/-- The fingerprint of a key, and whether the keys of some pair have different ones. -/
def stamp (k : Nat) : BP K Bytes := (runHash k (fun _ => 0) 0 0).map (·.take 64)
noncomputable def unlike (l : List (Nat × Nat)) : BP K Bool :=
  (each (fun x : Nat × Nat => (stamp x.1).bind fun a => (stamp x.2).map fun b => decide (a ≠ b)) l).map (·.any id)
/-- The keys of process number h, a batch, each with that of the newest stored share of its name. -/
noncomputable def duos (U : Setup) (s : RWorld K) (h : Nat) : List (Nat × Nat) :=
  match (s.procs[h]?).bind fun P => ((s.disk P.p).find? (some ·.name = P.name)).map (P, ·) with
  | some (P, d) => ((fellows (U.com P.p.1) (oldId P.p.2)).filter fun j => P.hd.kind = .batch ∧ j ∈ (U.par P.hd).places ∧ j ≠ P.i).map
      fun j => (P.pk j, d.pk j)
  | none => []
def OnDisk (s : RWorld K) : Prop := ∀ P ∈ s.procs, P.hd.kind = .batch → ∃ d ∈ s.disk P.p, some d.name = P.name
/-- The event ev, or a batch has no stored share, or a process in the list holds a key with another fingerprint than the stored share. -/
noncomputable def orUnkeyed (U : Setup) {α : Type} (ev : Env → α → RWorld K → Prop) (l : α → List Nat) (E : Env) (o : α) (s : RWorld K) : BP K Bool :=
  if ev E o s then .ret true else if OnDisk s then unlike (((l o).take 128).flatMap (duos U s)) else .ret true
end E2E.RO
