import Nunatak.Engine.Proof.Slips.SignerDeal
/-! # Other coins, with the pads and the parts moved to match

A change of the hidden seeds: new coins, and pads less a shift in the places of the dealer's pair and tags. The part of each
run whose other signer is corrupt takes the same shift. This file gives the engine's steps over fixed tables in closed form,
and the values that such a change keeps. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {α : Type}

/-! ## The change -/
/-- A seed with new coins, and its pads less `d` in the places of the dealer's pair and tags. -/
def tweak (cn : Signer → Coins F) (d : Pd F) (v : Seed F M) : Seed F M :=
  { v with coins := cn, padOne := (v.padOne.1, v.padOne.2.1 - d.1, v.padOne.2.2.1 - d.2, v.padOne.2.2.2),
           padTwo := fun a b => ((v.padTwo a b).1, (v.padTwo a b).2.1, (v.padTwo a b).2.2.1 - d.1, (v.padTwo a b).2.2.2.1 - d.2,
             (v.padTwo a b).2.2.2.2) }
/-- A part with `d` added to the dealer's pair and tags. -/
def shiftPart (d : Pd F) (P : Part F M) : Part F M := fixPart (Inputs.otherFromPart P + d) P
theorem shiftPart_zero (P : Part F M) : shiftPart 0 P = P := by rw [shiftPart, add_zero, fixPart_self]
variable (c : Corruption)
/-- The other signer of the run is corrupt. -/
def Watched (r : Run F M) : Prop := c.At r.plan.roles (roleOf (1 - r.me))
variable (Δ : Sid → Pd F)
/-- The shift of a run's part. -/
def shiftOf (r : Run F M) : Pd F := if Watched c r then Δ (r.sid.getD 0) else 0
/-- A run with its part shifted. -/
def shiftRun (r : Run F M) : Run F M := { r with st := { r.st with part := r.st.part.map (shiftPart (shiftOf c Δ r)) } }
/-- The engine's state with the part of each run shifted. -/
def shiftZ (z : RState F M) : RState F M := { z with runs := z.runs.map (shiftRun c Δ) }

section Ops
variable (z : RState F M)
theorem shiftZ_slip (k : SlipKind) (b : Prop) : shiftZ c Δ (z.slip k b) = (shiftZ c Δ z).slip k b := by
  unfold RState.slip; split_ifs <;> rfl
theorem shiftZ_named (rq : Request) (sd : Sid) : shiftZ c Δ (z.named rq sd) = (shiftZ c Δ z).named rq sd := by
  unfold RState.named RState.slip
  by_cases h : rq.plan.Ok
  · simp only [if_pos h]
    by_cases k : (z.reads rq.plan).clash rq sd
    · rw [if_pos k, if_pos (by exact k)]; rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
  · simp only [if_neg h]
    by_cases k : z.clash rq sd
    · rw [if_pos k, if_pos (by exact k)]; rfl
    · rw [if_neg k, if_neg (by exact k)]; rfl
theorem shiftZ_keyCheck (l : List B32) : shiftZ c Δ (z.keyCheck l) = (shiftZ c Δ z).keyCheck l := shiftZ_slip c Δ z _ _
theorem shiftZ_setRun (i : ℕ) (r : Run F M) : shiftZ c Δ (z.setRun i r) = (shiftZ c Δ z).setRun i (shiftRun c Δ r) := by
  simp only [shiftZ, RState.setRun, List.map_set]
theorem shiftZ_failRun (i : ℕ) (r : Run F M) : shiftZ c Δ (z.failRun i r) = (shiftZ c Δ z).failRun i (shiftRun c Δ r) := by
  unfold RState.failRun
  by_cases k : r.st.mine = []
  · rw [if_pos k, if_pos (by exact k), shiftZ_setRun]; rfl
  · rw [if_neg k, if_neg (by exact k)]
    exact congrArg (fun y : RState F M => y.drop r.party r.plan) (shiftZ_setRun c Δ z i _)
theorem shiftZ_get (i : ℕ) : (shiftZ c Δ z).runs[i]? = z.runs[i]?.map (shiftRun c Δ) := List.getElem?_map ..
theorem shiftZ_own (n : B32) : (∃ r ∈ (shiftZ c Δ z).runs, r.own = n) ↔ ∃ r ∈ z.runs, r.own = n := by
  simp only [shiftZ, List.mem_map, exists_exists_and_eq_and]; rfl
theorem shiftZ_ready (rq : Request) (sd : Sid) : (shiftZ c Δ z).ready c rq sd ↔ z.ready c rq sd := by
  simp only [RState.ready, shiftZ, List.mem_map, exists_exists_and_eq_and, shiftRun, Option.isSome_map]
end Ops

/-! ## Values that read no coin, pad, pair or tag -/
section Same
variable {I I' : Inputs F M} (e : stripI I' = stripI I) (P : Part F M) (d : Pd F) (st : RunState F M) (q : Option (Part F M))
include e
theorem dealerTables_same : I'.dealerTables (fixPart d P) { st with part := q } = I.dealerTables P st := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e; cases P <;> rfl
theorem secondTables_same (j : Signer) : I'.secondTables { st with part := q } j = I.secondTables st j := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e; rfl
theorem halvesNext_same : halvesNext I' (fixPart d P) { st with part := q } = halvesNext I P st := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e; cases P <;> rfl
theorem digests_same : I'.digests (fixPart d P) = I.digests P := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dress e; cases P <;> rfl
end Same
theorem inputs_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (r : Run F M) (rq : Request)
    (sd : Sid) : stripI (Run.inputs F M A r rq sd seed') = stripI (Run.inputs F M A r rq sd seed) := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
theorem ownTables_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (rq : Request) (sd : Sid)
    (i : Signer) : ownTables A rq sd seed' i = ownTables A rq sd seed i := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
theorem falseSignerAt_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (rq : Request) (sd : Sid)
    (r : Run F M) : falseSignerAt c A seed' rq sd (shiftRun c Δ r) = falseSignerAt c A seed rq sd r := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
theorem falseDealerAt_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (A : Mat) (z : RState F M)
    (rq : Request) (sd : Sid) (r : Run F M) (P : Part F M) (d : Pd F) :
    falseDealerAt c A (shiftZ c Δ z) seed' rq sd (shiftRun c Δ r) (fixPart d P) ↔ falseDealerAt c A z seed rq sd r P := by
  have key : ∀ (r : Run F M) (P : Part F M) (d : Pd F), (Run.inputs F M A (shiftRun c Δ r) rq sd seed').dealerTables (fixPart d P)
      (shiftRun c Δ r).st = (Run.inputs F M A r rq sd seed).dealerTables P r.st := fun r P d =>
    dealerTables_same (inputs_same e A r rq sd) P d r.st _
  unfold falseDealerAt
  simp only [shiftZ, List.mem_map, exists_exists_and_eq_and, key]
  refine and_congr_right fun _ => exists_congr fun r' => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rcases h : r'.st.part with _ | P'
  · simp [shiftRun, h]
  · have : (shiftRun c Δ r').st.part = some (shiftPart (shiftOf c Δ r') P') := by simp [shiftRun, h]
    simp only [this, Option.mem_def, Option.some.injEq, exists_eq_left', shiftPart, key]
    rfl
theorem known_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (z : RState F M) (rq : Request) (sd : Sid) :
    shiftZ c Δ (z.known c rq sd seed) = (shiftZ c Δ z).known c rq sd seed' := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e; rfl
theorem records_dress (N : Family F M) (x x' : Piece → Sid → Dress F M) (a : Rho × Mat) (piece : Party → ModPair)
    (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    records c a piece (dressAll N x') rq sd z st = records c a piece (dressAll N x) rq sd z st := rfl
theorem records_shift (seed : Family F M) (a : Rho × Mat) (piece : Party → ModPair)
    (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    records c a piece seed rq sd (shiftZ c Δ z) st = records c a piece seed rq sd z st := by
  have h₁ : ∀ i : Signer, ((shiftZ c Δ z).runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)) =
      (z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)).map (shiftRun c Δ) :=
    fun i => by rw [shiftZ, List.find?_map]; rfl
  have h₂ : ∀ o : Option (Run F M), ((o.map (shiftRun c Δ)).bind (·.st.part)).bind (Part.tags F M) =
      (o.bind (·.st.part)).bind (Part.tags F M) := fun o => by
    have k : ∀ (g : Part F M → Option ((Fin 256 → Tag) × (Fin cap → AttemptTags M))), (∀ d P, g (fixPart d P) = g P) →
        ((o.map (shiftRun c Δ)).bind (·.st.part)).bind g = (o.bind (·.st.part)).bind g := fun g hg => by
      rcases o with _ | r
      · rfl
      · rcases h : r.st.part with _ | P <;> simp [shiftRun, h, shiftPart, hg]
    exact k _ tags_fix
  have k : ∀ (o : Option (Run F M)) (p : Run F M → Bool), (∀ r, p (shiftRun c Δ r) = p r) →
      (o.map (shiftRun c Δ)).filter p = (o.filter p).map (shiftRun c Δ) := fun o p h => by
    rcases o with _ | r
    · rfl
    · rw [Option.map_some, Option.filter_some, Option.filter_some, h]; split <;> rfl
  have h₃ : ∀ o o' : Option (Run F M), ((o.map (shiftRun c Δ)).orElse fun _ => o'.map (shiftRun c Δ)) =
      (o.orElse fun _ => o').map (shiftRun c Δ) := fun o o' => by cases o <;> rfl
  unfold records
  dsimp only
  rw [h₁ 0, h₁ 1, k _ _ (fun _ => rfl), k _ _ (fun _ => rfl), h₃]
  simp only [h₁, h₂]
  cases (Option.orElse _ _ : Option (Run F M)) <;> rfl
theorem records_same {seed seed' : Family F M} (e : stripAll seed' = stripAll seed) (a : Rho × Mat) (piece : Party → ModPair)
    (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    records c a piece seed' rq sd (shiftZ c Δ z) st = records c a piece seed rq sd z st := by
  obtain ⟨N, x, x', rfl, rfl⟩ := exists_dressAll e
  rw [records_shift, records_dress c N x x']
end Nunatak.Engine.Slips.Signer
