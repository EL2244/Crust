import Nunatak.Engine.Proof.Honest.Walk
/-! # Erasing the values of the runs whose signers are both honest, in the engine's state -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

namespace Eraser
variable (e : Eraser F M) (c : Corruption)
/-- The eraser for the given roles: `e` if both signers are honest, and none otherwise. -/
def pick (roles : Roles) : Eraser F M := if BothHonest c roles then e else keepAll
/-- A run with its values erased. -/
def run (r : Run F M) : Run F M :=
  { r with
    gOld := fun j => (e.pick c r.plan.roles).g (r.gOld j)
    st := (e.pick c r.plan.roles).st r.st
    gs := r.gs.map (e.pick c r.plan.roles).gs }
/-- A kept nonce with its rounding erased. -/
def kept (k : Kept) : Kept := (k.1, k.2.1, k.2.2.1, k.2.2.2.1, (e.pick c k.2.2.2.1).g k.2.2.2.2)
/-- The engine's state with the values of its runs and kept nonces erased. -/
def state (z : RState F M) : RState F M := { z with runs := z.runs.map (e.run c), kept := z.kept.map (e.kept c) }
variable {c}
theorem pick_both {roles : Roles} (h : BothHonest c roles) : e.pick c roles = e := if_pos h
theorem pick_not {roles : Roles} (h : ¬ BothHonest c roles) : e.pick c roles = keepAll := if_neg h
theorem run_not {r : Run F M} (h : ¬ BothHonest c r.plan.roles) : e.run c r = r := by
  unfold run; rw [pick_not e h, keepAll_st]; simp [keepAll]
theorem keepAll_state (z : RState F M) : (keepAll : Eraser F M).state c z = z := by
  have h (roles : Roles) : (keepAll : Eraser F M).pick c roles = keepAll := ite_self _
  have h₁ : (keepAll : Eraser F M).run c = id := funext fun r => by unfold run; rw [h, keepAll_st]; simp [keepAll]
  have h₂ : (keepAll : Eraser F M).kept c = id := funext fun k => by unfold kept; rw [h]; rfl
  simp [state, h₁, h₂]
variable (z : RState F M)
theorem request_run (r : Run F M) : (e.run c r).request = r.request := rfl
theorem state_slip (k : SlipKind) (b : Prop) : (e.state c z).slip k b = e.state c (z.slip k b) := by
  unfold RState.slip; split_ifs <;> rfl
theorem state_named (rq : Request) (sd : Sid) : (e.state c z).named rq sd = e.state c (z.named rq sd) := by
  unfold RState.named
  split_ifs
  · exact congrArg (fun y : RState F M => ({ y with names := (z.reads rq.plan).names ++ [(rq, sd)] } : RState F M))
      (state_slip e (z.reads rq.plan) _ _)
  · exact congrArg (fun y : RState F M => ({ y with names := z.names ++ [(rq, sd)] } : RState F M)) (state_slip e z _ _)
theorem state_keyCheck (l : List B32) : (e.state c z).keyCheck l = e.state c (z.keyCheck l) := state_slip ..
theorem state_setRun (i : ℕ) (r : Run F M) : (e.state c z).setRun i (e.run c r) = e.state c (z.setRun i r) := by
  simp [state, RState.setRun, List.map_set]
theorem state_get (i : ℕ) : (e.state c z).runs[i]? = (z.runs[i]?).map (e.run c) := List.getElem?_map
theorem state_own (n : B32) : (∃ r ∈ (e.state c z).runs, r.own = n) ↔ ∃ r ∈ z.runs, r.own = n := by
  simp only [state, List.mem_map, exists_exists_and_eq_and]; rfl
theorem find_map {β : Type} (f : β → β) (l : List β) (p : β → Bool) (hp : ∀ r, p (f r) = p r) :
    (l.map f).find? p = (l.find? p).map f := by rw [List.find?_map, show p ∘ f = p from funext hp]
theorem state_find (p : Run F M → Bool) (hp : ∀ r, p (e.run c r) = p r) :
    (e.state c z).runs.find? p = (z.runs.find? p).map (e.run c) := find_map _ _ p hp
theorem state_failRun (i : ℕ) (r : Run F M) : (e.state c z).failRun i (e.run c r) = e.state c (z.failRun i r) := by
  have h := state_setRun (c := c) e z i { r with st := { r.st with failed := true } }
  unfold RState.failRun
  by_cases hm : r.st.mine = []
  · rw [if_pos hm, if_pos (show (e.run c r).st.mine = [] from (mine_nil _ _).2 hm)]; exact h
  · rw [if_neg hm, if_neg (show ¬ (e.run c r).st.mine = [] from mt (mine_nil _ _).1 hm)]
    exact congrArg (RState.drop · r.party r.plan) h
theorem state_takes (p : Party) (plan : Plan) : (e.state c z).takes p plan ↔ z.takes p plan := by
  unfold RState.takes
  refine and_congr_right fun _ => forall₂_congr fun x _ => and_congr_left fun _ => ⟨fun ⟨g, h⟩ => ?_, fun ⟨g, h⟩ => ?_⟩
  · obtain ⟨⟨a, b, d, f, g'⟩, h₁, h₂⟩ := List.mem_map.1 h
    simp only [kept, Prod.mk.injEq] at h₂
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h₂
    exact ⟨g', h₁⟩
  · exact ⟨_, List.mem_map_of_mem (f := e.kept c) h⟩
theorem state_ready (rq : Request) (sd : Sid) : (e.state c z).ready c rq sd ↔ z.ready c rq sd := by
  simp only [RState.ready, state, List.mem_map, exists_exists_and_eq_and, ne_eq]
  refine and_congr_right fun _ => and_congr Iff.rfl (forall₂_congr fun i _ => exists_congr fun r => and_congr_right fun _ => ?_)
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (not_congr (mine_fins _ _)))))
  simp [run, Eraser.st]
theorem state_keepWith (r : Run F M) (sd : Sid) {g g' : Fin cap → Vec 5 (ZMod 8)}
    (h : ∀ k, (e.pick c r.plan.roles).g (g k) = g' k) :
    (e.state c z).keepWith (e.run c r) sd g' = e.state c (z.keepWith r sd g) := by
  simp only [state, RState.keepWith, List.map_append, List.map_map, Function.comp_def, kept, h]; rfl
theorem state_otherPart (r : Run F M) (sd : Sid) (P : Part F M)
    (h : ∀ r' ∈ z.runs, r'.sid = some sd → r'.plan = r.plan) :
    (e.state c z).otherPart (e.run c r) sd ((e.pick c r.plan.roles).part P) =
      (e.pick c r.plan.roles).part (z.otherPart r sd P) := by
  unfold RState.otherPart
  rw [show (e.run c r).me = r.me from rfl, state_find e z _ fun _ => rfl]
  rcases hf : z.runs.find? _ with _ | r'
  · rfl
  · have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only [Option.map_some, Option.bind_some, run, Eraser.st, h r' (List.mem_of_find?_eq_some hf) this.2]
    cases r'.st.part <;> rfl
/-- The roundings that a party kept of a plan's old nonces, after the erasure. -/
theorem state_gOf (hz : z.Good c) (p : Party) (plan : Plan)
    (ht : ∀ x ∈ plan.old, ∃ g, (p, x.1, x.2.val, plan.roles, g) ∈ z.kept) :
    (e.state c z).gOf p plan = fun j => (e.pick c plan.roles).g (z.gOf p plan j) := by
  funext j
  unfold RState.gOf
  rcases ho : plan.oldAt j with _ | x
  · exact (e.pick c plan.roles).g0.symm
  · have hx : x ∈ plan.old := by
      unfold Plan.oldAt at ho; split_ifs at ho; exact List.mem_of_getElem? ho
    dsimp only [state]
    rw [find_map (e.kept c) _ _ fun _ => rfl]
    rcases hf : z.kept.find? _ with _ | k
    · exact (e.pick c plan.roles).g0.symm
    · have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      obtain ⟨g, hg⟩ := ht x hx
      obtain ⟨rq, a₁, a₂, -⟩ := hz.kept k (List.mem_of_find?_eq_some hf)
      obtain ⟨rq', b₁, b₂, -⟩ := hz.kept _ hg
      obtain rfl : rq = rq' := hz.names.one _ a₁ _ b₁ this.2.1
      simp only [Option.map_some, Option.getD_some, kept, a₂]
      exact congrArg (fun x => (e.pick c x).g _) b₂.symm
theorem view_run (r : Run F M) :
    ((e.run c r).view.map fun v => if c.At v.plan.roles (roleOf (1 - v.me)) then v else v.hide) =
      r.view.map fun v => if c.At v.plan.roles (roleOf (1 - v.me)) then v else v.hide := by
  by_cases hb : BothHonest c r.plan.roles
  · have := both_other hb (1 - r.me)
    unfold Run.view
    simp only [run]
    rcases r.sid with _ | sd <;> rcases r.gs with _ | gs <;>
      simp [this, View.hide, Eraser.st, Function.comp_def, Eraser.shape]
  · rw [run_not e hb]
theorem seen_body (z' : RState F M) {rq : Request} {I I' : Inputs F M} (h : I.other = I'.other) (b : Body F) :
    z'.seen c rq I' ((e.pick c rq.plan.roles).body b) = z.seen c rq I b := by
  unfold RState.seen
  rw [← h]
  split_ifs with hc
  · rw [pick_not e fun hb => both_other hb _ hc]; rfl
  · exact Eraser.shape _ _
end Eraser

/-- The records of a batch read of the engine's state only the index and, if a party is corrupt, the runs' parts; and of the
seeds not the streams of the signers' proofs. -/
theorem ideal_frame (e : Eraser F M) {c : Corruption} (he : c.active → e.part = id) (A : Mat) (piece : Party → ModPair)
    {seed seed' : Piece → Sid → Seed F M} (hs : ∀ K, strip (seed K) = strip (seed' K)) (rq : Request) (sd : Sid)
    (z : RState F M) (p : Protocol.State M) :
    ideal c A piece seed rq sd z p = ideal c A piece seed' rq sd (e.state c z) p := by
  have h₁ (seed : Piece → Sid → Seed F M) (z : RState F M) :
      ideal c A piece (fun K => strip (seed K)) rq sd z p = ideal c A piece seed rq sd z p := rfl
  rw [← h₁ seed, ← h₁ seed', funext hs]
  by_cases hc : c.active
  · have h (i : Signer) : ((e.state c z).runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)).bind
        (·.st.part) = (z.runs.find? fun r => r.me = i ∧ r.sid = some sd ∧ r.party = rq.plan.roles (roleOf i)).bind (·.st.part) := by
      rw [e.state_find z _ fun _ => rfl]
      rcases z.runs.find? _ with _ | r
      · rfl
      · simp only [Option.map_some, Option.bind_some, Eraser.run, Eraser.st, Eraser.pick]
        split_ifs
        · rw [he hc]; simp
        · simp [Eraser.keepAll]
    unfold ideal
    simp only [h]
    rfl
  · have h (roles : Roles) : ¬ c.At roles 0 := fun h => hc h.1
    unfold ideal
    simp only [newBatch, newAttempt, h, if_false]
    rfl
end Nunatak.Engine.Honest
