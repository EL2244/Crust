import MoulinHelped.Proof.KeyConsistency.StepLateRecs
import MoulinHelped.Proof.KeyConsistency.StepLateRecsBase
open MoulinMajority
noncomputable section
namespace MoulinHelped.Key
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles}

def shiftE (e : Party G → OutputShares) (C : Crowd G) : Crowd G := { C with E := fun j => C.E j + e j }
theorem shiftE_zero (C : Crowd G) : shiftE 0 C = C := by simp [shiftE]

theorem plant_passed (z : Upst G) (n : ℕ → Omega) (no : ℕ) :
    (z.plant n).1.committed[no]? = (z.1.committed[no]?).map fun y => (y.1, y.2 + z.shift n no) := by
  simp only [Upst.plant, List.getElem?_map, List.getElem?_zipIdx]
  cases z.1.committed[no]? <;> simp
theorem shift_cases (z : Upst G) (n : ℕ → Omega) (no : ℕ) : z.shift n no = 0 ∨
    ∃ I v ρ, z.1.committed[no]? = some (I, v) ∧ I.1 = .keygen ρ ∧ z.Pending no ∧
      z.shift n no = fun j => Pi.single .seedCoin (vanishing ρ j • ofP (nth (n (z.keyNo no)))) := by
  unfold Upst.shift
  rcases h : z.1.committed[no]? with _ | ⟨I, v⟩
  · left; rfl
  · rcases hI : I.1 with ρ | _ | _
    · by_cases hp : z.Pending no
      · right; refine ⟨I, v, ρ, rfl, hI, hp, ?_⟩; funext j; simp [hI, hp]
      · left; funext j; simp [hI, hp]
    all_goals (left; funext j; simp [hI])

theorem plant_crowds {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) (n : ℕ → Omega) :
    (z.plant n).1.crowds ds = (z.1.crowds ds).mapIdx fun no C => shiftE (z.shift n no) C := by
  have hfst : (z.plant n).1.committed.map (·.1) = z.1.committed.map (·.1) := by
    simp only [Upst.plant, List.map_map]
    exact List.ext_getElem? fun k => by simp [List.getElem?_zipIdx]; cases z.1.committed[k]? <;> rfl
  have key : ∀ (L L' : List (SessionId G × (Party G → OutputShares))), L.map (·.1) = L'.map (·.1) → ∀ (p : SessionId G → Bool),
      L.countP (fun x => p x.1) = L'.countP (fun x => p x.1) := fun L L' h p => by
    have e1 := List.countP_map (p := p) (f := fun x : SessionId G × (Party G → OutputShares) => x.1) (l := L)
    have e2 := List.countP_map (p := p) (f := fun x : SessionId G × (Party G → OutputShares) => x.1) (l := L')
    rw [h] at e1
    exact e1.symm.trans e2
  have hof : ∀ no, (z.plant n).1.of no = z.1.of no := fun no => by
    simp only [World.of]
    exact key _ _ (by rw [List.map_take, List.map_take, hfst]) fun I => match I.1 with | .keygen _ => true | _ => false
  refine List.ext_getElem? fun no => ?_
  simp only [World.crowds, List.getElem?_mapIdx]
  rcases hD : ds[no]? with _ | D
  · rfl
  obtain ⟨y, hy, hyr, -⟩ := forall₂_getElem? hw.owes hD
  simp only [Option.map_some, Option.some.injEq, shiftE, hof, plant_passed, hy, Option.map_some, Option.elim]
  congr 1
  funext j
  rcases shift_cases z n no with h0 | ⟨I, v, ρ, hp, hI, -, -⟩
  · simp [h0]
  · rw [hy, Option.some.injEq] at hp
    subst hp
    have ht : D.base.afterCommit.task = .keygen ρ := by rw [Transcript.after_of_rid hyr hI, ← rid_fst hyr, hI]
    simp only [ht, fill, Pi.add_apply, add_assoc]

def plantRun (z : Upst G) (n : ℕ → Omega) (a : OnlineRun G) : OnlineRun G :=
  { a with own := (a.own.1, a.own.2 + z.shift n a.own.1 a.party) }
theorem plant_runs (z : Upst G) (n : ℕ → Omega) : (z.plant n).2.1.runs = z.2.1.runs.map (plantRun z n) := rfl
theorem plantRun_zero {z : Upst G} {n : ℕ → Omega} {a : OnlineRun G} (h : z.shift n a.own.1 = 0) : plantRun z n a = a := by
  simp [plantRun, h]

theorem body24 {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G} (h0 : C.at d = 0) {f : Outgoing G OutputShares}
    {k : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)} (h : (C.flow g i d).head g = .send f k) (o : OutputShares) (x : Vals) :
    f.body (o + Pi.single .seedCoin x) = f.body o := by
  simp only [Crowd.flow, ht, h0, map_eq_bind, PartySteps.bind_eq, keygenFinish, exchange, PartySteps.bind, PartySteps.head] at h
  obtain ⟨rfl, -⟩ := h
  have hm : movedValues (o + Pi.single Output.seedCoin x) = movedValues o := by
    funext k; simp [movedValues, cat]
  have hc : tagRelations (o + Pi.single Output.seedCoin x) = tagRelations o := by simp [tagRelations, keyWithMasks, triples]
  simp [hm, hc]

theorem keygenFlow {C : Crowd G} {ρ : ℕ} (ht : C.t = .keygen ρ) (e : Party G → OutputShares) {i : Party G} {d : Transcript G} (h0 : C.at d = 0) :
    (shiftE e C).flow g i d = C.flow g i d := by
  have ht' : (shiftE e C).t = .keygen ρ := ht
  have h0' : (shiftE e C).at d = 0 := h0
  simp only [Crowd.flow, ht, ht', h0, h0']
  rfl

theorem pending_no_tag {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {no : ℕ} {C : Crowd G}
    (hC : (z.1.crowds ds)[no]? = some C) (hp : z.Pending no) {ρ : ℕ} (ht : C.t = .keygen ρ) :
    ∀ τ ∈ z.2.1.tags, ¬ C.Under τ.2.1 := by
  intro τ hτ hu
  obtain ⟨-, -, hbl, I, v, hpI, hb⟩ := crowd_at hw hC
  have hnone := hp I v hpI
  simp only [State.firstTag, Option.map_eq_none_iff, List.find?_eq_none] at hnone
  exact hnone τ (List.mem_reverse.2 hτ) (by simpa [under_rid hbl hu] using hb (.inl ⟨ρ, ht⟩))
theorem pending_at {z : Upst G} {ds : List (Due G)} (hw : Well z.1 g z.2.1 ds) {no : ℕ} {C : Crowd G}
    (hC : (z.1.crowds ds)[no]? = some C) (hp : z.Pending no) {ρ : ℕ} (ht : C.t = .keygen ρ) {i : Party G} {d : Transcript G}
    (hR : z.2.1.Reached C i d) (h2 : 2 ≤ C.at d) : False := by
  have hi : i ∈ C.echo 1 \ G.corrupt := by
    have := hR.seat; rw [ht] at this; simpa [Crowd.echo, ht, Task.parties, Task.receivers] using this
  obtain ⟨τ, hτ, -, hτ2⟩ := hR.vouched 1 (by omega) i hi
  refine pending_no_tag hw hC hp ht τ hτ ?_
  rw [hτ2]
  have hu := hR.under
  refine ⟨by rw [Transcript.upto_size]; simp only [Crowd.at] at h2; omega, ?_⟩
  rw [Transcript.upto_upto _ (by omega)]; exact hu.2

end MoulinHelped.Key
