import MoulinHelped.Proof.LightSimulator.Law
import MoulinHelped.Proof.LightSimulator.Reads
open MoulinHelped.Sim
noncomputable section
namespace MoulinHelped.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Quantum (Same)
variable {G : Setup} {α β : Type}

abbrev Tabs (G : Setup) := List (SessionId G × Table G)
def retab (w : World G) (L : Tabs G) : World G := { w with tables := L }
def tab (L : Tabs G) (I : SessionId G) : Table G := (L.lookup I).getD 0
structure Fits (K L : Tabs G) : Prop where
  keys : L.map (·.1) = K.map (·.1)
  same : ∀ I : SessionId G, ∀ i ∈ partiesOf I.1, ∀ j ∈ partiesOf I.1, tab L I i j = tab K I i j
theorem some_iff (L : Tabs G) (I : SessionId G) : (L.lookup I).isSome ↔ I ∈ L.map (·.1) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    obtain ⟨J, T⟩ := e
    by_cases h : I = J
    · subst h; simp
    · rw [List.lookup_cons, show (I == J) = false from by simpa using h, List.map_cons, List.mem_cons, ← ih]; simp [h]
theorem Fits.some {K L : Tabs G} (h : Fits K L) (I : SessionId G) : (L.lookup I).isSome = (K.lookup I).isSome := by
  rw [Bool.eq_iff_iff, some_iff, some_iff, h.keys]
theorem rid_task {d : Transcript G} {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
variable {w : World G} {L : Tabs G} {a : PrepRun G} {κ : PrepResult G}
theorem own_near (h : Fits w.tables L) (m : a.party ∈ partiesOf a.transcript.task) : Near a.transcript.task ((retab w L).own a) (w.own a) := by
  refine ⟨fun j hj => ?_, rfl, rfl⟩
  simp only [World.own]
  cases e : a.transcript.sid with
  | none => rfl
  | some I =>
    have u := h.same I
    rw [rid_task e] at u
    exact congrArg (Option.getD _) (if_congr Iff.rfl rfl (Prod.ext (u _ m _ hj) (u _ hj _ m)))
def Seated (w : World G) : Prop := ∀ b ∈ w.runs, b.party ∈ partiesOf b.transcript.task
theorem mate_near (h : Fits w.tables L) (s : Seated w) {j b} (e : w.peerRun a.transcript j = some b) :
    Near a.transcript.task ((retab w L).own b) (w.own b) := by
  have p := List.find?_some e
  simp only [decide_eq_true_eq] at p
  obtain ⟨I, u⟩ := Option.isSome_iff_exists.1 p.2.1
  rw [← rid_task (p.2.2 ▸ u : a.transcript.sid = some I), rid_task u]
  exact own_near h (s b (List.mem_of_find?_eq_some e))
theorem totals_eq (h : Fits w.tables L) (s : Seated w) (o : Outs a.transcript.task κ) : (retab w L).secrets a κ = w.secrets a κ := by
  have (j : Party G) : (((retab w L).peerRun a.transcript j).elim 0 fun b => κ.out j ((retab w L).own b)) = (w.peerRun a.transcript j).elim 0 fun b => κ.out j (w.own b) := by
    show (w.peerRun a.transcript j).elim 0 _ = _
    cases e : w.peerRun a.transcript j with
    | none => rfl
    | some b => exact o j _ _ (mate_near h s e)
  funext x; simp only [World.secrets, this]
theorem moved_eq (hG : G.Ok) (ht : a.transcript.task.Ok) (h : Fits w.tables L) (s : Seated w) (o : Outs a.transcript.task κ) (i π u) :
    commitWith (retab w L) a κ i π u = commitWith w a κ i (pick (Both (partiesOf a.transcript.task)) π 0) u := by
  have n : Near a.transcript.task (((retab w L).peerRun a.transcript i).elim ⟨0, 0, 0⟩ (retab w L).own) ((w.peerRun a.transcript i).elim ⟨0, 0, 0⟩ w.own) := by
    show Near _ ((w.peerRun a.transcript i).elim _ _) _
    cases e : w.peerRun a.transcript i with
    | none => exact ⟨fun _ _ => rfl, rfl, rfl⟩
    | some b => exact mate_near h s e
  have pad (j : Party G) : padOver j (a.transcript.task.padSet j \ G.corrupt) (fun i => (pick (Both (partiesOf a.transcript.task)) π 0 j i, pick (Both (partiesOf a.transcript.task)) π 0 i j)) .online =
      padOver j (a.transcript.task.padSet j \ G.corrupt) (fun i => (π j i, π i j)) .online := by
    unfold padOver; split_ifs with m
    · refine sum_congr rfl fun i hi => ?_
      have p := side_sub _ j (mem_sdiff.1 m).1; have p' := side_sub _ j (mem_sdiff.1 (mem_of_mem_erase hi)).1
      simp only [pick, if_pos (show Both (partiesOf a.transcript.task) j i from ⟨p, p'⟩), if_pos (show Both (partiesOf a.transcript.task) i j from ⟨p', p⟩)]
    · rfl
  have e₁ : (retab w L).committed = w.committed := rfl
  have e₂ : (retab w L).otherDithers = w.otherDithers := rfl
  have e₃ : (retab w L).Doomed = w.Doomed := rfl
  unfold commitWith
  dsimp only
  rw [totals_eq h s o, share_eq hG ht n, y_eq hG ht n, e₁, e₂, e₃]
  simp only [pad]
theorem first_eq (w : World G) (a κ) : Sim.firstCommit w a κ = (a.transcript.task.holders \ G.corrupt).min.elim (pure 0) fun h =>
    sample (unif (Table G × (Fin 3 → Fin 5912 → MoulinMajority.Twin))) >>= fun x => commitWith w a κ h x.1 x.2 := by
  unfold Sim.firstCommit
  dsimp only
  split
  · next h e => rw [e]; rfl
  · next e =>
    cases u : (a.transcript.task.holders \ G.corrupt).min with
    | top => rfl
    | coe h => exact (e h u).elim
theorem law_sample {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : PMF α) (f : α → Prog Q R β) (s) :
    lawWith h (sample p >>= f) s = p.bind fun b => lawWith h (f b) s := rfl
theorem first_same (hG : G.Ok) (ht : a.transcript.task.Ok) (h : Fits w.tables L) (s : Seated w) (o : Outs a.transcript.task κ) :
    Same (Sim.firstCommit (retab w L) a κ) (firstCommit w a κ) := by
  rw [first_eq, firstCommit]
  cases (a.transcript.task.holders \ G.corrupt).min with
  | top => exact .refl _
  | coe i =>
    intro σ g z
    show lawWith g (sample _ >>= _) z = lawWith g (sample _ >>= _) z
    rw [law_sample, law_sample, unif_pair, pairs_eq, PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun π => ?_)
    rw [PMF.bind_map, comp, law_sample]
    exact congrArg _ (funext fun u => congrArg (lawWith g · z) (moved_eq hG ht h s o i π u))
end MoulinHelped.LightSimulator
