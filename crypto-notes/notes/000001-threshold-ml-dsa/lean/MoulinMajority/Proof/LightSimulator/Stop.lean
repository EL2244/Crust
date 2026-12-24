import MoulinMajority.Proof.LightSimulator.Main
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
open Quantum (Same)
open Common (lawWith_bind lawWith_map)
variable {G : Setup} {σ α β : Type} {g : (x : IdealSigner.Call) → σ → PMF (x.Reply × σ)} {Λ : PMF (Tabs G)} {w : World G}

theorem stop_law {c : ℕ} {z : State G} {y W} (e : (answer Task.plan (mode ∅) (.abort c) w).run z = pure ((y, W), z)) (s)
    (V : Response G → GameState G → σ → PMF β) : ((lawWith g (host (.abort c) (w, z)) s).bind fun r => V r.1.1 r.1.2 r.2) =
      (w.runs[c]?.elim (pure y) (disclose · y)).bind fun y => V y (W, z) s := by
  rw [host, MoulinMajority.host, e]
  exact (PMF.bind_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_bind ..))
theorem shown_keys {L : Tabs G} {a : PrepRun G} {I : SessionId G} (h : Fits w.tables L) (m : a.party ∈ partiesOf a.transcript.task) (e : a.transcript.sid = some I)
    (t : (w.tables.lookup I).isSome) (U : Table G) : ((retab w (put I a.party U L)).own a).streams = fun j =>
      if h : j ∉ partiesOf a.transcript.task ∧ j ∉ G.corrupt ∧ a.own.1.named j = none then row (partiesOf a.transcript.task) a.party U ⟨j, h.1⟩ else (w.own a).streams j := by
  funext j
  by_cases p : j ∈ partiesOf a.transcript.task
  · rw [dif_neg fun q => q.1 p]; exact (own_near (h.put U) m).keys j p
  obtain ⟨T, u⟩ := Option.isSome_iff_exists.1 ((h.some I).trans t)
  simp only [World.own, e, Option.bind_some, retab, put_lookup, u, if_true, Option.map_some, Option.getD_some, rid_task e]
  cases n : a.own.1.named j with
  | some v => rw [dif_neg fun q => nomatch q.2.2]; rfl
  | none =>
    by_cases c : j ∈ G.corrupt
    · rw [dif_neg fun q => q.2.1 c]; simp only [if_pos c]
    · rw [dif_pos ⟨p, c, rfl⟩, Option.getD_none, if_neg c]
      exact Prod.ext (if_pos (.inl ⟨rfl, p⟩)) (if_pos (.inr ⟨rfl, p⟩))
variable (hG : G.Ok) (i : Inv w) (f : Fair w Λ)
include i f in
theorem step_stop (c z s) {V V' : Response G → GameState G → σ → PMF β} (H : Joins V V') :
    (Λ.bind fun L => thenV g ((answer Task.plan (real G) (.abort c) (retab w L)).run z) s V) =
      (lawWith g (host (.abort c) (w, z)) s).bind fun r => V' r.1.1 r.1.2 r.2 := by
  have e₁ (L) : (retab w L).runs = w.runs := rfl
  have done (y W) : thenV g (pure ((y, W), z)) s V = V y (W, z) s := PMF.pure_bind ..
  cases ha : w.runs[c]? with
  | none =>
    have e (μ : Mode G (M G)) (L) : (answer Task.plan μ (.abort c) (retab w L)).run z = pure ((.quiet, retab w L), z) := by
      simp only [answer, e₁, ha]; rfl
    rw [stop_law (w := w) (e _ w.tables), ha]
    simp only [e, done]
    exact (H _ _ _ _ _ i f).trans (PMF.pure_bind Response.quiet fun y => V' y (w, z) s).symm
  | some a =>
    let W : World G := { w with runs := w.runs.set c { a with wait := none } }
    have ga := i c a ha
    have iW : Inv W := i.set rfl rfl ga.halt
    have aW : After w W := after_set rfl fun _ _ _ => rfl
    by_cases q : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
    · have e (μ : Mode G (M G)) (L) : (answer Task.plan μ (.abort c) (retab w L)).run z =
          pure ((.disclosed ((retab w L).own a).streams a.own.2, retab W L), z) := by
        simp only [answer, e₁, ha]; erw [if_pos q]; rfl
      obtain ⟨I, u⟩ : ∃ I, a.transcript.sid = some I := Option.isSome_iff_exists.1 (by simpa [Transcript.sid] using q.2.2.1)
      obtain ⟨n, t⟩ := ga.named I u
      have m : a.party ∈ partiesOf I.1 := rid_task u ▸ ga.seat
      have live : ¬ Dead w I a.party := fun ⟨c', b, x, y, v⟩ => by
        obtain rfl : c' = c := Sum.inl.inj (Option.some.inj (x.symm.trans n))
        obtain rfl : b = a := Option.some.inj (y.symm.trans ha)
        have := q.1; rw [v] at this; cases this
      have dead : Dead W I a.party := ⟨c, _, n, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl⟩
      rw [stop_law (w := w) (e _ w.tables), ha, Option.elim, disclose, PMF.bind_map, ← row_law ga.seat, PMF.bind_map]
      simp only [e, done]
      refine (congrArg (PMF.bind · _) (f.fresh I _ m live)).trans ?_
      rw [PMF.bind_bind]
      simp only [PMF.bind_map]
      refine Eq.trans (bind_congr_on fun L x => congrArg _ (funext fun U => ?_)) ((PMF.bind_comm ..).trans
        (congrArg _ (funext fun U => (PMF.bind_map ..).symm.trans (H _ W z s _ iW (f.shown (w' := W) rfl aW m dead U)))))
      simp only [comp, shown_keys (f.fits L x) ga.seat u t U]
      rfl
    · have e (μ : Mode G (M G)) (L) : (answer Task.plan μ (.abort c) (retab w L)).run z = pure ((.quiet, retab W L), z) := by
        simp only [answer, e₁, ha]; erw [if_neg q]; rfl
      rw [stop_law (w := w) (e _ w.tables), ha]
      simp only [e, done]
      exact (H _ _ _ _ _ iW (f.after rfl aW)).trans (PMF.pure_bind Response.quiet fun y => V' y (W, z) s).symm
include hG i f in
theorem step (x : Move G) (z s) {V V' : x.Reply → GameState G → σ → PMF β} (H : Joins V V') :
    (Λ.bind fun L => (lawWith g (MoulinMajority.host (real G) x (retab w L, z)) s).bind fun r => V r.1.1 r.1.2 r.2) =
      (lawWith g (host x (w, z)) s).bind fun r => V' r.1.1 r.1.2 r.2 := by
  simp only [host_law]
  cases x with
  | abort c => exact step_stop i f c z s H
  | reply c r p => exact (step_reply hG i f c r p z s H).trans (host_law _ _ _ _ _).symm
  | start j t => exact (step_start hG i f j t z s H).trans (host_law _ _ _ _ _).symm
  | look => exact (quiet H (fun _ _ => .refl _) (by exact ⟨i, f⟩) s).trans (host_law (μ := mode ∅) .look w z s V').symm
  | online x =>
    refine (quiet H (p' := (answer Task.plan (mode ∅) (.online x) w).run z) (fun L _ => .of_eq ?_)
      (leaves_then (fun _ _ => by exact ⟨i, f⟩) (leaves_any _)) s).trans (host_law (μ := mode ∅) (.online x) w z s V').symm
    simp only [answer, StateT.run_map, Functor.map_map]
    rfl
include hG in
theorem served (last : α → State G → OverIdeal β) (p : Prog (Move G) Move.Reply α) : Joins (α := Unit)
    (fun _ z s => lawWith g (p.serve (MoulinMajority.host (real G)) z >>= fun r => last r.1 r.2.2) s)
    fun _ z s => lawWith g (p.serve host z >>= fun r => last r.1 r.2.2) s := by
  intro _ w z s Λ i f
  induction p generalizing w z s Λ with
  | ret a => exact PMF.bind_const Λ (lawWith g (last a z) s)
  | draw q k ih => exact (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ih b w z s Λ i f))
  | ask x k ih =>
    have u (h : (x : Move G) → GameState G → OverIdeal (x.Reply × GameState G)) (z) :
        lawWith g ((Prog.ask x k).serve h z >>= fun r => last r.1 r.2.2) s =
          (lawWith g (h x z) s).bind fun r => lawWith g ((k r.1.1).serve h r.1.2 >>= fun r => last r.1 r.2.2) r.2 :=
      (congrArg (lawWith g · s) (LawfulMonad.bind_assoc (h x z) _ _)).trans (lawWith_bind ..)
    simp only [u]
    exact step hG i f x z s (V := fun y z s => lawWith g ((k y).serve (MoulinMajority.host (real G)) z >>= fun r => last r.1 r.2.2) s)
      (V' := fun y z s => lawWith g ((k y).serve host z >>= fun r => last r.1 r.2.2) s) fun y w z s Λ i f => ih y w z s Λ i f
include hG in
theorem boxed_same (last : α → State G → OverIdeal β) (p : Prog (Move G) Move.Reply α) :
    Same (p.serve host .init >>= fun r => last r.1 r.2.2) (p.serve (MoulinMajority.host (real G)) .init >>= fun r => last r.1 r.2.2) := by
  intro σ g s
  refine (served hG last p () (GameState.init : GameState G).1 _ s (pure []) nofun ⟨fun L m => ?_, fun I j _ _ => ?_⟩).symm.trans (PMF.pure_bind ..)
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨rfl, fun _ _ _ _ _ => rfl⟩
  · exact ((PMF.pure_bind ([] : Tabs G) fun L => (unif (Table G)).map (put I j · L)).trans (PMF.map_const (unif (Table G)) [])).symm
end MoulinMajority.LightSimulator
