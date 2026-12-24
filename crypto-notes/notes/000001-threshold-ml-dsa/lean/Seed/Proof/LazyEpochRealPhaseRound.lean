import Seed.Proof.LazyEpochRealPhase
/-! # Dealings, the replay and the round, with digests, KEM and tables read from cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.ER.Dg
open Classical Common Function Finset Seed.Phase Seed.Lz.Ph
variable {D F β : Type} [Field F] [Fintype F] {τ : Types} {cells : Cells D} {δ : D → Dig F τ} (hd : Hashed cells δ)
  {H : D → Tables F τ} (hH : Fed cells (fun d => (δ d).kem) H) (q : Plan F τ)
include hd hH
section Dealing
variable (fr : Frame F τ) (i : F) (s : τ.Bs)
theorem k_sharing : Knows cells (18 * wide F) fun d => sharing (withD q (δ d)) (H d) fr i s :=
  ((hd.run fr.name fr.joins).bind (f := fun r d => sharing (withK (named q r) (δ d).kem) (H d) fr i s)
    fun r => Ph.k_sharing hH (named q r) fr i s).mono (by have := sq (F := F); omega)
theorem k_parts : Knows cells (28 * wide F) fun d => parts (withD q (δ d)) (H d) fr i s :=
  ((hd.run fr.name fr.joins).bind (f := fun r d => parts (withK (named q r) (δ d).kem) (H d) fr i s)
    fun r => Ph.k_parts hH (named q r) fr i s).mono (by have := sq (F := F); omega)
theorem k_checked (a j sj y) : Knows cells 14 fun d => checked (withD q (δ d)) (H d) fr i a j sj y :=
  (hd.run fr.name fr.joins).bind (f := fun r d => checked (withK (named q r) (δ d).kem) (H d) fr i a j sj y)
    fun r => Ph.k_checked hH (named q r) fr i a j sj y
theorem k_dealing : Knows cells (54 * wide F) fun d => dealing (withD q (δ d)) (H d) fr i s := by
  have h1 : Knows cells (28 * wide F + 2 * wide F) fun d j => (δ d).part (parts (withD q (δ d)) (H d) fr i s j) :=
    (k_parts hd hH q fr i s).bind (f := fun y d j => (δ d).part (y j)) fun y => allF fun j => hd.part (y j)
  have h2 := h1.bind (b := 2 + 2 * 2) (f := fun y d => (y, fun κ => (H d).weigh ((δ d).run fr.name fr.joins) κ i y))
    fun y => ((hd.run fr.name fr.joins).bind (f := fun r d κ => (H d).weigh r κ i y)
      fun r => allB fun κ => hH.weigh r κ i y).map (y, ·)
  exact ((h2.pair (k_sharing hd hH q fr i s)).map fun y => ((y.1.1, fun κ x => if x ∈ nodes q fr κ i then
    (y.2 κ x).2 + q.check fr.active κ (y.1.2 κ) (y.2 κ x).1 else 0) : Dealing F τ)).mono
      (by have := sq (F := F); omega)
end Dealing

variable (e : Env F τ) (m : Member F τ)
theorem k_true (sd : F → Option τ.Bs) : Knows cells (114 * (wide F * wide F)) fun d =>
    (trueDeal (withD q (δ d)) (H d) m sd, trueShare (withD q (δ d)) (H d) m sd) := by
  let fr := frameOf q m
  have h := allFF (c := 100) (cells := cells) (g := fun d i => (sd i).map fun s =>
      (sharing (withD q (δ d)) (H d) fr i s,
      parts (withD q (δ d)) (H d) fr i s, dealing (withD q (δ d)) (H d) fr i s)) fun i => k_some _ fun s =>
    ((k_sharing hd hH q fr i s).pair ((k_parts hd hH q fr i s).pair (k_dealing hd hH q fr i s))).mono (by omega)
  refine ((h.bind (f := fun y d => (y, fun j i => (y i).bind fun a => (sd j).bind fun sj =>
      if i = j then some fun κ => (a.1 κ i).1 else (a.2.1 j).bind (checked (withD q (δ d)) (H d) fr i a.2.2 j sj)))
    fun y => (allFF (c := 14) fun j => allF fun i => ?_).map (y, ·)).of_fixes fun d d' h => ?_).mono (by omega)
  · rcases y i with _ | a
    · exact knows_const none
    rcases sd j with _ | sj
    · exact knows_const none
    refine knows_ite _ (knows_const _) ?_
    rcases a.2.1 j with _ | u
    exacts [knows_const none, k_checked hd hH q fr i a.2.2 j sj u]
  · simp only [Prod.mk.injEq] at h
    refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
    · have := congrArg (Option.map (·.2.2)) (congrFun h.1 i)
      rwa [Option.map_map, Option.map_map] at this
    · have := congrFun (congrFun h.2 j) i
      dsimp only
      unfold trueShare
      cases hs : sd i with
      | none => rfl
      | some s =>
        rw [hs] at this
        exact this
theorem k_replay (sd : F → Option τ.Bs) (two : Finset F) :
    Knows cells (130 * (wide F * wide F)) fun d => replay (withD q (δ d)) (H d) m sd two := by
  have := sq (F := F)
  have h0 := allF (c := 2) (cells := cells) (g := fun d j => (sd j).map fun s =>
      (Body.join (keyPair (withD q (δ d)) (H d) (nameOf (withD q (δ d)) m) j s).1 : Body F τ)) fun j =>
    k_some _ fun s => (hH.pair (nameOf q m) j s).map fun p => Body.join p.1
  have h1 := (k_true hd hH q m sd).bind (b := (2 + 2 * wide F) + (6 * wide F + (2 * (wide F * wide F) + 2)))
    (f := fun y d => (y, (runOf (withD q (δ d)) m, fun i => (y.1 i).map ((δ d).id (runOf (withD q (δ d)) m) i)),
      let sl := fun j r => (δ d).slice (slices (active q m) (maskedOf q (active q m) (y.2 j)) r)
      (recorded (withD q (δ d)) m, sl, (δ d).read (recorded (withD q (δ d)) m) fun j =>
        if j ∈ active q m then some (sl j) else none))) fun y =>
    (((k_runOf hd q m).bind (f := fun r d => (r, fun i => (y.1 i).map ((δ d).id r i))) fun r =>
      (allF fun i => k_some (y.1 i) fun a => hd.id r i a).map (r, ·)).pair
      ((k_recorded hd q m).bind (f := fun c d =>
        let sl := fun j r => (δ d).slice (slices (active q m) (maskedOf q (active q m) (y.2 j)) r)
        (c, sl, (δ d).read c fun j => if j ∈ active q m then some (sl j) else none)) fun c =>
        (allFF (c := 2) fun j => allF fun r => hd.slice (slices (active q m) (maskedOf q (active q m) (y.2 j)) r)).bind
          (f := fun sl d => (c, sl, (δ d).read c fun j => if j ∈ active q m then some (sl j) else none))
          fun sl => (hd.read c _).map (c, sl, ·))).map (y, ·)
  refine ((h0.pair h1).of_fixes fun d d' h => ?_).mono (by omega)
  simp only [Prod.mk.injEq] at h
  obtain ⟨e0, ⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6, e7⟩ := h
  have e4 : trueId (withD q (δ d)) (H d) m sd = trueId (withD q (δ d')) (H d') m sd := e4
  have e7 : trueRead (withD q (δ d)) (H d) m sd = trueRead (withD q (δ d')) (H d') m sd := e7
  have e6 : (fun j => some (Body.spread fun r => (withD q (δ d)).slice (trueSlices (withD q (δ d)) (H d) m sd j r))) =
      fun j => some (Body.spread fun r => (withD q (δ d')).slice (trueSlices (withD q (δ d')) (H d') m sd j r)) :=
    funext fun j => congrArg (fun y => some (Body.spread y)) (congrFun e6 j)
  have e8 : trueSlices (withD q (δ d)) (H d) m sd = trueSlices (withD q (δ d')) (H d') m sd := by
    unfold trueSlices
    rw [e2]
    rfl
  unfold replay statements results
  rw [e6, e0, e1, e2, e3, e4, e5, e7, e8]
  rfl

variable (x : Step → F → Option (Got F τ))
theorem k_deal : Knows cells (86 * wide F) fun d => deal (withD q (δ d)) (H d) e m x := by
  let m' := { m with joins := some (joinsIn q m x) }
  refine (((hH.pair (nameOf q m) e.me (seedOf q e m)).pair
    ((k_runOf hd q m').pair ((k_dealing hd hH q (frameOf q m') e.me (seedOf q e m')).pair
      (k_parts hd hH q (frameOf q m') e.me (seedOf q e m'))))).of_fixes fun d d' h => ?_).mono
    (by have := sq (F := F); omega)
  exact congrArg (fun y : (τ.EK × τ.DK) × τ.Run × Dealing F τ × (F → Option (Part F τ)) =>
    if ∃ j ∈ active q m, joinsIn q m x j = none then void q m else if joinsIn q m x e.me ≠ some y.1.1 then pause m
    else (some ({ m' with last := some .deal }, some (.run y.2.1, .deal y.2.2.1, y.2.2.2, fun _ => none)) : Out F τ)) h
theorem k_state : Knows cells (22 * (wide F * wide F)) fun d => state (withD q (δ d)) (H d) e m x := by
  have := sq (F := F)
  have h : Knows cells (18 * (wide F * wide F)) fun d => receive (withD q (δ d)) (H d) e m x := allFF fun i => by
    unfold receive
    refine knows_ite (i ∉ active q m) (knows_const _) ?_
    split
    · rename_i a y _ _
      refine knows_ite _ ((k_sharing hd hH q (frameOf q m) i (seedOf q e m)).map fun s =>
        some (a, some fun κ => (s κ i).1, true)) ?_
      have : Knows cells 14 fun d => y.bind (checked (withD q (δ d)) (H d) (frameOf q m) i a e.me (seedOf q e m)) := by
        cases y with
        | none => exact knows_const none
        | some u => exact k_checked hd hH q (frameOf q m) i a e.me (seedOf q e m) u
      exact Knows.mono (a := 2 + 14) (((hd.part y).pair this).map fun u =>
        if u.1 = a.1 e.me then some (a, u.2, true) else some (a, none, false)) (by omega)
    · exact knows_const _
  refine Knows.mono (a := 18 * (wide F * wide F) + (2 + 2 * wide F)) (h.bind (f := fun y d =>
    (some ({ m with held := fun i => (y i).map (·.1), shares := fun i => (y i).bind (·.2.1), last := some .state },
      some (.run (runOf (withD q (δ d)) m), .state fun i => (y i).bind fun r =>
        if r.2.2 then some (r.2.1.isSome, (δ d).id (runOf (withD q (δ d)) m) i r.1) else none, fun _ => none,
        fun _ => none)) : Out F τ)) fun y => (k_runOf hd q m).bind (f := fun r d =>
    (some ({ m with held := fun i => (y i).map (·.1), shares := fun i => (y i).bind (·.2.1), last := some .state },
      some (.run r, .state fun i => (y i).bind fun u => if u.2.2 then some (u.2.1.isSome, (δ d).id r i u.1) else none,
        fun _ => none, fun _ => none)) : Out F τ)) fun r => (allF (c := 2) (g := fun d i => (y i).bind fun u =>
          if u.2.2 then some (u.2.1.isSome, (δ d).id r i u.1) else none) fun i => ?_).map fun s =>
    (some ({ m with held := fun i => (y i).map (·.1), shares := fun i => (y i).bind (·.2.1), last := some .state },
      some (.run r, .state s, fun _ => none, fun _ => none)) : Out F τ)) (by omega)
  rcases y i with _ | u
  · exact knows_const none
  · exact knows_ite _ ((hd.id r i u.1).map fun a => some (u.2.1.isSome, a)) (knows_const none)
theorem k_blame (x : Inbox F τ) : Knows cells (138 * (wide F * wide F)) fun d => blame (withD q (δ d)) (H d) m x := by
  have := sq (F := F)
  let sd := seedsIn q m (view q m x).1
  let two := {j ∈ active q m | ∃ a ∈ (view q m x).1 .reveal j, ∃ b ∈ (view q m x).2 .reveal j, a.1 ≠ b}
  exact Knows.mono (a := 8 * wide F + 130 * (wide F * wide F)) ((k_catchUp hd q m x).bind (f := fun n d =>
    let y := replay (withD q (δ d)) (H d) n sd two
    if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause n else
      some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) },
        none)) fun n =>
    (k_replay hd hH q n sd two).map fun y => if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause n else
      some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) },
        none)) (by omega)
/-- A round once the contexts c are known. -/
def roundBy (q q₀ : Plan F τ) (H : Tables F τ) (x : Inbox F τ) (s : Step) (c : Step → Ctx τ) : Out F τ :=
  let y : Step → F → Option (Got F τ) := fun s => (under x (c s)).1 s
  let m := if s.noted then note q₀ m x (c s) s else m
  if ¬ q₀.timely ∧ s.early ∧ Lacking q e m y s then follow q e m y else match s with
    | .join => deal q H e m y | .deal => state q H e m y | .state => spread q m y | .spread => gather q e m y
    | .gather => decide q e m y | .decide => follow q e m y | .reveal => blame q H m x
    | .digits => spreadKeys q e m y | .spreadKeys => gatherKeys q e m y | .gatherKeys => «show» q m y
    | .show => none
theorem k_round (x : Inbox F τ) :
    Knows cells (166 * (wide F * wide F)) fun d => Phase.round (withD q (δ d)) (H d) e m x := by
  have := sq (F := F)
  unfold Phase.round
  split
  · exact ((hH.pair (nameOf q m) e.me (seedOf q e m)).map fun p =>
      if m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f ∧ e.me ∈ active q m then post q m .join (.join p.1) else none).mono (by omega)
  rename_i s _
  have k : ∀ c, Knows cells (4 * wide F + (8 * wide F + 138 * (wide F * wide F)))
      fun d => roundBy e m (withD q (δ d)) q (H d) x s c := fun c => by
    unfold roundBy
    dsimp only
    generalize (if s.noted then note q m x (c s) s else m) = n
    generalize (fun s => (under x (c s)).1 s) = y
    have go : ∀ g : D → Out F τ, Knows cells (138 * (wide F * wide F)) g →
        Knows cells (4 * wide F + (8 * wide F + 138 * (wide F * wide F))) fun d => if ¬ q.timely ∧ s.early ∧
          Lacking (withD q (δ d)) e n y s then follow (withD q (δ d)) e n y else g d := fun g hg =>
      ((k_lacking hd q n e y s).pair ((k_follow hd q n e y).pair hg)).map fun u =>
        if ¬ q.timely ∧ s.early ∧ u.1 then u.2.1 else u.2.2
    refine go _ ?_
    cases s with
    | join => exact (k_deal hd hH q e n y).mono (by omega)
    | deal => exact (k_state hd hH q e n y).mono (by omega)
    | state => exact (k_spread hd q n y).mono (by omega)
    | spread => exact (k_gather hd q n e y).mono (by omega)
    | gather => exact (k_decide hd q n e y).mono (by omega)
    | decide => exact (k_follow hd q n e y).mono (by omega)
    | reveal => exact k_blame hd hH q n x
    | digits => exact (k_spreadKeys hd q n e y).mono (by omega)
    | spreadKeys => exact (k_gatherKeys hd q n e y).mono (by omega)
    | gatherKeys => exact knows_const («show» q n y)
    | «show» => exact knows_const none
  refine (((k_contexts hd q m).bind k).of_fixes fun d d' h => ?_).mono (by omega)
  cases s <;> exact h
end Seed.Lz.ER.Dg
