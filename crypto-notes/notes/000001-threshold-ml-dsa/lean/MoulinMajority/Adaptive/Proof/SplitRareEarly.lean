import MoulinMajority.Adaptive.Proof.SplitRareLate
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandAll
/-! # The moves of the game when the coin moves -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {F D D' S : Finset (Party G)} {I : SessionId G} {key : KeyInfo} {ρ : ℕ} {e : Coin}
  {z : Stand G} {w : World G} {s : State G} {l : Ledger G}

theorem bind_congr_on {α β : Type} {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p.bind f = p.bind f' := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases x : a ∈ p.support
  · rw [h a x]
  · rw [PMF.mem_support_iff, not_not] at x; rw [x, zero_mul, zero_mul]
theorem bump_ids (w : World G) : (bumpW D I e w).tables.map (·.1) = w.tables.map (·.1) := by
  simp only [bumpW, List.map_map]; rfl
theorem bump_lookup (w : World G) (J : SessionId G) : ((bumpW D I e w).tables.lookup J).isSome = (w.tables.lookup J).isSome := by
  let _ : Bad := ⟨fun _ => False⟩
  rw [Bool.eq_iff_iff, Hand.lookup_isSome, Hand.lookup_isSome, bump_ids]
theorem draw_bump (hI : I ∈ w.tables.map (·.1)) (d : Transcript G) : (bumpW D I e w).draw d = (w.draw d).map (bumpW D I e) := by
  let _ : Bad := ⟨fun _ => False⟩
  unfold World.draw
  rcases d.sid with _ | J
  · exact (PMF.pure_map _ w).symm
  dsimp only
  rw [bump_lookup]
  split_ifs with h
  · exact (PMF.pure_map _ w).symm
  · have ne : J ≠ I := fun x => h ((Hand.lookup_isSome ..).2 (x ▸ hI))
    rw [PMF.map_comp]
    congr 1; funext T
    simp only [bumpW, comp, List.map_cons, if_neg ne]
theorem passed_bump (w : World G) (J : SessionId G) : passed (bumpW D I e w) J = bumpW D I e (passed w J) := by
  unfold passed
  show (if (w.committed.lookup J).isSome then _ else _) = _
  split_ifs <;> rfl

section
variable (H : Setting D I S key ρ)
include H
theorem Setting.receivers : I.1.receivers ≠ ∅ := by
  have := H.ok
  rw [H.task] at this ⊢
  exact this.2.2.2.2.2.ne_empty
theorem Setting.after (d : Transcript G) : d.afterCommit.sid = some I ↔ d.sid = some I := by
  unfold Transcript.afterCommit
  split_ifs with h
  · rfl
  refine ⟨fun x => ?_, fun x => absurd (by rw [session_task x, H.task]; rfl) h⟩
  have := (session_task x).trans H.task
  revert this h
  rcases d.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> simp [Task.afterCommit, Task.slots]
theorem history_bump {j : Party G} (hj : j ∉ S \ D) : (bump D I e z).history j = z.history j := by
  unfold Stand.history
  congr 1
  · simp only [bump, bumpW, List.filter_map, List.map_map]
    refine List.map_congr_left fun y _ => Prod.ext rfl (funext fun i => ?_)
    dsimp only [comp]
    split_ifs
    · simp only [Pi.add_apply, lift_zero H (.inl hj), lift_zero H (.inr hj), add_zero]
    · rfl
  · simp only [bump, bumpS, List.filter_map, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have p : a.party = j := of_decide_eq_true (List.mem_filter.1 ha).2
    simp only [comp, bumpRun, p, lump_zero H hj, ite_self, add_zero]
theorem without_bump {j : Party G} (hj : j ∉ S \ D) : (bump D I e z).without j = bump D I e (z.without j) := by
  let _ := Bad.of z.fallen
  have runs : ((bump D I e z).without j).w.runs = (z.without j).w.runs := List.map_congr_left fun a _ => by
    have : (fun i => if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some (((bumpW D I e z.w).own a).streams i) else a.own.1.named i) =
        fun i => if a.transcript.past ≠ [] ∧ (i = j ∨ a.party = j) then some ((z.w.own a).streams i) else a.own.1.named i := funext fun i => by
      split_ifs with h
      · rw [own_streams H (h.2.symm.imp (· ▸ hj) (· ▸ hj))]
      · rfl
    exact congrArg (fun n => ({ a with own := ({ a.own.1 with named := n }, a.own.2), wait := if a.party = j then none else a.wait } : PrepRun G)) this
  have late : ((bump D I e z).without j).s.runs = (bump D I e (z.without j)).s.runs := by
    simp only [Stand.without, bump, bumpS, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    by_cases h : a.party = j <;> simp [bumpRun, h]
  exact congr (congrArg₂ (fun r r' => Stand.mk _ { (bumpW D I e z.w) with runs := r } { z.s with runs := r' }) runs late) rfl
end
/-- The end of a reply, for steps whose message and outputs move as the coin does. -/
theorem landed_of (H : Setting D I S key ρ) {c} {b : PrepRun G} {k : PreCommit G (PrepResult G)} (ne : b.transcript.past ≠ [])
    (send : ∀ s k', k = .send s k' → s.body (@World.own (Bad.of z.fallen) G (bumpW D I e w) b) = s.body (@World.own (Bad.of z.fallen) G w b))
    (done : ∀ κ, k = .done κ → let o := @World.own (Bad.of z.fallen) G w b; let o' := @World.own (Bad.of z.fallen) G (bumpW D I e w) b
      κ.out b.party o' = κ.out b.party o + (if b.transcript.sid = some I then lump D I e b.party else 0) ∧
      padOver b.party b.transcript.task.parties o'.streams .online = padOver b.party b.transcript.task.parties o.streams .online) :
    landed g (bump D I e z) (bumpW D I e w) c b k = (landed g z w c b k).map fun y => (y.1, bump D I e y.2) := by
  let _ := Bad.of z.fallen
  cases k with
  | ask x _ => exact x.elim
  | fail => symm; exact PMF.pure_map ..
  | send s k' =>
    refine Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map ..).symm
    have := send s k' rfl
    show (Response.sent (s.body ((bumpW D I e w).own b)), ({ bump D I e z with w := (bumpW D I e w).flown c b s k' } : Stand G)) = _
    unfold World.flown
    rw [this]; rfl
  | done κ =>
    obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 ne)
    obtain ⟨h1, h2⟩ := done κ rfl
    unfold landed
    simp only [hJ, Option.elim]
    rw [PMF.map_comp]
    set w₁ : World G := { w with runs := w.runs.set c { b with result := some κ } }
    set y := (passed w₁ J).entryAt J { b with result := some κ } κ with hy
    have own (w : World G) : (passed w J).own { b with result := some κ } = w.own b := by
      unfold World.own; rw [passed_tables]
    have entry : (passed (bumpW D I e w₁) J).entryAt J { b with result := some κ } κ =
        { y with out := y.out + if y.transcript.sid = some I then lump D I e y.party else 0 } := by
      have cm : (passed (bumpW D I e w₁) J).committed = (passed w₁ J).committed := by rw [passed_bump]; rfl
      have sid : (y.transcript.sid = some I) = (b.transcript.sid = some I) := propext (H.after _)
      simp only [sid]
      simp only [hy, World.entryAt, cm, own]
      congr 1
      refine (congrArg₂ (fun u v => u + Pi.single .pad v + _) h1 h2).trans ?_
      rw [show w₁.own b = w.own b from rfl]
      abel
    show (wideLaw g ((passed (bumpW D I e w₁) J).entryAt J { b with result := some κ } κ)).map (fun u =>
      ((enterOf g ((passed (bumpW D I e w₁) J).entryAt J { b with result := some κ } κ) (bumpS D I e z.s) u).1,
        ({ z with w := passed (bumpW D I e w₁) J, s := (enterOf g ((passed (bumpW D I e w₁) J).entryAt J { b with result := some κ } κ)
          (bumpS D I e z.s) u).2 } : Stand G))) = _
    rw [entry, passed_bump]
    refine congrArg (fun f => PMF.map f (wideLaw g y)) (funext fun u => ?_)
    rw [enter_bump H]; rfl

section
variable (H : Setting D I S key ρ)
include H
/-- The end of a reply, once the streams of its session are drawn. -/
theorem landed_bump (hz : z.Tidy) (inside : z.fallen ∩ S ⊆ D) {c r p a k v} (ha : z.w.runs[c]? = some a)
    (hk : @World.hears (Bad.of z.fallen) G z.w c r (z.names c p) = some (.inr k))
    (_hw : w ∈ (z.w.draw ⟨a.transcript.task, r :: a.transcript.past⟩).support) (hI : I ∈ w.tables.map (·.1)) :
    landed g (bump D I e z) (bumpW D I e w) c (@heard (Bad.of z.fallen) G a r (z.names c p) v) k =
      (landed g z w c (@heard (Bad.of z.fallen) G a r (z.names c p) v) k).map fun y => (y.1, bump D I e y.2) := by
  let _ := Bad.of z.fallen
  set b := heard a r (z.names c p) v with hb
  by_cases sid : b.transcript.sid = some I
  swap
  · exact landed_of H (List.cons_ne_nil _ _) (fun s _ _ => by rw [own_other sid]) fun κ _ => by
      simp only [own_other sid, if_neg sid, add_zero, and_self]
  have task : a.transcript.task = I.1 := session_task (d := b.transcript) sid
  have new : a.transcript.task.receivers ≠ ∅ := task ▸ H.receivers
  have plain : a.transcript.task.slots = 0 := by rw [task, H.task]; rfl
  have clean : Clean z.fallen b := fun hp i hi => by
    show (if a.transcript.past.length = 0 then _ else a.own.1.named : Party G → Option (PairStreams × PairStreams)) i = none
    split_ifs
    · have : (z.names c p).named i = none := z.names_plain c p a ha new i (by rwa [corrupt_of])
      simp only [this, ite_self]
    · exact clean_of hz (List.mem_of_getElem? ha) (task.trans H.task) hp i hi
  obtain ⟨a', T⟩ := Fallen.takes_of_hears hz.tidy hk
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans T.get)
  have after := T.after
  refine landed_of H (List.cons_ne_nil _ _) (fun s k' hs => ?_) fun κ hs => ?_
  · obtain ⟨σ, h1, rfl⟩ := (member_fly plain).1 ⟨k', after.trans hs⟩
    generalize hγ : a.transcript.gots ++ [(r, r.list)] = γ at h1
    rcases γ with _ | ⟨_, _ | ⟨_, γ⟩⟩
    · simp at hγ
    · obtain rfl : Stage.deal = σ := Sum.inl.inj (Option.some.inj h1)
      show ({ deal := fun x => _ } : Message G) = { deal := fun x => _ }
      congr 1; funext x
      rw [task]
      exact own_entry H inside hI sid clean x
    · simp only [Plan.stage, if_neg new] at h1
      split_ifs at h1
      · obtain rfl := Sum.inl.inj (Option.some.inj h1); rfl
      · cases h1
  · have h1 := (member_done plain).1 (after.trans hs)
    have gots : a.transcript.gots ++ [(r, r.list)] = b.transcript.gots := by simp [hb, heard, Transcript.gots]
    rw [gots] at h1
    obtain rfl := (stage_kept (d := b.transcript) h1).2 new
    rw [if_pos sid]
    show (a.transcript.task.plan.handKept a.transcript.task).out _ _ = (a.transcript.task.plan.handKept a.transcript.task).out _ _ + _ ∧
      padOver _ a.transcript.task.parties _ _ = padOver _ a.transcript.task.parties _ _
    rw [task]
    exact ⟨own_out H inside hI sid clean, own_pad H inside hI sid clean⟩
theorem landed_closed {c a k} (h : ¬ Opened z.s I (S \ D)) : ∀ y ∈ (landed g z w c a k).support, ¬ Opened y.2.s I (S \ D) := by
  intro y hy
  cases k with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
  | done κ =>
    unfold landed at hy
    dsimp only at hy
    rcases hI : a.transcript.sid with _ | J <;> rw [hI] at hy
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact h
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact enter_closed H _ u h
end
section
variable (H : Setting D I S key ρ)
include H
/-- Each move but the opening and a fall of an old party outside D commutes with the move of the coin. -/
theorem plays_bump (sh : Shut g D I S z) (x : Act G) (fall : ∀ j ∈ S \ D, x = .fall j → ¬ z.May j)
    (no : ∀ c r p, x = .move (.online (.next c r p)) → ¬ Opening z.fallen D I S z.s c r p) :
    plays g (bump D I e z) x = (plays g z x).map fun y => (y.1, bump D I e y.2) := by
  let _ := Bad.of z.fallen
  obtain ⟨l, Fr, B⟩ := sh.good
  have one {β : Type} {y y' : β × Stand G} (h : y = (y'.1, bump D I e y'.2)) :
      PMF.pure y = (PMF.pure y').map fun y => (y.1, bump D I e y.2) := by rw [PMF.pure_map, h]
  match x with
  | .fall j =>
    refine one ?_
    show (if z.May j then _ else _) = _
    split_ifs with m
    · have hj : j ∉ S \ D := fun h => fall j h rfl m
      rw [history_bump H hj, without_bump H hj]
    · rfl
  | .move (.start j t) =>
    refine one ?_
    show (if Begins z j t then _ else _) = _
    split_ifs <;> rfl
  | .move .look => exact one rfl
  | .move (.abort c) =>
    refine one ?_
    have runs : (bump D I e z).w.runs[c]? = z.w.runs[c]? := rfl
    rw [runs]
    rcases z.w.runs[c]? with _ | a
    · rfl
    refine Prod.ext ?_ rfl
    dsimp only
    split_ifs with h
    · exact congrArg (fun o : PartyState G => Response.disclosed o.streams a.own.2) (own_other fun x => h.2.1 (by rw [session_task x, H.task]; rfl))
    · rfl
  | .move (.reply c r p) =>
    show (match z.w.runs[c]?, z.w.hears c r (z.names c p) with
      | some a, some (.inr k) => ((bumpW D I e z.w).draw ⟨a.transcript.task, r :: a.transcript.past⟩).bind fun w => (dithers a).bind fun v =>
          landed g (bump D I e z) w c (heard a r (z.names c p) v) k
      | some a, some (.inl x) => pure (x, stopped (bump D I e z) c a)
      | _, _ => pure (.quiet, bump D I e z)) = _
    unfold plays
    dsimp only
    rcases ha : z.w.runs[c]? with _ | a
    · exact one rfl
    rcases hk : z.w.hears c r (z.names c p) with _ | x | k
    · exact one rfl
    · exact one rfl
    dsimp only
    rw [draw_bump sh.drawn, PMF.bind_map, PMF.map_bind]
    refine bind_congr_on fun w hw => ?_
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun v => landed_bump H Fr.tidy sh.inside ha hk hw ?_)
    rcases draw_tables hw with rfl | ⟨J, T, -, -, rfl⟩
    exacts [sh.drawn, List.mem_cons_of_mem _ sh.drawn]
  | .move (.online (.ora _)) => exact one rfl
  | .move (.online .look) =>
    refine one (Prod.ext ?_ rfl)
    simp only [bump, bumpS, List.map_map]; rfl
  | .move (.online (.next c r p)) =>
    refine one ?_
    show ((nextOf g (bumpS D I e z.s) c r p).1, ({ bump D I e z with s := (nextOf g (bumpS D I e z.s) c r p).2 } : Stand G)) = _
    rw [next_bump H B.told (no c r p rfl)]; rfl
  | .move (.online (.sign c ts msg)) =>
    refine one ?_
    show ((openOf g (bumpS D I e z.s) c ts msg).1.1, ({ bump D I e z with
      s := (openOf g (bumpS D I e z.s) c ts msg).2, opened := z.opened ++ (openOf g (bumpS D I e z.s) c ts msg).1.2 } : Stand G)) = _
    rw [open_bump H B.told]; rfl
theorem plays_shut (sh : Shut g D I S z) (x : Act G) (fall : ∀ j ∈ S \ D, x = .fall j → ¬ z.May j)
    (no : ∀ c r p, x = .move (.online (.next c r p)) → ¬ Opening z.fallen D I S z.s c r p) :
    ∀ y ∈ (plays g z x).support, Shut g D I S y.2 := by
  intro y hy
  let _ := Bad.of z.fallen
  have went := went_of hy
  suffices h : y.2.fallen ∩ S ⊆ D ∧ ¬ Opened y.2.s I (S \ D) from
    ⟨sh.good.step H.fit went, (went.tables.map _).subset sh.drawn, h.1, h.2⟩
  obtain ⟨l, Fr, B⟩ := sh.good
  have same : z.fallen ∩ S ⊆ D ∧ ¬ Opened z.s I (S \ D) := ⟨sh.inside, sh.closed⟩
  have one {β : Type} {y y' : β × Stand G} (h : y ∈ (PMF.pure y').support) (w : y'.2.fallen ∩ S ⊆ D ∧ ¬ Opened y'.2.s I (S \ D)) :
      y.2.fallen ∩ S ⊆ D ∧ ¬ Opened y.2.s I (S \ D) := (PMF.mem_support_pure_iff ..).1 h ▸ w
  match x with
  | .fall j =>
    refine one hy ?_
    split_ifs with m
    · refine ⟨fun i hi => ?_, sh.closed⟩
      rw [Stand.fallen_without, mem_inter, mem_insert] at hi
      rcases hi with ⟨rfl | hi, hS⟩
      · exact not_not.1 fun hD => fall i (mem_sdiff.2 ⟨hS, hD⟩) rfl m
      · exact sh.inside (mem_inter.2 ⟨hi, hS⟩)
    · exact same
  | .move (.start j t) => refine one hy ?_; split_ifs <;> exact same
  | .move .look => exact one hy same
  | .move (.abort c) => refine one hy ?_; cases z.w.runs[c]? <;> exact same
  | .move (.reply c r p) =>
    unfold plays at hy
    dsimp only at hy
    split at hy
    · obtain ⟨w, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      obtain ⟨v, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      exact ⟨by rw [Stand.fallen, (landed_keeps hy).1]; exact sh.inside, landed_closed H sh.closed y hy⟩
    · exact one hy same
    · exact one hy same
  | .move (.online (.ora _)) => exact one hy same
  | .move (.online .look) => exact one hy same
  | .move (.online (.next c r p)) => exact one hy ⟨sh.inside, next_closed H B.told (no c r p rfl) sh.closed⟩
  | .move (.online (.sign c ts msg)) => exact one hy ⟨sh.inside, open_closed H B.told c ts msg sh.closed⟩
end
end MoulinMajority.Adaptive.Apart
