import MoulinHelped.Adaptive.Proof.LinkLiftMove
/-! # The family on the game's side under all moves but first commits -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Tags (lift pure_eq)
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {q : Passed' G} {h h' : Held G} {Φ : Fam G} {u : Noise G}
  {a : OnlineRun G} {wide : Bool → X Vals} {pad : Pad G} {c : ℕ} {l : List (OnlineRun G)} {e e' : Entry G}

/-! ## Shadows -/
/-- After the runs l come runs of corrupt parties alone. -/
def Tail (l x : List (OnlineRun G)) : Prop := ∃ y, x = l ++ y ∧ ∀ b ∈ y, b.party ∈ G.corrupt
theorem Tail.set {x} (t : Tail l x) (hc : l.length ≤ c) (ha : a.party ∈ G.corrupt) : Tail l (x.set c a) := by
  obtain ⟨y, rfl, hy⟩ := t
  exact ⟨_, List.set_append_right _ _ hc, fun b hb => (List.mem_or_eq_of_mem_set hb).elim (hy b) (· ▸ ha)⟩
theorem Tail.add {x} (t : Tail l x) (ha : a.party ∈ G.corrupt) : Tail l (x ++ [a]) := by
  obtain ⟨y, rfl, hy⟩ := t
  exact ⟨_, List.append_assoc .., fun b hb => (List.mem_append.1 hb).elim (hy b) fun e => List.mem_singleton.1 e ▸ ha⟩
theorem Tail.base : Tail l l := ⟨[], (List.append_nil l).symm, nofun⟩
theorem Tail.ends {P} (t : Tail l s.runs) (hc : l.length ≤ c) (h : s.runs[c]? = some a) (ha : a.party ∈ G.corrupt) : Tail l (s.ends g c a P).2.runs := by
  have r := called_runs g s a P
  unfold State.ends; dsimp only; split
  · exact (r ▸ t :).set hc ha
  · show Tail l (List.modify _ _ _)
    rw [r, List.modify_eq_set_getElem?, h]; exact t.set hc ha
  · exact r ▸ t
theorem tail_next {r o} (ha : a.party ∈ G.corrupt) : ∀ y ∈ (fixed g (State.answer (plainHooks wide pad) (.next s.runs.length r o) (s.add a))).support,
    Tail s.runs y.2.runs := fun y hy => by
  have t : Tail s.runs (s.add a).runs := Tail.base.add ha
  rw [Tags.fixed_next, PMF.mem_support_pure_iff, Tags.nextOf, add_get] at hy
  subst hy
  dsimp only
  split
  exacts [t, t.set le_rfl ha, Tail.ends (t.set le_rfl ha) le_rfl (put_get (add_get ..) _) ha]
theorem tail_sign {ts msg} (ha : a.party ∈ G.corrupt) : ∀ y ∈ (fixed g (State.answer (plainHooks wide pad) (.sign s.runs.length ts msg) (s.add a))).support,
    Tail s.runs y.2.runs := fun y hy => by
  have t : Tail s.runs (s.add a).runs := Tail.base.add ha
  rw [answer_wave, add_get] at hy
  dsimp only at hy
  split at hy
  · split_ifs at hy
    · rw [fixed_settle g wide _ _ (waved_get ..), PMF.mem_support_pure_iff] at hy
      subst hy
      exact Tail.ends (Tail.add (a := a.wave ts msg) (t.set (a := a.left _ ts) le_rfl ha) ha) (by simp [State.add]) (waved_get ..) ha
    · exact (PMF.mem_support_pure_iff ..).1 hy ▸ t
  · exact (PMF.mem_support_pure_iff ..).1 hy ▸ t
theorem tail_enter (ha : e.party ∈ G.corrupt) : ∀ y ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, Tail s.runs y.2.runs := fun y hy => by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨x, -, hy⟩ := hy
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hy
  subst hy
  exact Tail.ends (Tail.base.add ha) le_rfl (add_get ..) ha
/-- The move x acts on each member as on the state, and the family stays. -/
def Lifted (g : Oracles) (w : World G) (ds : List (Due G)) (Φ : Fam G) {β : Type} (x : X (β × Held G)) (y : Noise G → X (β × Held G)) : Prop :=
  (∀ u, fixed g (y u) = (fixed g x).map fun r => (r.1, Fam.held w Φ u r.2)) ∧ ∀ r ∈ (fixed g x).support, Members g w ds Φ r.2
theorem lifted_pure (M : Members g w ds Φ h) {β : Type} (r : β) : Lifted g w ds Φ (pure (r, h)) fun u => pure (r, Fam.held w Φ u h) :=
  ⟨fun _ => pure_eq _ _ rfl, fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ M⟩
theorem lifted_shadow (M : Members g w ds Φ h) {x : X (Response G × State G)} {y : Noise G → X (Response G × State G)}
    {put : List (OnlineRun G) → List (OnlineRun G)} (same : ∀ u, fixed g (y u) = (fixed g x).map fun r => (r.1, (Fam.gap w Φ u).state r.2))
    (tail : ∀ r ∈ (fixed g x).support, Tail h.s.runs r.2.runs) (mem : ∀ v, ∀ a ∈ put v, a ∈ h.ghosts ∨ a ∈ v) :
    Lifted g w ds Φ (h.shadow x put) fun u => (Fam.held w Φ u h).shadow (y u) put := by
  refine ⟨fun u => ?_, fun r hr => ?_⟩
  · dsimp only
    rw [Held.shadow, Held.shadow, fixed_map, fixed_map, same, PMF.map_comp, PMF.map_comp]
    refine Up.map_congr fun r hr => ?_
    obtain ⟨v, e, hv⟩ := tail r hr
    have fix : v.map (Fam.gap w Φ u).run = v :=
      (List.map_congr_left fun b hb => Tags.gap_zero _ (Fam.post_corrupt (hv b hb) _)).trans (List.map_id _)
    have len : (Fam.held w Φ u h).s.runs.length = (h.s.runs.map (Fam.gap w Φ u).run).length := rfl
    have e' : ((Fam.gap w Φ u).state r.2).runs = h.s.runs.map (Fam.gap w Φ u).run ++ v := by
      show r.2.runs.map _ = _
      rw [e, List.map_append, fix]
    simp only [comp, len, e, e', List.take_left, List.drop_left]
    rfl
  · rw [Held.shadow, fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨v, e, hv⟩ := tail y hy
    simp only [e, List.take_left, List.drop_left]
    exact ⟨M.well, M.base, M.zero, M.shut, M.bumps, fun a ha => (mem v a ha).elim (M.ghosts a) (hv a)⟩
theorem lift_add (ha : a.party ∈ G.corrupt) : ({ (Fam.held w Φ u h).s with runs := (Fam.held w Φ u h).s.runs ++ [a] } : State G) =
    lift (Fam.gap w Φ u) id (h.s.add a) := by
  simp only [Fam.held, lift, State.add, Tags.Gap.state, List.map_append, List.map_cons, List.map_nil, Tags.gap_zero _ (Fam.post_corrupt ha _)]; rfl
omit [Bad] in
theorem mem_set_head {x v : List (OnlineRun G)} {i : ℕ} {b : OnlineRun G} (ha : x[i]? = some a) (m : b ∈ x.set i (v.headD a)) : b ∈ x ∨ b ∈ v := by
  rcases List.mem_or_eq_of_mem_set m with m | rfl
  · exact .inl m
  · cases v
    exacts [.inl (List.mem_of_getElem? ha), .inr List.mem_cons_self]

/-! ## Moves of honest parties -/
variable (hG : G.Ok) (W : Well w g h.s ds) (M : Members g w ds Φ h)
include hG W M in
theorem lifted_plain (x : OnlineMove G) (still : Still g w h.s ds (· ∈ Φ.shut) x) :
    Lifted g w ds Φ ((fun y => (y.1, { h with s := y.2 })) <$> State.answer (plainHooks midWide State.ideal) x h.s) fun u =>
      (fun y => (y.1, { Fam.held w Φ u h with s := y.2 })) <$> State.answer (plainHooks midWide State.ideal) x (Fam.held w Φ u h).s := by
  have e (u) := answer_lift (wide := midWide) (u := u) hG W M x still
  refine ⟨fun u => ?_, fun r hr => ?_⟩
  · rw [fixed_map, fixed_map]
    refine (congrArg _ (e u)).trans ?_
    rw [PMF.map_comp, PMF.map_comp]; rfl
  · rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    refine M.step hG (((kept_holds G g hG).2 w _ ds W).2.2.2 x _ _ (fits_ideal g) _ hy) (fun u => ?_) (answer_tags hG W x still y hy) M.ghosts
    exact ((kept_holds G g hG).2 _ _ ds (M.well u)).2.2.2 x midWide _ (fits_ideal g) (y.1, (Fam.gap w Φ u).state y.2)
      ((congrArg PMF.support (e u)).ge ((PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩))
theorem Waits.member (H : Waits w ds q e e') : Waits (Fam.world w Φ u) ds q (Φ.entry u e) e' := by
  obtain ⟨no, j, d, D, x, x', h1, h2, h3, rfl, h5, h6⟩ := H
  have of : (Fam.world w Φ u).of no = w.of no := Tags.world_of ..
  refine ⟨no, j, d, D, (x.1, x.2 + Φ.pre u no), x', h1, (Tags.world_get ..).trans (by rw [h2]; rfl), h3, ?_, of ▸ h5, h6⟩
  rw [Fam.entry_trim, of]
  exact congrArg (fun o => Entry.trim ⟨j, d, no, w.of no, D.told, o⟩) (add_assoc ..)
include hG W M in
theorem lifted_release (stays : Stays) (H : Waits w ds q e e') (fresh : ∀ b ∈ h.s.runs, b.party = e.party → b.own.1 ≠ e.runNo) (r : Broadcast G) (i : ℕ) :
    Lifted g w ds Φ (do let y ← State.enter (plainHooks midWide State.ideal) (← (pure (e.rehead r) : X _)) h.s; pure (y.1, { h with s := y.2, used := i :: h.used }))
      (fun u => do
        let y ← State.enter (plainHooks midWide State.ideal) (← (pure ((Φ.entry u e).rehead r) : X _)) (Fam.held w Φ u h).s
        pure (y.1, { Fam.held w Φ u h with s := y.2, used := i :: (Fam.held w Φ u h).used })) := by
  have st := (stays G g w _ ds hG W).2 q e e' r H fresh
  have st' (u) := (stays G g _ _ ds hG (M.well u)).2 q _ e' r (H.member (Φ := Φ) (u := u)) fun b hb => by
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact fresh b' hb'
  obtain ⟨no, j, ⟨t, past⟩, D, x, x', hD, hx, -, rfl, -, ht, tail, seat, -⟩ := H
  dsimp only at ht tail seat
  subst ht
  set C := D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j) with hC₀
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_get, hD]; rfl
  let e₀ : Entry G := ⟨j, ⟨C.t, r :: C.base.past⟩, no, w.of no, D.told, D.raw j + x.2 j⟩
  have un : C.Under e₀.transcript := ⟨le_rfl, by
    simp only [e₀, Transcript.upto, Crowd.len, List.length_cons, Nat.add_sub_cancel, Nat.add_sub_cancel_left, List.drop_one, List.tail_cons]⟩
  have at0 : C.at e₀.transcript = 0 := Nat.sub_self _
  have e1 : (Entry.trim ⟨j, ⟨D.base.afterCommit.task, past⟩, no, w.of no, D.told, D.raw j + x.2 j⟩).rehead r = e₀.trim := by
    rw [rehead_trim]; simp only [Entry.rehead, tail]; rfl
  have e2 (u) : (Φ.entry u (Entry.trim ⟨j, ⟨D.base.afterCommit.task, past⟩, no, w.of no, D.told, D.raw j + x.2 j⟩)).rehead r =
      Entry.trim { e₀ with out := e₀.out + Φ.pre u no j } := by
    rw [Fam.entry_trim, rehead_trim]; simp only [Entry.rehead, tail]; rfl
  have E : fill C.t j ((h.s.share C.t j).getD 0) e₀.out = C.E j := by
    have hs := mem_sdiff.1 seat
    rw [fill_congr (t := C.t) (y := D.key j) hs.1 fun m => by
      rw [show h.s.share C.t j = _ from (W.keys no D hD).1 j (mem_sdiff.2 ⟨m, hs.2⟩)]; rfl]
    simp only [hC₀, Due.crowd, hx]; rfl
  have fl : e₀.flow = C.flow g j e₀.transcript := entry_flow W.tidy hC un at0 rfl rfl rfl
  have lag : 0 < C.lag 4 := UpTag.lag_pos (by decide)
  have same (u) : fixed g (State.enter (plainHooks midWide State.ideal) { e₀ with out := e₀.out + Φ.pre u no j } (Fam.held w Φ u h).s) =
      (fixed g (State.enter (plainHooks midWide State.ideal) e₀ h.s)).map fun y => (y.1, (Fam.gap w Φ u).state y.2) := by
    refine enter_lift e₀ _ (fun z => ?_) fun z => fl ▸ M.blind (a := e₀.run h.s z) W hC rfl (fun _ => ⟨z, congrArg (· + _) E⟩) fun _ _ => at0.trans_lt lag
    refine congrArg (fun o => (⟨j, e₀.transcript, (no, o), [], none, none⟩ : OnlineRun G)) ?_
    show fill C.t j (((Fam.held w Φ u h).s.share C.t j).getD 0) (e₀.out + Φ.pre u no j) + _ =
      fill C.t j ((h.s.share C.t j).getD 0) e₀.out + _ + (Fam.gap w Φ u).post C.no j
    rw [Fam.share, M.post_eq W.owes hC seat, ← add_zero ((h.s.share C.t j).getD 0), Tags.fill_add, add_zero]
    exact add_right_comm ..
  simp only [e1, e2, enter_trim] at st st'
  simp only [Lifted, pure_bind, bind_pure_comp, fixed_map, e1, e2, enter_trim]
  refine ⟨fun u => (congrArg _ (same u)).trans (by rw [PMF.map_comp, PMF.map_comp]; rfl), fun y₀ hy₀ => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy₀
  clear hy₀
  refine M.step hG (st y hy).1 (fun u => (st' u (y.1, (Fam.gap w Φ u).state y.2)
    ((congrArg PMF.support (same u)).ge ((PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩))).1) (fun τ m => ?_) M.ghosts
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨z, -, hy⟩ := hy
  rw [fixed_settle g midWide _ _ (add_get ..), PMF.mem_support_pure_iff] at hy
  subst hy
  refine (ends_new (s := h.s.add (e₀.run h.s z)) m).imp_right fun ⟨_, e⟩ C' hC' _ un' four => ?_
  rw [e] at un' four
  obtain rfl := Hand.crowd_unique W.tidy hC' (List.mem_of_getElem? hC) un' un
  exact absurd (at0.symm.trans four) lag.ne

theorem lifts (stays : Stays) : Lifts := by
  intro G g w ds q h h' Φ x hG W B M still
  show Lifted g w ds Φ _ fun u => Held.answer (plainHooks midWide State.ideal) pure x (Fam.held w Φ u h)
  have len (u) : (Fam.held w Φ u h).s.runs.length = h.s.runs.length := List.length_map ..
  have buf (u) (i : ℕ) : (Fam.held w Φ u h).buf[i]? = h.buf[i]?.map (Φ.entry u) := List.getElem?_map ..
  have gh (u) : (Fam.held w Φ u h).ghosts = h.ghosts := rfl
  have us (u) : (Fam.held w Φ u h).used = h.used := rfl
  cases x with
  | ora z => exact lifted_plain hG W M _ nofun
  | look => exact lifted_plain hG W M _ nofun
  | peek => exact lifted_plain hG W M _ nofun
  | fastSign => exact lifted_plain hG W M _ nofun
  | fastNext => exact lifted_plain hG W M _ nofun
  | next c r o =>
    simp only [Held.answer, buf, gh, us]
    split_ifs with c0 c1 c2 c3
    · exact lifted_plain hG W M _ (still c r o rfl c0)
    · exact lifted_pure M _
    · rcases he : h.buf[c / 4]? with _ | e
      · exact lifted_pure M _
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 he
      refine lifted_release hG W M stays (B.waits.get lt (B.waits.length_eq ▸ lt)) (fun b hb e1 e2 => ?_) r _
      obtain ⟨i', hi', x, hx, e3, e4⟩ := B.came b hb
      obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      rcases lt_or_gt_of_ne (show i' ≠ c / 4 from fun c => c2 (c ▸ hi')) with c | c
      · exact List.pairwise_iff_getElem.1 B.apart _ _ l1 lt c (e3.trans e1) (e4.trans e2)
      · exact List.pairwise_iff_getElem.1 B.apart _ _ lt l1 c (e3.trans e1).symm (e4.trans e2).symm
    · rcases h.buf[(c / 4).unpair.1]? with _ | e
      · exact lifted_pure M _
      simp only [Option.map_some, Option.elim, show ∀ u, (Φ.entry u e).transcript = e.transcript from fun _ => rfl]
      cases hj : ((e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt).toList.find? (·.val = (c / 4).unpair.2) with
      | none => exact lifted_pure M _
      | some j =>
        have bad : j ∈ G.corrupt := (mem_inter.1 (mem_toList.1 (List.mem_of_find?_eq_some hj))).2
        refine lifted_shadow M (fun u => enter_lift (wide := fun _ => pure 0) (pad := State.ideal) { e.rehead r with party := j, out := 0 } 0 (fun z => ?_)
          fun z => blind_zero (Fam.post_corrupt bad _)) (tail_enter (wide := fun _ => pure 0) (pad := State.ideal) bad) fun v a ha => List.mem_append.1 ha
        rw [Tags.gap_zero _ (Fam.post_corrupt (j := j) bad _)]
        exact congrArg (fun f : Task G → Party G → Option Vals => (⟨j, _, (e.runNo, fill _ j ((f _ j).getD 0) 0 + Pi.single .wideMask z), [], none, none⟩ : OnlineRun G))
          (Fam.share (w := w) (Φ := Φ) (u := u) (h := h))
    · rcases ha : h.ghosts[c / 4]? with _ | a
      · exact lifted_pure M _
      have bad : (Held.fitted a r o).party ∈ G.corrupt := M.ghosts a (List.mem_of_getElem? ha)
      refine lifted_shadow M (fun u => ?_) (tail_next bad) fun v b hb => mem_set_head ha hb
      rw [lift_add bad, len]
      refine next_lift fun b P hb _ => blind_zero ?_
      obtain rfl := Option.some.inj ((add_get ..).symm.trans hb)
      exact Fam.post_corrupt bad _
  | sign c ts msg =>
    simp only [Held.answer, gh]
    split_ifs with c0
    · exact lifted_plain hG W M _ nofun
    · rcases ha : h.ghosts[c / 2]? with _ | a
      · exact lifted_pure M _
      have bad := M.ghosts a (List.mem_of_getElem? ha)
      refine lifted_shadow M (fun u => ?_) (tail_sign bad) fun v b hb =>
        (List.mem_append.1 hb).elim (mem_set_head ha) fun hb => .inr (List.mem_of_mem_tail hb)
      rw [lift_add bad, len]
      refine wave_lift ts msg fun b _ hb _ => ?_
      obtain rfl := Option.some.inj ((add_get ..).symm.trans hb)
      exact Fam.post_corrupt bad _

theorem fronts_fam : Fronts := by
  intro G g w w' ds h Φ hG _ M go sane
  have cs : w'.crowds ds = w.crowds ds := crowds_congr go.passed
  refine ⟨fun u => ?_, M.base, cs ▸ M.zero, M.shut, fun C hC hb op => ?_, M.ghosts⟩
  · rw [Fam.held_congr go.passed]
    exact ((kept_holds G g hG).2 _ _ ds (M.well u)).1 _ (Fam.sane sane) (Fam.takes (w := w) (Φ := Φ) (u := u) (h := h) ▸ Fam.goes go)
  · obtain ⟨B, e⟩ := M.bumps C (cs ▸ hC) hb op
    have st (x : Stuck w C) : Stuck w' C := let ⟨j, hj, y⟩ := x; ⟨j, hj, barred_mono go.parted y⟩
    exact ⟨⟨B.old, B.first, fun v => (B.test v).imp fun _ x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.imp_left st⟩⟩, e.imp_left st⟩
theorem queues : Queues := by
  intro G g w ds h Φ a κ I hG W _ run u
  rw [Fam.entry_trim, Fam.world, Tags.entry_world enters_holds hG W.sane W.owes run]; rfl
theorem sees : Sees := by
  intro G g w ds h Φ u _ W M
  have e : (Fam.held w Φ u h).s.seen = h.s.seen := by
    rw [Fam.held_s]
    simp only [State.seen, List.map_map, Prod.mk.injEq, true_and]
    refine List.map_congr_left fun b hb => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    refine if_ctx_congr Iff.rfl (fun c => ?_) fun _ => rfl
    obtain ⟨C, hC, F⟩ := W.tidy.runs b hb
    rw [Tags.gap_zero _ (congrFun (M.post_zero hC fun x => ?_) _)]
    change b.transcript.task matches .keygen _ at c
    rw [F.under.1.t] at c
    obtain ⟨_, _, _, ht⟩ := hand_of x
    rw [ht] at c; cases c
  exact ⟨Fam.takes, Fast.Cut.torn_of e.symm, fun o => Fast.Cut.sees_verdict true o _ _ e⟩
end MoulinHelped.Adaptive.Link
