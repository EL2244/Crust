import MoulinHelped.Adaptive.Proof.LinkGhostSettle
/-! # The three moves of shadows -/
open Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
variable {G : Setup} {g : Oracles} {w : World G} {s s₀ s₀' : State G} {ds : List (Due G)} {p q : Passed' G} {γ : Gap G} {n : Notes G}
  {l : List KeyState} {cs : List (Crowd G)} {a a' : OnlineRun G} {u u' : List (OnlineRun G)} {r : Broadcast G} {o : Private G}

theorem bare_fitted (a : OnlineRun G) : bare (Held.fitted a r o) = bare a := by
  obtain ⟨j, d, own, _ | ⟨y, log⟩, wait, kept⟩ := a <;> rfl
/-- A shadow's tests read nothing of its points and messages. -/
theorem take_fitted (h : bare a' = bare a) (tags : List (Tag G)) :
    (Held.fitted a' r o).take tags (fun _ => False) r o = (Held.fitted a r o).take tags (fun _ => False) r o := by
  obtain ⟨j, d, own, log, wait, kept⟩ := a
  obtain ⟨j', d', own', log', wait', kept'⟩ := a'
  simp only [bare, Run.mk.injEq] at h
  obtain ⟨rfl, rfl, -, h, rfl, -⟩ := h
  rcases log with _ | ⟨⟨f, b⟩, log⟩ <;> rcases log' with _ | ⟨⟨f', b'⟩, log'⟩
  · rfl
  · cases h
  · cases h
  · obtain rfl : f' = f := congrArg Prod.fst (List.cons.inj h).1
    rfl
theorem Ghost.fitted (h : Ghost g s cs a) : Ghost g s cs (Held.fitted a r o) := by
  obtain ⟨C, hC, un, sh⟩ := h
  refine ⟨C, hC, un, fun hb => ⟨(sh hb).seat, fun k hk => ?_, (sh hb).kept⟩⟩
  obtain ⟨re, f, h1, h2⟩ := (sh hb).wait k hk
  refine ⟨re, f, h1, Eq.trans ?_ h2⟩
  show (a.log.modifyHead _).head?.map _ = _
  cases a.log <;> rfl
theorem Shade.unready {C : Crowd G} (h : Shade g s C a) {k} (hk : k ∈ a.wait) (b) : a.result ≠ some (some b) := fun e => by
  have := (h.kept b e).2.2.1
  simp [this] at hk
theorem Ghost.took (h : Ghost g s cs a) {k} (hk : k ∈ a.wait) : Ghost g s cs (a.took r) := by
  obtain ⟨C, hC, un, sh⟩ := h
  refine ⟨C, hC, un.cons r, fun hb => ?_⟩
  obtain ⟨⟨i, re⟩, f, hd, -⟩ := (sh hb).wait k hk
  exact ⟨⟨(sh hb).seat.1, re.tries.cons re.under (Crowd.not_two hd) r⟩, nofun, fun b e => absurd e ((sh hb).unready hk b)⟩
theorem bare_took (h : bare a' = bare a) : bare (a'.took r) = bare (a.took r) := by
  simp only [bare, OnlineRun.took, Run.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  exact ⟨h1, by rw [h2], h3, h4, trivial, h6⟩

section
variable [Side] (ahead : Aheads) (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l)
include J N in
theorem shadow_still {x x' : Response G} (e : s₀.runs = s.runs ++ u) (e' : s₀'.runs = s.runs.map (·.less γ) ++ u') (hu : u'.map bare = u.map bare)
    (gh : ∀ x ∈ u, Ghost g s (w.crowds ds) x) : Shadowed g w s ds p q n l (pure (x, s₀)) (pure (x', s₀')) :=
  ⟨_, _, γ, n, l, u, u', rfl, rfl, e, e', hu, gh, fun _ => rfl, J, N⟩
include ahead hG W J N
theorem shadow_next (ba : bare a' = bare a) (gh : Ghost g s (w.crowds ds) a) : Shadowed g w s ds p q n l
    (State.answer (plainHooks midWide State.ideal) (.next s.runs.length r o) { s with runs := s.runs ++ [Held.fitted a r o] })
    (State.answer Sim.freeHooks (.next (s.down γ l).runs.length r o) { strip (s.down γ l) with runs := (s.down γ l).runs ++ [Held.fitted a' r o] }) := by
  have tk := take_fitted (r := r) (o := o) ba s.tags
  replace ba : bare (Held.fitted a' r o) = bare (Held.fitted a r o) := by rw [bare_fitted, bare_fitted, ba]
  replace gh := gh.fitted (r := r) (o := o)
  generalize Held.fitted a r o = b at *
  generalize Held.fitted a' r o = b' at *
  have len : (s.down γ l).runs.length = s.runs.length := List.length_map _
  have put (x : List (OnlineRun G)) (y z : OnlineRun G) : (x ++ [y]).set x.length z = x ++ [z] := set_past x [y] 0 z
  rw [answer_next, answer_next]
  simp only [List.getElem?_concat_length]
  rw [show (strip (s.down γ l)).tags = s.tags from rfl, tk]
  rcases ht : b.take s.tags (fun _ => False) r o with _ | x | P
  · exact shadow_still J N rfl rfl (congrArg (· :: []) ba) (List.forall_mem_singleton.2 gh)
  · obtain ⟨k, hk⟩ := take_wait ht
    exact shadow_still J N (put ..) (put ..) (congrArg (· :: []) (bare_took ba)) (List.forall_mem_singleton.2 (gh.took hk))
  · obtain ⟨k, hk⟩ := take_wait ht
    obtain ⟨C, hC, -, sh⟩ := id gh
    have := settle_shadow (m := 0) (a := b.took r) (u := [b.took r]) (u' := [b'.took r]) ahead hG W J N (W.tidy.at_no hC) midWide (pad := State.ideal)
      (s₀ := State.put { s with runs := s.runs ++ [b] } s.runs.length (b.took r))
      (s₀' := State.put { strip (s.down γ l) with runs := (s.down γ l).runs ++ [b'] } (s.down γ l).runs.length (b'.took r)) (put ..) (put ..)
      (congrArg (· :: []) (bare_took ba)) (List.forall_mem_singleton.2 (gh.took hk)) rfl (W.tidy.no_eq hC).symm rfl
      (fun hb => (sh hb).unready hk) P fun hb => (sh hb).next hG W.tidy (W.tidy.at_no hC) hb ht
    dsimp only
    rw [len] at this ⊢
    exact this
theorem shadow_sign (ba : bare a' = bare a) (gh : Ghost g s (w.crowds ds) a) (ts msg) : Shadowed g w s ds p q n l
    (State.answer (plainHooks midWide State.ideal) (.sign s.runs.length ts msg) { s with runs := s.runs ++ [a] })
    (State.answer Sim.freeHooks (.sign (s.down γ l).runs.length ts msg) { strip (s.down γ l) with runs := (s.down γ l).runs ++ [a'] }) := by
  have len : (s.down γ l).runs.length = s.runs.length := List.length_map _
  have put (x : List (OnlineRun G)) (y z z' : OnlineRun G) : (x ++ [y]).set x.length z ++ [z'] = x ++ [z, z'] :=
    (congrArg (· ++ [z']) (set_past x [y] 0 z)).trans (List.append_assoc ..)
  have still := shadow_still (x := .quiet) (x' := .quiet) (s₀ := { s with runs := s.runs ++ [a] })
    (s₀' := { strip (s.down γ l) with runs := (s.down γ l).runs ++ [a'] }) J N rfl rfl (congrArg (· :: []) ba) (List.forall_mem_singleton.2 gh)
  rw [answer_wave, answer_wave]
  simp only [List.getElem?_concat_length]
  rw [bare_result ba]
  rcases hk : a.result with _ | _ | pool
  · exact still
  · exact still
  have op : State.Opens { strip (s.down γ l) with runs := (s.down γ l).runs ++ [a'] } a' pool ts ↔ State.Opens { s with runs := s.runs ++ [a] } a pool ts := by
    simp only [State.Opens, State.spent, bare_transcript ba, bare_party ba]; rfl
  dsimp only
  simp only [op]
  split_ifs with ho
  swap
  · exact still
  obtain ⟨C, hC, un, sh⟩ := gh
  have g1 : Ghost g s (w.crowds ds) (a.left pool ts) := ⟨C, hC, un, fun hb => ⟨(sh hb).seat, (sh hb).wait, fun b e => by
    obtain rfl := Option.some.inj (Option.some.inj e)
    obtain ⟨re, h2, hw, S, key, K, ht, e1, e2, e3, e4⟩ := (sh hb).kept pool hk
    refine ⟨re, h2, hw, S, key, K, ht, e1, e2, e3, fun τ => ?_⟩
    dsimp only; split_ifs
    exacts [.inl rfl, e4 τ]⟩⟩
  have g2 : Ghost g s (w.crowds ds) (a.wave ts msg) := ⟨C, hC, un.cons _, fun hb =>
    let ⟨_, _, re⟩ := (sh hb).wave hk ho.1 ho.2.1 ho.2.2.1; ⟨⟨(sh hb).seat.1, re.tries⟩, nofun, nofun⟩⟩
  have := settle_shadow (m := 1) (a := a.wave ts msg) (u := [a.left pool ts, a.wave ts msg]) (u' := [a'.left pool ts, a'.wave ts msg])
    ahead hG W J N (W.tidy.at_no hC) midWide (pad := State.ideal)
    (s₀ := State.waved { s with runs := s.runs ++ [a] } s.runs.length a pool ts msg)
    (s₀' := State.waved { strip (s.down γ l) with runs := (s.down γ l).runs ++ [a'] } (s.down γ l).runs.length a' pool ts msg) (put ..) (put ..)
    (by
      simp only [bare, OnlineRun.left, OnlineRun.wave, List.map_cons, List.map_nil, bare_party ba, bare_transcript ba, bare_no ba,
        bare_wait ba, bare_log ba])
    (by simp only [List.forall_mem_cons]; exact ⟨g1, g2, nofun⟩) rfl (W.tidy.no_eq hC).symm rfl (fun _ => nofun)
    ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg) fun hb => .inr ((sh hb).wave hk ho.1 ho.2.1 ho.2.2.1)
  rw [bare_transcript ba, bare_party ba, List.length_append, List.length_append, len] at *
  exact this
theorem shadow_new {e e' : Entry G} {j} (wt : Waits w ds q e e') (hj : j ∈ (e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt) :
    Shadowed g w s ds p q n l
      (State.enter { (plainHooks midWide State.ideal) with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } s)
      (State.enter { Sim.freeHooks with wideMask := fun _ => pure 0 } { e'.rehead r with party := j, out := 0 } (strip (s.down γ l))) := by
  obtain ⟨no, i, ⟨t, past⟩, D, x, x', hD, -, -, rfl, rfl, h1, h2, -⟩ := wt
  dsimp only at h1 h2
  set C := D.crowd no (w.of no) fun j => w.committed[no]?.elim 0 (·.2 j) with hCd
  have hC : (w.crowds ds)[C.no]? = some C := by show (w.crowds ds)[no]? = _; rw [crowds_get, hD]; rfl
  let E : Entry G := ⟨j, ⟨C.base.task, r :: C.base.past⟩, C.no, C.of, C.told, 0⟩
  have eE (v) : ({ (Entry.trim ⟨i, ⟨t, past⟩, no, w.of no, D.told, v⟩).rehead r with party := j, out := 0 } : Entry G) = E := by
    simp only [Entry.rehead, Entry.trim, h1, h2]; rfl
  have un : C.Under E.transcript := ⟨le_rfl, (Transcript.upto_next le_rfl).trans (Transcript.upto_self le_rfl)⟩
  have h0 : C.at E.transcript = 0 := Nat.sub_self _
  have fl : E.flow = C.flow g j E.transcript := entry_flow W.tidy hC un h0 rfl rfl rfl
  have nw : ¬ C.Wave E.transcript := fun h => by have := h.2; omega
  have d1 : E.draw (plainHooks (fun _ => pure 0) State.ideal) = pure 0 := by unfold Entry.draw; split <;> rfl
  have d2 : E.draw (Sim.freeHooks (G := G)) = pure 0 := by unfold Entry.draw; split <;> rfl
  rw [eE, eE]
  show Shadowed g w s ds p q n l (State.enter (plainHooks (fun _ => pure 0) State.ideal) E s)
    (State.enter Sim.freeHooks E (strip (s.down γ l)))
  rw [enter_eq, enter_eq, d1, d2, pure_bind, pure_bind, show (strip (s.down γ l)).runs.length = s.runs.length from List.length_map _]
  refine settle_shadow (m := 0) (a := E.run s 0) (u := [E.run s 0]) (u' := [E.run (strip (s.down γ l)) 0]) ahead hG W J N hC _ rfl rfl rfl
    (List.forall_mem_singleton.2 ⟨C, hC, un, fun hb => ⟨⟨?_, (absurd · nw)⟩, nofun, nofun⟩⟩) rfl rfl rfl (fun _ => nofun) _ fun hb => .inr ⟨fl, ?_⟩
  · change j ∈ (t.parties ∪ t.receivers) ∩ G.corrupt at hj
    have ht : t = C.t := h1
    rw [ht] at hj
    show j ∈ _
    revert hj hb
    cases C.t <;> simp [Task.receivers]
  · obtain ⟨i, hi⟩ := honest_nonempty hG (W.tidy.ok hC)
    exact ⟨i, un, mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩, (absurd · nw),
      fun m hm => absurd hm (by show ¬ m < C.at E.transcript; omega), fun _ _ nb => absurd hb nb, fun h => nw h.1⟩
end

theorem shadows (h : Aheads) : Shadows := fun _ _ _ _ _ _ _ _ _ _ hG W J N =>
  ⟨fun _ _ _ _ wt hj => shadow_new h hG W J N wt hj, fun _ _ ba gh =>
    ⟨fun _ _ => shadow_next h hG W J N ba gh, fun ts msg => shadow_sign h hG W J N ba gh ts msg⟩⟩
end MoulinHelped.Adaptive.Link
