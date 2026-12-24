import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyPlain
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {k : Kit G} {t : MoulinMajority.Task G} {i j : Party G} {s : Session G} {F : Round G} {α β O : Type} {log : List Point}
  {q : ByteBlame.Coordinator G β} {Q : List Point → α → β → Prop}

theorem indexed_inj (h : Indexed k t i) : Set.InjOn G.point t.parties := (h.ok.1.2 t.committee).1.injOn.mono h.batch.1.1
theorem indexed_old (h : Indexed k t i) : i ∈ t.parties := mem_olds.1 (List.mem_of_mem_head? h.least)
theorem call_pure {γ : Type} {f : γ → Host G α} {c} (u : Trk X log (f c) q Q) : Trk X log (ofModel (pure c) >>= f) q Q :=
  Trk.call (runs_pure c) u
abbrev landing (s : Session G) (F : Round G) : Session G := { s with log := s.log.map fun L => L.landed (F.b.cargo s.t F.m) F.b.told }
theorem land_ok (hb : Plain s.t) (live : s.live = true) {l h'} (u : Runs X ((landing s F).runOn (some (F.b.cargo s.t F.m))).run l (some (true, h'))) :
    Runs X (s.land F).run l (some (.replies (if s.last then [] else
      s.t.partyList.map fun j => (G.point j, (F.b.cargo s.t F.m).common, F.b.own s.t F.m j, s.opened)), h')) := by
  rw [Session.land, if_neg (by simp [live]), ← List.nil_append l]
  simp only [hb.readers, hb.boardSquared, hb.k, if_true, ne_eq, not_true, false_and, if_false]
  exact runs_bind u (runs_pure _)
theorem land_fail (hb : Plain s.t) (live : s.live = true) {l h'} (u : Runs X ((landing s F).runOn (some (F.b.cargo s.t F.m))).run l (some (false, h')))
    (w : ∀ L ∈ h'.log, h'.found.blamed = [] → L.Whole s.t) :
    Runs X (s.land F).run l (some (.error, { h' with
      failed := true, log := none, inquiry := (h'.log.filter fun _ => 1 < h'.opened ∧ h'.found.blamed = []).map ({ log := · }) })) := by
  rw [Session.land, if_neg (by simp [live]), ← List.nil_append l]
  simp only [hb.readers, hb.boardSquared, hb.k, if_true, ne_eq, not_true, false_and, if_false]
  refine runs_bind u ?_
  simp only [Bool.false_eq_true, if_false]
  rw [if_neg]
  · exact runs_pure _
  · rintro ⟨L, m, n⟩
    obtain ⟨a, b⟩ := Option.mem_filter_iff.1 m
    exact n (w L a (of_decide_eq_true b).2)
variable {K : Kem} {out : Turn → Session G → Option O} {next : Session G → ByteBlame.View G → List Bytes → Host G (RoundsEnd G O)}
  {c : Party G → ℕ} {past : List Bytes} {f : RoundsEnd G O → Host G α}
theorem onward_error (hb : Plain t) (u : Trk X log (ended ofModel t i (Session.calls K out) s c >>= fun y => f (.inl y, c, past)) q Q) :
    Trk X log (onward ofModel t i (Session.calls K out) next [.error] s c past >>= f) q Q := by
  rw [onward]
  simpa [hb.stage] using u
theorem onward_replies (h : Indexed k t i) {v : ByteBlame.View G} (said : v.said = fun _ => none) (off : ∀ j ∉ t.parties, v.own j = [])
    (opened : s.opened ≠ 0) (fl : s.round.isSome) (live : s.live = true) (u : Trk X log (next s v (past ++ [v.common]) >>= f) q Q) :
    Trk X log (onward ofModel t i (Session.calls K out) next
      [.replies (t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1))] s c past >>= f) q Q := by
  have adv : Runs X ((Session.calls K out).advance s).run [] (some (some none, s)) := by
    have : Runs X s.turn.run [] (some (some none, s)) := by
      rw [Session.turn, if_neg (by simp [opened])]
      simp only [pure_bind, fl, live, not_true_eq_false, if_false, and_self, if_true]
      exact runs_pure _
    exact runs_map this
  generalize er : (t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1)) = r
  have ev : ({ common := (r.headD default).2.1, own := fun j => if j ∈ t.parties then ((r.lookup (G.point j)).getD default).2.1 else [] } :
      ByteBlame.View G) = v := by
    obtain ⟨common, own, said'⟩ := v
    dsimp only at said off er
    subst said
    congr
    · have := h.least
      rw [← er]; cases e : t.partyList with
      | nil => rw [e] at this; cases this
      | cons a L => rfl
    · funext j
      split_ifs with o
      · have look : ∀ L : List (Party G), (∀ a ∈ L, a ∈ t.parties) → j ∈ L →
            (L.map fun j => (G.point j, common, own j, past.length + 1)).lookup (G.point j) = some (common, own j, past.length + 1) := by
          intro L
          induction L with
          | nil => nofun
          | cons a L ih =>
            intro hl m
            by_cases e : a = j
            · subst e; simp
            · have : G.point j ≠ G.point a := fun e' => e (indexed_inj h (hl a (by simp)) o e'.symm)
              rw [List.map_cons, List.lookup_cons, beq_false_of_ne this]
              exact ih (fun a m => hl a (by simp [m])) ((List.mem_cons.1 m).resolve_left (Ne.symm e))
        rw [← er, look _ (fun a => mem_olds.1) (mem_olds.2 o)]; rfl
      · exact (off j o).symm
  rw [onward]
  simp only [List.findSome?_cons, LawfulMonad.bind_assoc]
  refine Trk.call adv ?_
  have e1 : (r.headD default).2.1 = v.common := congrArg (·.common) ev
  have e2 (j) : (if j ∈ t.parties then ((r.lookup (G.point j)).getD default).2.1 else []) = v.own j := congrArg (·.own j) ev
  simp only [h.kind2.stage, e1, e2, er, if_true, List.nil_append]
  rw [show ({ common := v.common, own := fun j => v.own j } : ByteBlame.View G) = v by cases v; cases said; rfl]
  exact u
theorem ended_found {g : Told → Host G α} (inq : s.inquiry = none) (fl : s.round = none) (sil : s.found.silent = [])
    (u : Trk X log (g s.found) q Q) : Trk X log (ended ofModel t i (Session.calls K out) s c >>= g) q Q := by
  rw [ended]
  simp only [LawfulMonad.bind_assoc, Session.calls, inq]
  refine call_pure ?_
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]
  have : Runs X (s.finding K true).run [] (some (s.found, { s with
      failed := s.failed ∨ s.owing ≠ [], found := {}, inquiry := none, live := false, round := none, done := none
      ready := none, log := none, opened := 0 })) := by
    have o : s.owing = [] := by simp [Session.owing, inq, fl]
    rw [Session.finding, inq, Option.elim_none, pure_bind, o, sil]
    rw [show ({ s.found with silent := [] ++ if true then ([] : List (Party G)).map G.point else [] } : Told) = s.found by
      generalize s.found = y at sil; cases y; cases sil; rfl]
    exact runs_pure _
  exact Trk.call this u
theorem is_names {names : List (Party G)} (h : names ⊆ t.partyList) (few : names.length ≤ 128) :
    Told.As (Told.join {} { blamed := names.map G.point }) t.f t.partyList ({ blamed := names } : Finding G) :=
  ⟨⟨fun _ => Iff.rfl, .nil, rfl, ⟨h, nofun, nofun⟩, trivial⟩, by simp [Told.join]; omega, by simp, .nil, nofun⟩
theorem hashed_mono {l y d} (h : Hashed X log y d) (u : log ⊆ l) : Hashed X l y d := ⟨h.1, List.Subset.trans h.2 u⟩
theorem audited_mono {l h} (r : Audited X log t h) (u : log ⊆ l) : Audited X l t h :=
  fun e he i hi y hy => ⟨u (r e he i hi y hy).1, (r e he i hi y hy).2⟩
end Refine.MoulinMajorityFull.Coordinator.Early
