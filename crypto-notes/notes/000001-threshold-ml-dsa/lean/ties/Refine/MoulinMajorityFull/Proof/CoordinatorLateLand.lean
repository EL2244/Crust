import Refine.MoulinMajorityFull.Proof.CoordinatorLateForm
import Refine.MoulinMajorityFull.Proof.CoordinatorLateRest
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Committed
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {O α β : Type} {X : Tables} {K : Kem} {out : Turn → Session G → Option O} {t T U : MoulinMajority.Task G} {i : Party G}
  {s s' : Session G} {F : Round G} {v : ByteBlame.View G} {c : Party G → ℕ} {past : List Bytes} {n : ℕ} {log l : List Point}
  {f : RoundsEnd G O → Host G α} {q : ByteBlame.Coordinator G β} {Q : List Point → α → β → Prop}

structure Calm (t U : MoulinMajority.Task G) (s : Session G) : Prop where
  (t : s.t = t) (live : s.live = true) (round : s.round = none) (done : s.done = none) (ready : s.ready = none)
  (inquiry : s.inquiry = none) (found : s.found = {}) (noted : s.noted = []) (failed : s.failed = false) (log : s.log = none)
  (plain : s.t.slots = 0) (whole : s.whole = U)
structure Sends (t : MoulinMajority.Task G) (s : Session G) (F : Round G) (v : ByteBlame.View G) (past : List Bytes) : Prop where
  (last : s.last = false) (opened : s.opened = past.length + 1) (common : F.b.common t F.m = v.common)
  (own : ∀ j, F.b.own t F.m j = v.own j) (outside : ∀ j ∉ t.parties, v.own j = []) (said : v.said = fun _ => none)
def landed (K : Kem) (out : Turn → Session G → Option O) (t : MoulinMajority.Task G) (i : Party G) (n : ℕ) (s : Session G) (F : Round G)
    (c : Party G → ℕ) (past : List Bytes) (f : RoundsEnd G O → Host G α) : Host G α :=
  ofModel (s.land F) >>= fun y => onward ofModel t i (Session.calls K out) (fun s v => rounds ofModel t i (Session.calls K out) n s v
    (fun j => .reply (c j) v.common (v.own j)) false c) [y.1] y.2 c past >>= f
abbrev tapeOf (s : Session G) (F : Round G) : List Got := (s.tape ++ (some (F.b.cargo s.t F.m)).toList).map Cargo.got

theorem runs_land (h : Calm t U s) {ok} (u : Runs X (s.runOn (some (F.b.cargo s.t F.m))).run l (some (ok, s'))) (lg : ok = false → s'.log = none) :
    Runs X (s.land F).run l (some (if ok then (.replies (if s.last then [] else s.t.partyList.map fun j =>
      (G.point j, F.b.common s.t F.m, F.b.own s.t F.m j, s.opened)), s') else (.error, { s' with
        failed := true, log := none, inquiry := none }))) := by
  have e (own : Log G → Party G → Option Bytes) : ({ s with log := s.log.map fun L => L.landed (F.b.cargo s.t F.m) F.b.told (own L) } : Session G) = s := by
    rw [h.log, Option.map_none, ← h.log]
  have k0 := h.plain
  rw [Session.land, if_neg (by simp [h.live]), ← List.nil_append l]
  dsimp only
  rw [if_pos (squared_zero k0 _ _), e, readers_plain k0]
  refine runs_bind u ?_
  cases ok
  · simp only [lg rfl, Option.filter_none, Option.map_none, Bool.false_eq_true, if_false, Option.mem_def, reduceCtorEq, false_and,
      exists_false]
    exact runs_pure _
  · exact runs_pure _
theorem runs_finding (hi : s.inquiry = none) (hf : s.round = none) :
    ∃ s', Runs X ((Session.calls K out).finding s true).run [] (some (s.found, s')) := by
  have e : ({ s.found with silent := s.found.silent ++ [] } : Told) = s.found := by rw [List.append_nil]
  simp only [Session.calls, Session.finding, hi, Option.elim, pure_bind, Session.owing, hf, List.map_nil, ite_self, e]
  exact ⟨_, runs_pure _⟩
theorem landed_found {y} (h : Calm t U s) (r : Rest X s.job.run (tapeOf s F) (found y)) (hp : y.disputes = []) (hs : y.silent = [])
    (few : y.blamed.length ≤ 128)
    (u : ∀ l, log <:+ l → Trk X l (f (.inl y, c, past)) q Q) : Trk X log (landed K out T i n s F c past f) q Q := by
  refine Trk.call (runs_land h (runOn_found h.live (by rwa [h.found, join_nil y hp hs]) r) fun _ => h.log) ?_
  simp only [Bool.false_eq_true, if_false, onward, List.findSome?, ended, map_eq_pure_bind,
    LawfulMonad.bind_assoc, pure_bind]
  refine Trk.call (runs_pure _) ?_
  simp only [Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, LawfulMonad.bind_assoc]
  obtain ⟨_, w⟩ := runs_finding (X := X) (K := K) (out := out) (s := { s with
    tape := s.tape ++ (some (F.b.cargo s.t F.m)).toList, live := false, found := s.found.join y, failed := true, log := none
    inquiry := none }) rfl h.round
  refine Trk.call w ?_
  rw [h.found, join_nil y hp hs]
  exact u _ (List.suffix_append _ _)
theorem lookup_olds {γ : Type} (g : Party G → γ) (inj : Set.InjOn G.point t.parties) {j} (hj : j ∈ t.parties) :
    (t.partyList.map fun j => (G.point j, g j)).lookup (G.point j) = some (g j) := by
  have all : ∀ L : List (Party G), (∀ a ∈ L, a ∈ t.parties) → j ∈ L → (L.map fun j => (G.point j, g j)).lookup (G.point j) = some (g j) := by
    intro L
    induction L with
    | nil => nofun
    | cons a L ih =>
      intro h m
      rw [List.map_cons, List.lookup_cons]
      by_cases e : j = a
      · simp [e]
      · have : (G.point j == G.point a) = false := beq_false_of_ne fun x => e (inj hj (h a (by simp)) x)
        rw [this]
        exact ih (fun b hb => h b (by simp [hb])) ((List.mem_cons.1 m).resolve_left e)
  exact all _ (fun _ => mem_olds.1) (mem_olds.2 hj)
theorem landed_sends {o s''} (h : Calm t U s) (w : Sends t s F v past) (inj : Set.InjOn G.point t.parties) (ne : t.parties.Nonempty)
    (st : stage T (past.length + 1) = t)
    (r : Runs X (s.runOn (some (F.b.cargo s.t F.m))).run l (some (true, s')))
    (a : Runs X ((Session.calls K out).advance s').run [] (some (some o, s'')))
    (u : Trk X (l ++ log) ((match o with
      | some o => pure (.inr (o, some v), c, past ++ [v.common])
      | none => rounds ofModel T i (Session.calls K out) n s'' v (fun j => .reply (c j) v.common (v.own j)) false c (past ++ [v.common])) >>= f)
      q Q) : Trk X log (landed K out T i n s F c past f) q Q := by
  refine Trk.call (runs_land h r nofun) ?_
  have e : (s.t.partyList.map fun j => (G.point j, F.b.common s.t F.m, F.b.own s.t F.m j, s.opened)) =
      t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1) := by
    rw [h.t, w.common, w.opened]; exact List.map_congr_left fun j _ => by rw [w.own]
  have z : t.partyList ≠ [] := fun x => ne.elim fun j hj => by simpa [x] using mem_olds.2 hj
  simp only [if_true, w.last, Bool.false_eq_true, if_false, e, onward, st, List.findSome?, LawfulMonad.bind_assoc]
  refine Trk.call a ?_
  generalize hr : (t.partyList.map fun j => (G.point j, v.common, v.own j, past.length + 1)) = R
  have view : ({ common := (R.headD default).2.1, own := fun j => if j ∈ t.parties then ((R.lookup (G.point j)).getD default).2.1 else [] } :
      ByteBlame.View G) = v := by
    obtain ⟨common, own, said⟩ := v
    obtain rfl : said = _ := w.said
    subst hr
    congr 1
    · obtain ⟨a, L, e⟩ := List.exists_cons_of_ne_nil z
      rw [e]; rfl
    · funext j
      split_ifs with c
      · rw [lookup_olds _ inj c]; rfl
      · exact (w.outside j c).symm
  have ne' : R ≠ [] := by rw [← hr]; simpa using z
  have c1 := congrArg View.common view
  have c2 := congrArg View.own view
  dsimp only at c1 c2
  have c3 (j) := congrFun c2 j
  have vv : ({ common := v.common, own := v.own } : ByteBlame.View G) = v := by rw [← c1, ← c2]; exact view
  cases o <;> simp only [c1, c3, hr, if_true, if_neg ne', List.nil_append, vv] <;> exact u
theorem landed_last {o s''} (h : Calm t U s) (last : s.last = true)
    (r : Runs X (s.runOn (some (F.b.cargo s.t F.m))).run l (some (true, s')))
    (a : Runs X ((Session.calls K out).advance s').run [] (some (some (some o), s'')))
    (u : Trk X (l ++ log) (f (.inr (o, none), c, past)) q Q) : Trk X log (landed K out T i n s F c past f) q Q := by
  refine Trk.call (runs_land h r nofun) ?_
  simp only [if_true, last, onward, List.findSome?, LawfulMonad.bind_assoc]
  refine Trk.call a ?_
  simpa using u
theorem advance_open (o : s.opened ≠ 0) (fl : s.round.isSome) (live : s.live = true) :
    Runs X ((Session.calls K out).advance s).run [] (some (some none, s)) := by
  have : Runs X s.turn.run [] (some (some none, s)) := by
    simp only [Session.turn, o, false_and, if_false, pure_bind, fl, live, and_self, if_true, not_true]
    exact runs_pure _
  exact runs_map this
theorem advance_done {e o} (op : s.opened ≠ 0) (live : s.live = false) (d : s.done = some e) (ho : out e { s with done := none } = some o) :
    Runs X ((Session.calls K out).advance s).run [] (some (some (some o), { s with done := none })) := by
  have : Runs X s.turn.run [] (some (some (some e), { s with done := none })) := by
    simp only [Session.turn, op, false_and, if_false, pure_bind, live, and_false, not_true, d, Bool.false_eq_true, Option.map_some]
    exact runs_pure _
  have := runs_map (f := fun y => (y.1.bind fun | none => some none | some e => (out e y.2).map some, y.2)) this
  simp only [Option.map_some, Option.bind_some, ho] at this
  exact this
end Refine.MoulinMajorityFull.Coordinator.Committed
