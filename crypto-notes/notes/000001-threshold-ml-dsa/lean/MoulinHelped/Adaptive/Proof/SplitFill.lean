import MoulinHelped.Adaptive.Proof.SplitFillStep
import MoulinHelped.Adaptive.Proof.SplitFillFell
/-! # The new parties that wait at the commit point pass it -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
namespace Fill
variable {G : Setup} {g : Oracles} {z z' : Stand G} {c no k : ℕ} {I : SessionId G} {i j : Party G} {b b₁ : PrepRun G} {run a : OnlineRun G}
  {m : Shot G}

theorem find_set {α : Type} {p : α → Bool} {x y : α} (hx : p x = false) (hy : p y = false) :
    ∀ {l : List α} {c : ℕ}, l[c]? = some x → (l.set c y).find? p = l.find? p
  | _ :: _, 0, h => by cases h; simp [hx, hy]
  | u :: l, c + 1, h => by simp only [List.set_cons_succ, List.find?_cons, find_set hx hy (l := l) (c := c) h]
section
variable (J : Joins z z' no c b b₁ run) (hc : z.w.runs[c]? = some b)
include J
theorem Joins.fallen : z'.fallen = z.fallen := congrArg List.toFinset J.falls.1
theorem Joins.quiet : Quiet z.s z'.s := by
  refine ⟨fun a ha => ⟨a, J.s.1 ▸ List.mem_append_left _ ha, rfl, rfl, rfl, rfl⟩, fun x hx k of y sm e => ?_, fun n i ⟨x, hx, e⟩ => ?_⟩
  · rcases List.mem_append.1 (J.s.1 ▸ hx) with h | h
    exacts [⟨x, h, rfl, rfl, rfl, rfl⟩, absurd (List.mem_singleton.1 h ▸ e) (J.mute k of y sm)]
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true e⟩ :
      (z.s.runs.find? fun b => b.party = i ∧ b.own.1 = n).isSome)
    rw [points, points, State.sharesOf, State.sharesOf, J.s.1, List.find?_append, hy]; rfl
theorem Joins.has : Has z'.s no b.party := ⟨run, J.s.1 ▸ List.mem_append_right _ (List.mem_singleton_self _), J.new.1, J.new.2.1⟩
include hc
theorem Joins.soon : soon z' no i = soon z no i := by
  unfold Rift.soon
  by_cases h : Has z.s no i
  · rw [if_pos h, if_pos (J.quiet.has h), J.quiet.points _ _ h]
  rw [if_neg h]
  by_cases e : i = b.party
  · subst e
    have none : (z.s.runs.find? fun x => x.party = b.party ∧ x.own.1 = no) = none :=
      List.find?_eq_none.2 fun x hx q => h ⟨x, hx, of_decide_eq_true q⟩
    rw [if_pos J.has, points, State.sharesOf, J.s.1, List.find?_append, none, Option.none_or,
      List.find?_cons_of_pos (by exact decide_eq_true ⟨J.new.1, J.new.2.1⟩)]
    exact J.new.2.2
  have : masks z' no i = masks z no i := by
    unfold masks
    rw [J.fallen, J.w]
    dsimp only
    rcases z.w.committed[no]? with _ | y
    · rfl
    simp only [Option.elim]
    rw [find_set (p := fun b : PrepRun G => decide (b.party = i ∧ b.transcript.sid = some y.1)) (decide_eq_false fun q => e q.1.symm)
      (decide_eq_false fun q => e (q.1.symm.trans J.same.1)) hc]
    generalize z.w.runs.find? _ = o
    cases o <;> simp only [World.own]
  rw [if_neg, this]
  rintro ⟨x, hx, e1, e2⟩
  rcases List.mem_append.1 (J.s.1 ▸ hx) with q | q
  exacts [h ⟨x, q, e1, e2⟩, e (e1.symm.trans (List.mem_singleton.1 q ▸ J.new.1))]
theorem Joins.owed {t : Task G} (h : Owed z no t i) : Owed z' no t i := by
  by_cases e : i = b.party
  · exact .inl (e ▸ J.has)
  refine h.imp J.quiet.has fun ⟨n, y, hy, x, hx, e1, e2⟩ => ⟨n, y, J.w ▸ hy, x, ?_, e1, e2⟩
  obtain ⟨d, hd⟩ := List.getElem?_of_mem hx
  have ne : c ≠ d := fun q => e (e1.symm.trans (congrArg Run.party (Option.some.inj (hd.symm.trans (q ▸ hc)))))
  rw [J.w]
  exact List.mem_of_getElem? ((List.getElem?_set_ne ne).trans hd)
theorem Joins.capped (h : z.Capped) : z'.Capped := fun D hD => by
  have e : z'.w.runs.map (fun a => (a.party, a.transcript.task)) = z.w.runs.map fun a => (a.party, a.transcript.task) := by
    rw [J.w, List.map_set, J.same.1, J.same.2]
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_set]; split_ifs with x y
    · rw [← x, List.getElem?_map, hc]; rfl
    · exact absurd ((List.length_map _).symm ▸ (List.getElem?_eq_some_iff.1 hc).1) y
    · rfl
  let _ := Bad.of D
  refine ⟨fun t => ?_, J.falls.2 ▸ (h D (J.fallen ▸ hD)).2⟩
  have := congrArg (List.countP fun y : Party G × Task G => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1) e
  rw [List.countP_map, List.countP_map] at this
  exact this.trans_le ((h D (J.fallen ▸ hD)).1 t)
theorem Joins.fires {D} (h : ∀ x ∈ z.s.runs[m.1]?, x.own.1 = no) (f : Fires g z D k I m) : Fires g z' D k I m := by
  obtain ⟨a, of, x, sm, co, seat, te, sid, un, ow, ea⟩ := f
  obtain ⟨ha, P, f, q, tk, hd, st⟩ := (@coming_some G g _ _ (Bad.of z.fallen) ..).1 co
  obtain rfl := h a ha
  let _ := Bad.of D
  refine ⟨a, of, x, sm, (@coming_some G g _ _ (Bad.of z'.fallen) ..).2 ⟨?_, P, f, q, by rw [J.fallen, J.s.2]; exact tk, hd, st⟩, seat, te, sid,
    J.quiet.unsent un, fun i hi => J.owed hc (ow i hi), J.quiet.each (fun _ _ => (J.soon hc).symm) ea⟩
  rw [J.s.1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1, ha]
end
theorem reply_runs {r p y} (h : y ∈ (plays g z (.move (.reply c r p))).support) : y.2.falls = z.falls ∧ z.s.runs <+: y.2.s.runs := by
  let _ := Bad.of z.fallen
  have one {y' : Response G × Stand G} (h : y ∈ (PMF.pure y').support) (e : y'.2.falls = z.falls ∧ y'.2.s = z.s) :
      y.2.falls = z.falls ∧ z.s.runs <+: y.2.s.runs := by
    rw [(PMF.mem_support_pure_iff ..).1 h, e.2]; exact ⟨e.1, List.prefix_rfl⟩
  unfold plays at h
  dsimp only at h
  split at h
  · rename_i a k _ _
    obtain ⟨w, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases k with
    | ask x _ => exact x.elim
    | fail => exact one h ⟨rfl, rfl⟩
    | send f k => exact one h ⟨rfl, rfl⟩
    | done κ =>
      unfold landed at h
      dsimp only at h
      rcases hI : (heard a r (z.names c p) v).transcript.sid with _ | I <;> rw [hI] at h
      · exact one h ⟨rfl, rfl⟩
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
        exact ⟨rfl, (enter_form ..).1 ▸ List.prefix_append ..⟩
  · exact one h ⟨rfl, rfl⟩
  · exact one h ⟨rfl, rfl⟩
theorem pass_cons (l : List (Party G)) : pass I (j :: l) = match I.2.1 j with
  | some (.inl c) => .ask (.move (.reply c {} blank)) fun _ => pass I l | _ => pass I l := rfl
theorem pass_any (l : List (Party G)) : ∀ (z : Stand G) b, ∀ y ∈ (lawWith (flags g) (pass I l) ((z, ()), b)).support,
    y.2.1.1.falls = z.falls ∧ z.s.runs <+: y.2.1.1.s.runs := by
  induction l with
  | nil => intro z b y hy; rw [mem_ret hy]; exact ⟨rfl, List.prefix_rfl⟩
  | cons j l ih =>
    intro z b y hy
    rw [pass_cons] at hy
    split at hy
    · obtain ⟨r, hr, hy⟩ := mem_ask hy
      exact ⟨(ih _ _ y hy).1.trans (reply_runs hr).1, (reply_runs hr).2.trans (ih _ _ y hy).2⟩
    · exact ih _ _ y hy
variable (g k I m a) in
structure Armed (F : Finset (Party G)) (z : Stand G) : Prop where
  fallen : z.fallen = F
  reach : Reach g z
  capped : z.Capped
  whole : ¬ BrokenAt F z.s
  fires : Fires g z F k I m
  run : z.s.runs[m.1]? = some a
theorem Armed.facts {F} (h : Armed g k I a m F z) : (ids z)[a.own.1]? = some I ∧ a.transcript.task = I.1 ∧
    ∀ j ∈ I.1.testers \ F, Owed z a.own.1 I.1 j := by
  obtain ⟨a', of, x, sm, co, -, te, sid, -, ow, -⟩ := h.fires
  obtain rfl := Option.some.inj (((@coming_some G g _ _ (Bad.of z.fallen) ..).1 co).1.symm.trans h.run)
  obtain ⟨J, s⟩ := h.reach.book.seat a' (List.mem_of_getElem? h.run)
  obtain rfl := Option.some.inj ((s.sid te).symm.trans sid)
  exact ⟨s.id, s.test te, s.test te ▸ ow⟩
theorem pass_all (fit : G.Fit) {F} (l : List (Party G)) (hl : ∀ j ∈ l, j ∈ I.1.receivers \ F) : ∀ (z : Stand G) b, Armed g k I a m F z →
    ∀ y ∈ (lawWith (flags g) (pass I l) ((z, ()), b)).support,
      y.2.2 = b ∧ Armed g k I a m F y.2.1.1 ∧ ∀ j, Has z.s a.own.1 j ∨ j ∈ l → Has y.2.1.1.s a.own.1 j := by
  induction l with
  | nil => intro z b h y hy; rw [mem_ret hy]; exact ⟨rfl, h, fun j e => e.resolve_right nofun⟩
  | cons j l ih =>
    intro z b h y hy
    have hj := hl j List.mem_cons_self
    obtain ⟨id, -, ow⟩ := h.facts
    obtain ⟨c, x, e, hc, rfl, sx, go⟩ := step_pass fit h.reach id (h.fallen ▸ hj)
    rw [pass_cons, e] at hy
    obtain ⟨r, hr, hy⟩ := mem_ask hy
    have ih := ih fun i hi => hl i (List.mem_cons_of_mem _ hi)
    rcases go r hr with ⟨w, same⟩ | ⟨b₁, run, J⟩
    · rw [same, flag_same rfl] at hy
      obtain ⟨e1, e2, e3⟩ := ih z b h y hy
      refine ⟨e1, e2, fun i hi => e3 i (hi.elim .inl fun q => (List.mem_cons.1 q).imp_left fun q : i = x.party => q ▸ ?_)⟩
      have t : I.1.testers = I.1.receivers := if_neg (ne_empty_of_mem (mem_sdiff.1 hj).1)
      refine (ow _ (t ▸ hj)).resolve_right fun ⟨_, u, hu, x', hx', p1, p2, p3⟩ => ?_
      have : u.1 = I := by
        rw [ids, List.getElem?_map, show z.w.committed[a.own.1]? = some u from hu] at id
        exact Option.some.inj id
      let _ := Bad.of z.fallen
      obtain rfl := named_unique h.reach.book.tidy.tidy.named hx' (List.mem_of_getElem? hc) p1 (by rw [p2]; rfl) (by rw [p2, this, sx])
      rw [w] at p3; cases p3
    · rw [flag_same (by rw [J.w])] at hy
      obtain ⟨e1, e2, e3⟩ := ih r.2 b ⟨J.fallen.trans h.fallen, h.reach.step (went_of hr), J.capped hc h.capped,
        fun q => h.whole (@Quiet.broken G _ _ (Bad.of F) J.quiet q), J.fires hc (fun x q => by cases q.symm.trans h.run; rfl) h.fires, by
          rw [J.s.1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h.run).1, h.run]⟩ y hy
      exact ⟨e1, e2, fun i hi => e3 i (hi.elim (fun q => .inl (J.quiet.has q)) fun q => (List.mem_cons.1 q).imp_left fun q : i = x.party => q ▸ J.has)⟩
end Fill
open Fill in
theorem fills : Fills := fun G g z b I P y hy => by
  obtain ⟨fl, l, pre⟩ := pass_any _ z b y hy
  refine ⟨congrArg List.toFinset fl, fun k m lt ⟨a, ha, h⟩ => ⟨a, by rwa [← pre, Option.mem_def, List.getElem?_append_left lt] at ha, h⟩,
    fun k _ m fit re hP cap un f => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, z.s.runs[m.1]? = some a :=
    let ⟨a, _, _, _, co, _⟩ := f; ⟨a, ((@coming_some G g _ _ (Bad.of z.fallen) ..).1 co).1⟩
  obtain ⟨e, A, has⟩ := pass_all fit P.toList (fun j hj => hP ▸ mem_toList.1 hj) z b ⟨rfl, re, cap, un, f, ha⟩ y hy
  obtain ⟨-, task, owed⟩ := A.facts
  obtain ⟨a', of, x, sm, co, seat, te, sid, uns, -, ea⟩ := A.fires
  rw [A.fallen] at co
  let _ := Bad.of z.fallen
  obtain rfl := Option.some.inj ((coming_some.1 co).1.symm.trans A.run)
  have all : ∀ j ∈ a'.transcript.task.testers \ G.corrupt, Has y.2.1.1.s a'.own.1 j := fun j hj => by
    rw [corrupt_of, task] at hj
    refine (owed j hj).elim id fun q => has j (.inr (mem_toList.2 ?_))
    rwa [hP, ← show I.1.testers = I.1.receivers from if_neg q.1]
  exact ⟨e, A.capped, A.whole, a', of, x, sm, co, by rwa [corrupt_of], te, sid, uns, all,
    Quiet.each ⟨fun a ha => ⟨a, ha, rfl, rfl, rfl, rfl⟩, fun a ha _ _ _ _ _ => ⟨a, ha, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
      (fun j hj => if_pos (all j hj)) ea⟩
end MoulinHelped.Adaptive.Rift
