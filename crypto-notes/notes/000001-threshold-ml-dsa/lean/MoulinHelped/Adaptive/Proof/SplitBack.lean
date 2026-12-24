import MoulinHelped.Adaptive.Proof.SplitBackSoon
import MoulinHelped.Adaptive.Proof.WrapLazy
import MoulinHelped.Adaptive.Proof.CheckTopB
/-! # A miss that is decided after a move was decided before it, or the move decides it -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart
open MoulinHelped.Adaptive.Tags (land)
open MoulinHelped.Adaptive.Chk (pick)
variable {G : Setup} {g : Oracles} {z z' : Stand G} {s s' : State G} {I : SessionId G} {D : Finset (Party G)} {k : ℕ}

/-- No step of a test is new. -/
def Old (s s' : State G) : Prop := ∀ b ∈ s'.runs, Testing b → ∀ k of x sm, Sent b k of x sm → ∃ a ∈ s.runs, From a b ∧ Sent a k of x sm
theorem Old.refl (s : State G) : Old s s := fun b hb _ _ _ _ _ h => ⟨b, hb, .refl b, h⟩
theorem Signed.old (h : Signed (¬ Testing ·) s s') : Old s s' := fun b hb t _ _ _ _ e => by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hb
  exact (h.runs n b hn).elim (fun x => ⟨b, List.mem_of_getElem? x, .refl b, e⟩) fun ⟨a, _, nt, f⟩ => absurd (f.testing.1 t) nt
theorem old_enter (e : Entry G) (s : State G) (u : Vals) : Old s (enterOf g e s u).2 := fun b hb t k of x sm h => by
  rw [(enter_form e s u).1] at hb
  rcases List.mem_append.1 hb with m | m
  · exact ⟨b, m, .refl b, h⟩
  obtain rfl := List.mem_singleton.1 m
  replace t := (from_ended ..).testing.1 t
  obtain ⟨y, hy, st⟩ := h
  obtain ⟨j, ⟨q, past⟩, no, of', told, out⟩ := e
  cases q
  · cases List.mem_singleton.1 hy; cases st
  · exact absurd rfl t
  · cases List.mem_singleton.1 hy; cases st
theorem landed_ends {w : World G} {c a q y} (h : y ∈ (landed g z w c a q).support) :
    y.2.opened = z.opened ∧ (y.2.s = z.s ∨ ∃ e u, y.2.s = (enterOf g e z.s u).2) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, .inl rfl⟩
  | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, .inl rfl⟩
  | done κ =>
    unfold landed at h
    dsimp only at h
    rcases hI : a.transcript.sid with _ | I <;> rw [hI] at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, .inl rfl⟩
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨rfl, .inr ⟨_, u, rfl⟩⟩
/-- The log of openings grows, and a step of a test goes out on a reply alone. -/
theorem plays_kind {x : Act G} {y} (h : y ∈ (plays g z x).support) : z.opened <+: y.2.opened ∧
    ((Book z → Old z.s y.2.s) ∨ ∃ c r p, shotOf x = some (c, r, p) ∧ y.2 = { z with s := (@nextOf G g (Bad.of z.fallen) z.s c r p).2 }) := by
  let _ := Bad.of z.fallen
  have same : z.opened <+: z.opened := List.prefix_rfl
  have held (B : Book z) (a) (ha : a ∈ z.s.runs) (p) (e : a.result = some (some p)) : ¬ Testing a := fun t => (B.bare a ha t).1 p e
  have one {β : Type} {E : Prop} {y y' : β × Stand G} (h : y ∈ (PMF.pure y').support) (o : y'.2.opened = z.opened) (e : y'.2.s = z.s) :
      z.opened <+: y.2.opened ∧ ((Book z → Old z.s y.2.s) ∨ E) := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨o ▸ same, .inl fun _ => e ▸ .refl _⟩
  match x with
  | .fall j =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    split_ifs
    · refine ⟨same, .inl fun _ b hb _ k of x sm e => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      refine ⟨a, ha, ?_⟩
      split_ifs at e ⊢ <;> exact ⟨⟨rfl, rfl, rfl, List.suffix_rfl⟩, e⟩
    · exact ⟨same, .inl fun _ => .refl _⟩
  | .move (.start j t) => refine one h ?_ ?_ <;> split_ifs <;> rfl
  | .move .look => exact one h rfl rfl
  | .move (.abort c) => refine one h ?_ ?_ <;> cases z.w.runs[c]? <;> rfl
  | .move (.reply c r p) =>
    unfold plays at h
    dsimp only at h
    split at h
    · obtain ⟨w, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨o, e | ⟨e, u, es⟩⟩ := landed_ends h
      exacts [⟨o ▸ same, .inl fun _ => e ▸ .refl _⟩, ⟨o ▸ same, .inl fun _ => es ▸ old_enter e z.s u⟩]
    · exact one h rfl rfl
    · exact one h rfl rfl
  | .move (.online (.ora _)) => exact one h rfl rfl
  | .move (.online .look) => exact one h rfl rfl
  | .move (.online (.peek ..)) => exact one h rfl rfl
  | .move (.online (.next c r p)) => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨same, .inr ⟨c, r, p, rfl, rfl⟩⟩
  | .move (.online (.sign c ts msg)) =>
    obtain rfl := (PMF.mem_support_pure_iff ..).1 h
    exact ⟨List.prefix_append .., .inl fun B => (signs_open (held B) c ts msg).old⟩
  | .move (.online (.fastSign c ts msg v)) =>
    change y ∈ (fourOf g z c ts msg v).support at h
    unfold fourOf at h
    rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at h
    · exact one h rfl rfl
    rcases hp : a.result with _ | _ | pool <;> simp only [hp] at h
    · exact one h rfl rfl
    · exact one h rfl rfl
    split_ifs at h
    · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨List.prefix_append .., .inl fun B => (signs_short (held B) B.short (.opens c a pool ts msg _ ha hp (brief_briefly hu))).old⟩
    · exact one h rfl rfl
  | .move (.online (.fastNext c r v)) =>
    change y ∈ (onwardOf g z c r v).support at h
    unfold onwardOf at h
    split at h
    · rename_i a q ha hq
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨same, .inl fun B => (signs_short (held B) B.short (.goes c a q r _ ha (mem_of_lookup hq) (brief_briefly hu))).old⟩
    · exact one h rfl rfl
theorem caps : Caps := fun G g x z r hr D h => by
  have roles : Wrap.roles z.w <+: Wrap.roles r.2.w := by
    rcases (went_of hr).steps with ⟨j, -, e⟩ | s
    · simp only [e, Wrap.roles, Stand.without, List.map_map]
      exact List.prefix_rfl
    · exact @Wrap.roles_step G (Bad.of z.fallen) _ _ s.2
  let _ := Bad.of D
  refine ⟨fun t => le_trans ?_ (h.1 t), le_trans ?_ h.2⟩
  · have c (w : World G) : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
        (Wrap.roles w).countP fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1 := by rw [List.countP_map]; rfl
    rw [c, c]; exact roles.sublist.countP_le
  · obtain ⟨l, e⟩ := (plays_kind hr).1
    rw [← e, List.filter_append, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
/-- A step that is new after a reply is the step that was coming. -/
theorem sent_next [Bad] {c r p} {b : OnlineRun G} {of x sm} (hb : b ∈ (nextOf g s c r p).2.runs) (h : Sent b k of x sm) :
    ∃ a ∈ s.runs, From a b ∧ (Sent a k of x sm ∨ coming g s (c, r, p) = some (a, .tag k of x sm)) := by
  rcases (next_form (g := g) s c r p).2 with e | ⟨a, ha, e | ⟨P, tk, e⟩⟩ <;> rw [e] at hb
  · exact ⟨b, hb, .refl b, .inl h⟩
  all_goals rcases List.mem_or_eq_of_mem_set hb with hb | rfl
  · exact ⟨b, hb, .refl b, .inl h⟩
  · exact ⟨a, List.mem_of_getElem? ha, from_took a r, .inl h⟩
  · exact ⟨b, hb, .refl b, .inl h⟩
  refine ⟨a, List.mem_of_getElem? ha, (from_took a r).trans (from_ended ..), ?_⟩
  obtain ⟨y, hy, st⟩ := h
  rcases ended_log (g := g) (a.took r) P with l | ⟨f, q, hd, l⟩ <;> rw [l] at hy
  · exact .inl ⟨y, hy, st⟩
  rcases List.mem_cons.1 hy with rfl | hy
  exacts [.inr (coming_iff.2 ⟨ha, P, f, q, tk, hd, st⟩), .inl ⟨y, hy, st⟩]
theorem testers_new {t : Task G} (h : t.receivers ≠ ∅) : t.testers = t.receivers := if_neg h
/-- What the parties outside D are owed after a move, and the miss on their points, go back over the move. -/
theorem rest_back (fit : G.Fit) (B : Book z) (w : Went g z z') (sub : z'.fallen ⊆ D) {a : OnlineRun G} (ha : a ∈ z.s.runs) (t : Testing a)
    (came : a.transcript.task.receivers = ∅ → ∀ j ∈ a.transcript.task.testers \ D, Has z'.s a.own.1 j → Has z.s a.own.1 j) {of x sm}
    (owed : ∀ j ∈ a.transcript.task.testers \ D, Owed z' a.own.1 a.transcript.task j)
    (each : @Each G (Bad.of D) z'.s k a.transcript.task (soon z' a.own.1) of x sm) :
    (∀ j ∈ a.transcript.task.testers \ D, Owed z a.own.1 a.transcript.task j) ∧
      @Each G (Bad.of D) z.s k a.transcript.task (soon z a.own.1) of x sm := by
  have gr := (grown G g).1 z z' w
  obtain ⟨I, S⟩ := B.seat a ha
  have both (j) (hj : j ∈ a.transcript.task.testers \ D) : Owed z a.own.1 a.transcript.task j ∧ soon z' a.own.1 j = soon z a.own.1 j := by
    by_cases ne : a.transcript.task.receivers = ∅
    · have p := came ne j hj ((owed j hj).resolve_right fun c => c.1 ne)
      exact ⟨.inl p, by rw [soon, soon, if_pos p, if_pos (gr.has p), gr.points _ j p]⟩
    · have m : j ∈ I.1.receivers := S.test t ▸ testers_new ne ▸ (mem_sdiff.1 hj).1
      have up : j ∉ z'.fallen := fun c => (mem_sdiff.1 hj).2 (sub c)
      exact ⟨owed_back fit B w S.id m up ne (owed j hj), soon_step fit B w S.id m up⟩
  exact ⟨fun j hj => (both j hj).1, Each.mono (b := Bad.of D) (b' := Bad.of D) rfl (fun j hj => (both j (honestFor_of D _ ▸ hj)).2) subset_rfl
    (fun _ _ _ => BornAt.grows gr) each⟩
theorem backs : Backs := by
  intro G g x z fit R r hr D k _ sub _ N ⟨a', ha', seat, test, of, y, sm, sent, same, owed, each⟩
  have B := R.book
  have w := went_of hr
  have B' := B.step w
  have gr := (grown G g).1 z r.2 w
  by_cases un : ∃ a ∈ z.s.runs, a.party ∈ a'.transcript.task.testers \ D ∧ a.own.1 = a'.own.1 ∧ ∃ of x sm, Sent a k of x sm
  · obtain ⟨a, ha, sa, na, of', y', sm', h⟩ := un
    have up {b} (hb : b ∈ z.s.runs) (sb : b.party ∈ a'.transcript.task.testers \ D) (nb : b.own.1 = a'.own.1) {of' y' sm'} (h : Sent b k of' y' sm') :
        b.transcript.task = a'.transcript.task ∧ (of', y', sm') = (of, y, sm) := by
      obtain ⟨b', hb', e1, e2, e3, e4⟩ := gr.runs b hb
      obtain ⟨u, hu, st⟩ := h
      exact ⟨e3.symm.trans (B'.task ha' hb' (e2.trans nb)), same b' hb' (e1 ▸ sb) (e2.trans nb) _ _ _ ⟨u, e4 hu, st⟩⟩
    obtain ⟨tk, e⟩ := up ha sa na h
    obtain ⟨rfl, rfl, rfl⟩ : of' = of ∧ y' = y ∧ sm' = sm := by simpa only [Prod.mk.injEq] using e
    have ta : Testing a := by unfold Testing; rw [tk]; exact test
    rw [← tk, ← na] at owed each
    rw [← tk] at sa
    have := rest_back fit B w sub ha ta (fun ne j hj _ => @Nice.came G (Bad.of D) _ N a ha (by rw [corrupt_of]; exact (mem_sdiff.1 sa).2) ta ne
      k _ _ _ h j (by rwa [corrupt_of])) owed each
    exact .inl ⟨a, ha, sa, ta, _, _, _, h, fun b hb sb nb _ _ _ e => (up hb (tk ▸ sb) (nb.trans na) e).2, this.1, this.2⟩
  have old {a} (ha : a ∈ z.s.runs) (f : From a a') : ¬ Sent a k of y sm := fun h => un ⟨a, ha, f.party ▸ seat, f.no.symm, _, _, _, h⟩
  obtain ⟨c, r', p, hx, e⟩ := (plays_kind hr).2.resolve_left fun o => let ⟨_, ha, f, h⟩ := o B a' ha' test _ _ _ _ sent; old ha f h
  rw [e] at ha'
  obtain ⟨a, ha, f, h⟩ := @sent_next G g _ _ (Bad.of z.fallen) _ _ _ _ _ _ _ ha' sent
  have ta := f.testing.1 test
  obtain ⟨I, S⟩ := B.seat a ha
  rw [f.task, f.no] at owed each un
  rw [f.task, f.party] at seat
  have := rest_back fit B w sub ha ta (fun _ j _ p => ((B.turn w).has p).elim id fun ⟨c, _, _, _, _, _, _, _, P, _⟩ => ?_) owed each
  · exact .inr ⟨I, _, hx, a, _, _, _, h.resolve_left (old ha f), seat, ta, S.sid ta,
      fun b hb sb nb of x sm s => un ⟨b, hb, honestFor_of D _ ▸ sb, nb, of, x, sm, s⟩, this.1, this.2⟩
  · have old := P.old.1
    have new := congrArg (·[c]?) P.runs
    simp only [e, List.getElem?_set_self (List.getElem?_eq_some_iff.1 old).1, old, Option.some.injEq] at new
    have := P.old.2
    rw [new, P.kept.2.1] at this
    cases this
theorem testers_of {t : Task G} (h : ¬ t matches .batch ..) (ok : t.Ok) : t.testers = G.members (land t) := by
  rcases t with ρ | _ | ⟨S, key, ρ⟩
  exacts [if_pos rfl, absurd rfl h, if_neg ok.2.2.2.2.2.ne_empty]
theorem narrows : Narrows := by
  intro G g z D k I m fit R op ⟨a, of, x, sm, c, seat, test, sid, un, owed, each⟩
  have B := R.book
  have ha := List.mem_of_getElem? (@coming_iff G g _ (Bad.of z.fallen) _ _ _ |>.1 c).1
  obtain ⟨J, S⟩ := B.seat a ha
  obtain rfl : J = I := Option.some.inj ((S.sid test).symm.trans sid)
  have tk := S.test test
  have T : a.transcript.task.testers = G.members (land J.1) := tk ▸ testers_of test (tk ▸ S.ok B.tidy)
  obtain ⟨i, hi, pk⟩ := Chk.Top.pick_all (C := G.members (land J.1) ∩ D) ⟨_, T ▸ (mem_sdiff.1 seat).1⟩ inter_subset_left (op.2.1 _)
  have sub : z.fallen ∪ pick G i (land J.1) ⊆ D := pk ▸ union_subset op.1 inter_subset_right
  have e : a.transcript.task.testers \ D = a.transcript.task.testers \ (z.fallen ∪ pick G i (land J.1)) := by
    refine subset_antisymm (sdiff_subset_sdiff subset_rfl sub) fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hj
    exact mem_sdiff.2 ⟨h1, fun d => h2 (mem_union_right _ (pk ▸ mem_inter.2 ⟨T ▸ h1, d⟩))⟩
  have e' : honestFor (Bad.of D) a.transcript.task = honestFor (Bad.of (z.fallen ∪ pick G i (land J.1))) a.transcript.task := by
    rw [honestFor_of, honestFor_of, e]
  exact ⟨i, hi, ⟨subset_union_left, op.2.1.mono sub, fun D' h => op.2.2 D' (h.trans sub)⟩, a, of, x, sm, c, e ▸ seat, test, sid,
    (unsent_congr e').1 un, e ▸ owed, Each.mono e' (fun _ _ => rfl) (by rwa [corrupt_of, corrupt_of]) (fun _ _ _ => id) each⟩
end MoulinHelped.Adaptive.Rift
