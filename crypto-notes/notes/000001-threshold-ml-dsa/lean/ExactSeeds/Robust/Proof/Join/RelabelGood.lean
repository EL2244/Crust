import ExactSeeds.Robust.Proof.Join.RelabelHost
/-! # Each call keeps the books of the parties in step with the ideal world of batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Label
open Classical Finset Function Common Setup Engine
open SlotBatch.Joined.Proof.Label
open Robust.Proof (quiet_talk)
open SlotRuns.Proof.Hop (quiet_bind)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {hid : G.Streams}
  {streams : J.State → G.H → G.Streams} {st : J.State}

/-- The books fit the last state, which keeps passes and runs of the first. -/
abbrev Step (t : Low J h) (st : J.State) (t' : Low J h) : Prop := Good st (func t'.2) ∧ Grows (func t.2) (func t'.2)
/-- The call is neither for an account nor for an answer. -/
def Usual : J.Calls → Prop | .inr (.account ..) | .inr (.answer ..) => False | _ => True

section Parts
variable {t t' : Low J h} {i : G.H} {b : ℕ} {B B' : J.Book}
theorem stop (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) (q : Step t st t') {out}
    (o : ∀ o, out = some o → ∃ y, First (func t'.2) B.rid (o.digest, y)) : Post (ends H a s st i b B out) t' (Step t) :=
  (ends_good q.1 w e o t').mono fun _ _ p => by rw [Step, p.2]; exact ⟨p.1, q.2⟩
theorem keep (w : (st.party i).mind.joined b = some true) (e : (st.party i).books[b]? = some B) (q : Step t st t')
    (k : B'.run = B.run ∧ B'.rid = B.rid ∧ B'.out = B.out) : Step t (st.put i { st.party i with books := (st.party i).books.set b B' }) t' := by
  obtain ⟨-, B₀, e', n⟩ := (q.1.fine i).waits b w
  obtain rfl : B = B₀ := Option.some.inj (e.symm.trans e')
  exact ⟨q.1.put ((q.1.fine i).set w e k.1 k.2.1 (fun o p => nomatch n.symm.trans (k.2.2.symm.trans p)) (.refl _) fun _ => k.2.2.trans n), q.2⟩
variable (c : Good st (func t.2))
include c
theorem no {y : J.Answer} : Post (pure (y, st) : J.Code (J.Answer × J.State)) t fun y => Step t y.2 := post_pure ⟨c, .refl _⟩
theorem calm (z) (n : ∀ i, z ≠ .inr (.draw i)) : Post (engine z) t fun _ => Step t st :=
  (post_engine (leaves_and (watch_grows t.2 z) (watch_count t.2 z n))).mono fun _ _ q => ⟨c.grow q.1 q.2, q.1⟩
theorem act {x} (p : Plain (Has (st.party i).books) (mem (st.party i).books (st.party i).notes) i x) :
    Post (acts H a s streams st i x) t fun y => Step t y.2 :=
  (post_still (still_acts x) (acts_good c p)).mono fun _ _ q => by rw [Step, q.2]; exact ⟨q.1, .refl _⟩
theorem book {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).books[b]? = some B → Post (k B) t fun y => Step t y.2) :
    Post ((st.party i).books[b]?.elim (pure (.refused, st)) k) t fun y => Step t y.2 := by
  rcases e : (st.party i).books[b]? with _ | B
  exacts [no c, hk B e]
theorem wait {k : J.Book → J.Code (J.Answer × J.State)} (hk : ∀ B, (st.party i).mind.joined b = some true →
    (st.party i).books[b]? = some B → Post (k B) t fun y => Step t y.2) :
    Post (if (st.party i).mind.joined b = some true then (st.party i).books[b]?.elim (pure (.refused, st)) k else pure (.refused, st))
      t fun y => Step t y.2 := by
  split_ifs with w
  exacts [book c fun B => hk B w, no c]
theorem draw_good : Post (Setup.host H a s hid streams (.inr (.draw i)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine post_seq (post_engine (leaves_and (watch_grows t.2 _) (watch_draw t.2 (J.holder i)))) fun y t' q => ?_
  obtain ⟨g, _ | z, rfl, e⟩ := q
  · exact post_pure ⟨c.grow g e, g⟩
  · have e : (func t'.2).count = update (func t.2).count (J.holder i) ((func t.2).count (J.holder i) + 1) := e
    refine post_pure ⟨⟨g.apart c.apart, fun j => ?_⟩, g⟩
    by_cases p : j = i
    · subst p
      have k := c.fine j
      simp only [Setup.State.put, update_self]
      exact ⟨by rw [e, update_self, k.salts], fun B m => g.owns _ _ _ (k.owns B m),
        fun B m o p => (k.passed B m o p).imp fun _ => g.first _ _, k.waits, k.tags⟩
    · simp only [Setup.State.put, update_of_ne p]
      exact (c.fine j).grow g (by rw [e, update_of_ne (J.holder.injective.ne p)])
theorem start_good (x) : Post (Setup.host H a s hid streams (.inr (.start i x)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  rcases J.request x _ _ with _ | r
  · exact no c
  refine post_seq (post_still (still_rules ..) (rules_join H a s i _ _ _)) fun y t' q => ?_
  obtain ⟨T, w⟩ := t
  obtain ⟨T', w'⟩ := t'
  obtain ⟨k, rfl : w' = w⟩ := q
  split
  swap
  · exact post_pure ⟨c, .refl _⟩
  refine post_seq (post_engine (leaves_and (leaves_and (watch_grows w' _) (watch_count w' _ fun _ => nofun))
    (watch_start w' (J.holder i) x ()))) fun z t'' q => ?_
  have c' := c.grow q.1.1 q.1.2
  split
  swap
  · exact post_pure ⟨c', q.1.1⟩
  rename_i rid m
  have p := c'.fine i
  refine post_pure ⟨c'.put ⟨p.salts, fun B e => ?_, fun B e => ?_, fun b e => ?_,
    p.tags.mono fun _ ⟨B, m, g⟩ => ⟨B, List.mem_append_left _ m, g⟩⟩, q.1.1⟩
  · rcases List.mem_append.1 e with e | e
    · exact p.owns B e
    · obtain rfl := List.mem_singleton.1 e
      exact (c.fine i).salts ▸ q.2 rid m rfl
  · rcases List.mem_append.1 e with e | e
    · exact p.passed B e
    · obtain rfl := List.mem_singleton.1 e
      nofun
  · refine ⟨k.2 rfl, ?_⟩
    rcases k.1 b e with rfl | e
    · exact ⟨_, List.getElem?_concat_length, rfl⟩
    · obtain ⟨-, B, e, n⟩ := p.waits b e
      exact ⟨B, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e], n⟩
theorem ready_good (y) : Post (Setup.host H a s hid streams (.inr (.ready i b y)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine wait c fun B w e => post_seq (calm c _ fun _ => nofun) fun _ t' q => ?_
  split
  swap
  · exact post_pure q
  refine post_seq (post_engine (leaves_and (leaves_and (watch_grows t'.2 _) (watch_count t'.2 _ fun _ => nofun))
    (watch_result t'.2 (J.holder i) B.run))) fun out t'' p => ?_
  have q' : Step t st t'' := ⟨q.1.grow p.1.1 p.1.2, q.2.trans p.1.1⟩
  split
  swap
  · exact post_pure q'
  refine post_map (stop w e q' fun o k => ?_)
  exact (((q.1.fine i).owns B (List.mem_of_getElem? e)).passed (p.2 o (congrArg _ k))).imp fun _ => p.1.1.first _ _
theorem round_good (y) : Post (Setup.host H a s hid streams (.inr (.round i b y)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine wait c fun B w e => post_seq (calm c _ fun _ => nofun) fun m t' q => ?_
  split
  exacts [post_map (stop w e q nofun), post_pure (keep w e q (hears_same ..))]
theorem root_good (y) : Post (Setup.host H a s hid streams (.inr (.root i b y)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine wait c fun B w e => post_seq (calm c _ fun _ => nofun) fun m t' q => ?_
  split
  exacts [post_map (stop w e q nofun), post_pure (keep w e q ⟨rfl, rfl, rfl⟩)]
theorem list_good (y) : Post (Setup.host H a s hid streams (.inr (.list i b y)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine wait c fun B w e => post_seq (calm c _ fun _ => nofun) fun m t' q => ?_
  split
  exacts [post_map (stop w e q nofun), post_pure (keep w e q ⟨rfl, rfl, rfl⟩)]
theorem opens_good : Post (Setup.host H a s hid streams (.inr (.opens i b)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  refine book c fun B e => post_seq (calm c _ fun _ => nofun) fun m t' q => ?_
  split
  swap
  · exact post_pure q
  refine post_map ?_
  split_ifs with w
  exacts [stop w e q nofun, post_pure q]
theorem fix_good (x y z k) : Post (Setup.host H a s hid streams (.inr (.fix x y z k)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  split_ifs
  · exact post_map ((calm c (.inr (.fix x y)) fun _ => nofun).mono fun _ _ q => ⟨⟨q.1.apart, q.1.fine⟩, q.2⟩)
  · exact no c
theorem run_good (r) : Post (Setup.host H a s hid streams (.inr (.run i r)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  rcases e : own (st.party i).books r with _ | x
  · exact no c
  · simp only [Option.elim]
    split_ifs
    exacts [act c (x := .start i x r.lays) ⟨rfl, own_found e⟩, no c]
theorem audit_good (l) : Post (Setup.host H a s hid streams (.inr (.audit i l)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  rcases l.mapM (item (st.party i).books) with _ | x
  exacts [no c, act c (x := .audit i x) rfl]
theorem items_good (x) : (Post (Setup.host H a s hid streams (.inr (.closeAttempt i x)) st) t fun y => Step t y.2) ∧
    ∀ k, Post (Setup.host H a s hid streams (.inr (.drop i k x)) st) t fun y => Step t y.2 := by
  simp only [Setup.host]
  rcases item (st.party i).books x with _ | x
  exacts [⟨no c, fun _ => no c⟩, ⟨act c (x := .plain (.closeAttempt i x)) trivial, fun k => act c (x := .plain (.drop i k x)) trivial⟩]
end Parts

/-- Each such call keeps the books in step with the functionality. -/
theorem host_good (x : J.Calls) (u : Usual x) (t : Low J h) (c : Good st (func t.2)) :
    Post (Setup.host H a s hid streams x st) t fun y => Step t y.2 := by
  rcases x with (z | z | z) | x
  · exact post_map (calm c _ fun _ => nofun)
  iterate 2
    exact post_map ((post_still (P := fun _ => True) (Prog.Calls.call_zero rfl _) (leaves_all (fun _ => trivial) _)).mono
      fun _ _ q => by rw [Step, q.2]; exact ⟨c, .refl _⟩)
  cases x
  case account | answer => exact u.elim
  case draw => exact draw_good c
  case start => exact start_good c _
  case root => exact root_good c _
  case list => exact list_good c _
  case round => exact round_good c _
  case ready => exact ready_good c _
  case opens => exact opens_good c
  case fix => exact fix_good c _ _ _ _
  case run => exact run_good c _
  case audit => exact audit_good c _
  case closeAttempt => exact (items_good c _).1
  case drop => exact (items_good c _).2 _
  case pads i b r | entry i b => exact book c fun B e => post_map (calm c _ fun _ => nofun)
  case fail i b => exact wait c fun B w e => post_map (stop w e ⟨c, .refl _⟩ nofun)
  case approve i m => exact act c (x := .plain (.approve i m)) trivial
  case reply i au n e root list => exact act c (x := .reply i au n e root list) rfl
  case closeRun i n => exact act c (x := .plain (.closeRun i n)) rfl
  case restart i => exact act c (x := .plain (.restart i)) rfl
/-- So does each call of the parties with simulated accounts. -/
theorem quiet_good (x : J.Calls) (q : Quiet J) (t : Low J h) (c : Good q.st (func t.2)) :
    After (world J h) (quiet H a s streams x q) t fun y => Step t y.2.st := by
  rcases x with z | x
  · exact post_map (post_via (host_good (.inl z) trivial t c))
  cases x
  case account j l =>
    have k := account_still (J := J) (o := Sum.isLeft) (ask := oracle') (fun _ => Prog.Calls.call_zero rfl _) (a, image a.2 s) (q.st.party j).books
      (q.st.party j).notes j l (prove := fun g S => RobustTools.Checks.talk S (fun r g e => oracle' (.fold r g e))
        (fun t => sample (RobustTools.Accounting.drawn S t)) (RobustTools.Checks.depth S + 2) g [])
      fun _ _ => quiet_talk _ (fun _ _ _ => Prog.Calls.call_zero rfl _) (fun _ => .sample _ _) _ _ _
    refine post_via (post_map ((post_still k.1 k.2).mono fun y _ e => ?_))
    have p := c.fine j
    rw [Step, e.2]
    exact ⟨c.put ⟨p.salts, p.owns, p.passed, p.waits, e.1.1 ▸ e.1.2 ▸ p.tags⟩, .refl _⟩
  case answer l y =>
    refine (world_still (P := fun r : J.Answer × Quiet J => r.2.st = q.st) ?_ ?_).mono fun _ _ e => by
      rw [Step, e.1, e.2]; exact ⟨c, .refl _⟩
    all_goals
      simp only [quiet]
      split
    · exact .ite (quiet_bind (Prog.Calls.call_zero rfl _) fun _ => .ite (fun _ => trivial) trivial) trivial
    · trivial
    · refine leaves_ite (leaves_seq.2 (leaves_all (fun _ => leaves_ite ?_ ?_) _)) ?_
      exacts [fun _ => rfl, rfl, rfl]
    · rfl
  all_goals exact post_map (post_via (host_good _ (by trivial) t c))
end ExactSeeds.Robust.Join.Proof.Label
