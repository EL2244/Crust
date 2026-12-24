import ExactSeeds.Prep.Proof.KeyDrawsOuter
/-! # Each call of the environment keeps the notes in step -/
noncomputable section
namespace ExactSeeds.Prep.Key.Draws
open Classical Finset Function Common KeyBatch
open SeedEngine (Setting)
open SeedEngine.Setting (put User Adv Both Hash Call acts front frontBy simulatorBy)
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching} {L : Reading G} {A : Rho → Mat} {c g : ℕ}
  {K : Link G c g} {when : G.Place → ℕ} {seed : ℕ} {w : Seen G} {S : Finset G.Name} {u : Book G c g × Low G} {s : G.Sim} {D : G.Draw}
  (hK : ∀ P, K.seed P = seed) (hX : ∀ x y, X.parse x = some y → y.prog.round = when ∧ seed ≤ y.prog.last + 1)
  (hm : Mirrors when seed w s.runs) (h : Fit when seed w S u)
include hm h
theorem join_walk (i n y) : Walk (Allowed when seed w) (Setting.simulator X M (.join i n y) s) fun r => Mirrors when seed w r.2.runs := by
  simp only [Setting.simulator]
  split
  next C e =>
    obtain ⟨a, b, d, f⟩ := hm i n C (.inl e)
    split
    · refine .ite (fun _ => (Walk.call (by trivial)).bind fun _ _ => (sends_walk allowed_calm _ _ _ _ _ _
        (allowed_show h a (Nat.succ_le_succ b) d)).mono ?_) fun _ => ((fails_walk allowed_calm ..).mono fun _ e => e ▸ hm.over i n).map
      rintro o ⟨-, C', e, req, view⟩
      exact e ▸ hm.put (fun _ _ _ => ⟨rfl, rfl⟩) (by
        rintro _ (e | e) <;> cases e
        exact req ▸ view ▸ ⟨a, b, d, f⟩)
    · exact hm
  · exact hm
theorem aside_walk (i n p y) :
    Walk (Allowed when seed w) (Setting.simulator X M (.aside i n p y) s) fun r => Mirrors when seed w r.2.runs := by
  simp only [Setting.simulator]
  split
  next C e =>
    refine .ite (fun _ => hm.put (fun _ _ _ => ⟨rfl, rfl⟩) ?_) fun _ => ((fails_walk allowed_calm ..).mono fun _ e => e ▸ hm.over i n).map
    rintro _ (a | a) <;> cases a
    exact hm i n C (.inr e)
  · exact hm
theorem verdict_walk (i n y) :
    Walk (Allowed when seed w) (Setting.simulator X M (.verdict i n y) s) fun r => Mirrors when seed w r.2.runs := by
  simp only [Setting.simulator]
  split
  next C e =>
    obtain ⟨a, b, -, f⟩ := hm i n C (.inr e)
    split
    · refine (Walk.call (by trivial)).bind fun _ _ => .ite (fun t => (Walk.call fun rid e => ?_).bind fun _ _ => hm.over i n)
        fun _ => ((fails_walk allowed_calm ..).mono fun _ e => e ▸ hm.over i n).map
      exact ⟨i, (h.side.name i n (a.trans_ne nofun)).1, n, e, f.trans (Nat.succ_le_succ (t.1 ▸ b))⟩
    · exact hm
  · exact hm
include hK in
theorem reply_mem (i n e y) {r} (m : r ∈ (lawWith (mid X M L A K) (acts (simulatorBy X M D (.reply i n e) s)) u).support) :
    Mirrors when seed (Seen.next (.reply i n e y) r.1.1 w) r.1.2.runs ∧ Fit when seed (Seen.next (.reply i n e y) r.1.1 w) S r.2 := by
  have stop {p : G.Acts (G.Sent × G.Sim)} {u r} (h : Fit when seed w S u) (m : r ∈ (lawWith (mid X M L A K) (acts p) u).support)
      (a : Walk (Allowed when seed w) p fun r => r.1 = .stop ∧ Mirrors when seed w r.2.runs) :
      Mirrors when seed (Seen.next (.reply i n e y) r.1.1 w) r.1.2.runs ∧ Fit when seed (Seen.next (.reply i n e y) r.1.1 w) S r.2 := by
    obtain ⟨⟨a, b⟩, d⟩ := fit_acts hK a h r m
    rw [a]
    exact ⟨b, d⟩
  have fail : Walk (Allowed when seed w) ((Setting.Sent.stop (G := G), ·) <$> Setting.fails s i n)
      fun r => r.1 = .stop ∧ Mirrors when seed w r.2.runs := ((fails_walk allowed_calm ..).mono fun _ e => ⟨rfl, e ▸ hm.over i n⟩).map
  simp only [simulatorBy] at m
  split at m
  swap
  · exact stop h m ⟨rfl, hm⟩
  next C hC =>
  obtain ⟨a, b, d, f⟩ := hm i n C (.inr hC)
  split at m
  swap
  · exact stop h m ⟨rfl, hm⟩
  by_cases more : C.view.len < C.req.prog.last
  swap
  · rw [if_neg more] at m
    exact stop h m fail
  rw [if_pos more, acts, via_bind] at m
  obtain ⟨o, ho, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨view, h⟩ := fit_acts hK (advance_walk allowed_calm ..) h o ho
  split at m
  · exact stop h m fail
  next v hv =>
  obtain ⟨rid, len⟩ := view v hv
  let w' : Seen G := { w with taken := put w.taken i n (w.taken i n + 1) }
  have up : w'.taken i n = w.taken i n + 1 := (put_eq ..).trans (if_pos ⟨rfl, rfl⟩)
  have h' : Fit when seed w' S o.2 := h.to (fun z ⟨j, bad, k, e, late⟩ => ⟨j, bad, k, e, late.trans (Nat.succ_le_succ (by
    change _ ≤ put ..
    rw [put_eq]
    split_ifs with t
    exacts [t.1 ▸ t.2 ▸ Nat.le_succ _, le_rfl]))⟩) ⟨h.side.count, h.side.salt, h.side.name, h.side.stand, h.side.record⟩
  have a' : w'.name i n = some v.rid := rid ▸ a
  have b' : v.len ≤ w'.taken i n := by omega
  have send (T) := sends_walk (X := X) allowed_calm (M C.req.prog) s i n { C with view := v } T
    (allowed_show h' a' (Nat.succ_le_succ b') d)
  obtain ⟨⟨go, C', e', req, view⟩, h''⟩ := fit_acts hK (.ite (fun _ => ((follows_walk allowed_calm _ _ _
    (allowed_show h' a' (Nat.le_succ_of_le b') d)).bind fun _ _ => spoilsBy_walk allowed_calm ..).bind fun _ _ => send _)
    fun _ => send _) h' r m
  have : Seen.next (.reply i n e y) r.1.1 w = w' := by
    rcases r with ⟨⟨_ | _ | _, _⟩, _⟩
    exacts [(go rfl).elim, rfl, rfl]
  rw [this, e']
  refine ⟨hm.put (fun j k t => ⟨rfl, (put_eq ..).trans (if_neg t)⟩) ?_, h''⟩
  rintro _ (e | e) <;> cases e
  exact req ▸ view ▸ ⟨a', b', d, f⟩
include hK hX in
theorem front_mem (x) {r} (m : r ∈ (lawWith (mid X M L A K) (frontBy X M D x s) u).support) :
    Mirrors when seed (Seen.next x r.1.1 w) r.1.2.runs ∧ Fit when seed (Seen.next x r.1.1 w) (S ∪ (Call.taken x r.1.1).toFinset) r.2 := by
  have give {i n y β} {f : Unit → Prog G.Both (Both.Ans G) β} {r}
      (m : r ∈ (lawWith (mid X M L A K) (call (R := Both.Ans G) (.inl (.give i n y)) >>= f) u).support) :
      ∃ u', Fit when seed w S u' ∧ r ∈ (lawWith (mid X M L A K) (f ()) u').support := by
    obtain ⟨a, ha, m⟩ := mem_lawWith_seq.1 m
    exact ⟨a.2, fit_user hX h (lawWith_call _ _ u ▸ ha) id, m⟩
  cases x with
  | hash z =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 m
    exact ⟨hm, (fit_adv hK (x := .hash z) trivial h a (lawWith_call _ _ u ▸ ha)).more _⟩
  | fix k =>
    have := fit_acts hK (p := Setting.simulator X M (.fix k) s) (P := fun r => Mirrors when seed w r.2.runs)
      (Walk.map ((Walk.call (by trivial)).mono fun _ _ => hm)) h r m
    exact ⟨this.1, this.2.more _⟩
  | store k l v y =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 m
    rw [lawWith_call] at ha
    exact ⟨hm, (fit_user hX h ha id).more _⟩
  | result i n =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 m
    rw [lawWith_call] at ha
    exact ⟨hm, (fit_user hX h ha id).more _⟩
  | peek i n late =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 m
    rw [lawWith_call] at ha
    exact ⟨hm, (fit_user hX h ha id).more _⟩
  | draw i =>
    obtain ⟨a, ha, rfl⟩ := mem_lawWith_map.1 m
    refine ⟨?_, (fit_draw hX h (lawWith_call _ _ u ▸ ha)).more _⟩
    rcases a with ⟨_ | _, _⟩ <;> exact hm
  | join i n y entry =>
    obtain ⟨u', h', m⟩ := give m
    exact (fit_acts hK (join_walk hm h' i n y) h' r m).imp_right (·.more _)
  | reply i n e entry =>
    obtain ⟨u', h', m⟩ := give m
    exact (reply_mem hK hm h' i n e entry m).imp_right (·.more _)
  | aside i n p y => exact (fit_acts hK (aside_walk hm h i n p y) h r m).imp_right (·.more _)
  | verdict i n y => exact (fit_acts hK (verdict_walk hm h i n y) h r m).imp_right (·.more _)
  | start i x priv =>
    obtain ⟨⟨_ | ⟨rid, n⟩, u'⟩, ha, m⟩ := mem_lawWith_seq.1 m <;> rw [lawWith_call] at ha
    · rw [mem_lawWith_pure.1 m]
      exact ⟨hm, (fit_refused hX h ha).more _⟩
    obtain ⟨rfl, parse, h'⟩ := fit_started hX h ha
    obtain ⟨o, ho, rfl⟩ := mem_lawWith_map.1 m
    refine fit_acts hK (P := fun r : _ × G.Sim => Mirrors when seed { w with name := put w.name i (w.salts i) (some rid) } r.2.runs)
      ?_ h' o ho
    simp only [Setting.simulator]
    split
    next e => exact (parse e).elim
    next y e =>
    refine (Walk.sample _).bind fun _ _ => hm.put (fun j k t => ⟨(put_eq ..).trans (if_neg t), rfl⟩) ?_
    rintro _ (a | a) <;> cases a
    exact ⟨(put_eq ..).trans (if_pos ⟨rfl, rfl⟩), Nat.zero_le _, hX x y e⟩
end ExactSeeds.Prep.Key.Draws
