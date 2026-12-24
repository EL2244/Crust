import MoulinHelped.Adaptive.Proof.LiesBackBase
/-! # The moves after the commit point, read backwards -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Apart (Gone nextOf openOf enterOf briefOf shortened)
variable [Bad] {G : Setup} {g : Oracles} {s : State G} {a : OnlineRun G} {c : ℕ}

theorem ends_form (h : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch)) : ∃ b, (s.ends g c a p).2.runs = s.runs.set c b ∧ Alike a b ∧
    b.transcript = a.transcript ∧ b.log.length ≤ a.log.length + 1 ∧ (s.ends g c a p).2.fast = s.fast := by
  have r := called_runs g s a p
  have f := Apart.called_side (g := g) s a p
  unfold State.ends
  dsimp only
  split
  · exact ⟨_, congrArg (List.set · c _) r, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl, le_rfl, f⟩
  · rename_i b _
    refine ⟨a.ready b, (congrArg (List.modify · c _) r).trans (Gap.modify_set h _), ⟨rfl, rfl, fun x hx => ?_⟩, rfl, Nat.le_succ _, f⟩
    cases b
    exacts [rfl, update_of_ne hx ..]
  · refine ⟨a, r.trans (List.ext_getElem? fun n => ?_), .refl a, rfl, Nat.le_succ _, f⟩
    rw [List.getElem?_set]; split_ifs with x y
    exacts [x ▸ h, absurd (List.getElem?_eq_some_iff.1 h).1 y, rfl]
omit [Bad] in
theorem marked_of {s s' : State G} (e : s'.fast = s.fast) (j d) : s'.Marked j d ↔ s.Marked j d := by unfold State.Marked; rw [e]
omit [Bad] in
theorem old_run {s' : State G} {b : OnlineRun G} (hb : b ∈ s.runs) : b.log.length ≤ 1 ∨ (∀ d : Transcript G, d.Pre b.transcript → ¬ s'.Marked b.party d) ∨
    ∃ x ∈ s.runs, x.party = b.party ∧ x.own.1 = b.own.1 ∧ x.log = b.log ∧
      ∀ d : Transcript G, d.Pre b.transcript → s'.Marked b.party d → d.Pre x.transcript := .inr (.inr ⟨b, hb, rfl, rfl, rfl, fun _ p _ => p⟩)

theorem told_enter (N : Nice g s) (e : Entry G) (u : Vals) (h : Told g (enterOf g e s u).2) : Told g s := by
  obtain ⟨b, r, -, -, len, f⟩ := ends_form (g := g) (add_get s (e.run s u)) e.flow
  replace r : (enterOf g e s u).2.runs = s.runs ++ [b] := r.trans (set_last _ _ _ rfl)
  refine told_calm N (stays_of (alike_all _) r) (fun j d => (marked_of f j d).2) (fun j d m => .inl ((marked_of f j d).1 m)) (fun x hx _ => ?_) h
  rcases List.mem_append.1 (r ▸ hx) with hx | hx
  exacts [old_run hx, .inl (List.mem_singleton.1 hx ▸ len)]
theorem told_next (N : Nice g s) (c r p) (h : Told g (nextOf g s c r p).2) : Told g s := by
  have put {s' : State G} {a b} (ha : s.runs[c]? = some a) (w : a.wait ≠ none) (e : s'.runs = s.runs.set c b) (k : Alike a b)
      (t : b.transcript = (a.on r).transcript) (f : s'.fast = s.fast) (h : Told g s') : Told g s := by
    refine told_calm N (stays_of (alike_set ha k) (e.trans (List.append_nil _).symm)) (fun j d => (marked_of f j d).2)
      (fun j d m => .inl ((marked_of f j d).1 m)) (fun x hx up => ?_) h
    rcases List.mem_or_eq_of_mem_set (e ▸ hx) with hx | rfl
    · exact old_run hx
    · exact .inr (.inl fun d p m => N.idle a (List.mem_of_getElem? ha) (k.1 ▸ up) (Option.isSome_iff_ne_none.2 w) r d (t ▸ p)
        (k.1 ▸ (marked_of f _ d).1 m))
  unfold nextOf at h
  rcases hc : s.runs[c]? with _ | a <;> rw [hc] at h
  · exact h
  dsimp only at h
  rcases ht : a.take s.tags (fun _ => False) r p with _ | x | P <;> rw [ht] at h
  · exact h
  · exact put (s' := s.put c (a.took r)) (b := a.took r) hc (Apart.take_waits ht) rfl ⟨rfl, rfl, fun _ _ => rfl⟩ rfl rfl h
  · obtain ⟨b, e, k, t, -, f⟩ := ends_form (g := g) (put_get hc (a.took r)) P
    exact put hc (Apart.take_waits ht) (e.trans (List.set_set ..)) k t f h
/-- A session opens on a batch that is ready. -/
theorem told_opened (N : Nice g s) {s' : State G} {pool ts b} (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c (a.left pool ts) ++ [b])
    (len : b.log.length ≤ 1) (mono : ∀ j d, s.Marked j d → s'.Marked j d)
    (new : ∀ j d, s'.Marked j d → s.Marked j d ∨ ∀ b ∈ s.runs, b.party = j → ¬ d.Pre b.transcript) (h : Told g s') : Told g s := by
  refine told_calm N (stays_of (alike_set (a' := a.left pool ts) ha ⟨rfl, rfl, fun _ _ => rfl⟩) e) mono new (fun x hx _ => ?_) h
  rcases List.mem_append.1 (e ▸ hx) with hx | hx
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [old_run hx, .inr (.inr ⟨a, List.mem_of_getElem? ha, rfl, rfl, rfl, fun _ p _ => p⟩)]
  · exact .inl (List.mem_singleton.1 hx ▸ len)
theorem told_sign (N : Nice g s) (c ts msg) (h : Told g (openOf g s c ts msg).2) : Told g s := by
  unfold openOf at h
  rcases hc : s.runs[c]? with _ | a <;> rw [hc] at h
  · exact h
  dsimp only at h
  rcases hp : a.result with _ | _ | pool <;> rw [hp] at h
  · exact h
  · exact h
  dsimp only at h
  split_ifs at h
  swap
  · exact h
  obtain ⟨b, e, -, -, len, f⟩ := ends_form (g := g) (s := { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] })
    (c := s.runs.length) (a := a.wave ts msg) (by simp) ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
  exact told_opened N hc (e.trans (set_last _ _ _ List.length_set.symm)) len (fun j d => (marked_of f j d).2)
    (fun j d m => .inl ((marked_of f j d).1 m)) h
/-- What a step of four rounds leaves. -/
theorem brief_form {l x p y} (h : y ∈ (briefOf g l s c a x p).support) :
    (∃ f k m, p.head g = .send f k ∧ y.1.2.runs = s.runs.set c { a with log := (f, m) :: a.log } ∧
      ∀ j d, y.1.2.Marked j d ↔ s.Marked j d ∨ f.holds (s.last a) ∧ j = a.party ∧ d = a.transcript) ∨
    y.1.2.runs = s.runs ∧ y.1.2.fast = s.fast := by
  have r := called_runs g s a p
  have e := Apart.called_side (g := g) s a p
  unfold briefOf at h
  generalize p.head g = q at h
  cases q with
  | send f k =>
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
    have last : (s.called g a p).last a = s.last a := by unfold State.last; rw [e]
    rw [last]
    by_cases t : f.holds (s.last a)
    · rw [if_pos t]
      refine .inl ⟨f, k, _, rfl, congrArg (List.set · c _) r, fun j d => ?_⟩
      show (j, d) ∈ (a.party, a.transcript) :: (s.called g a p).fast.marks.map (·.1) ↔ _
      rw [e, List.mem_cons, Prod.mk.injEq, and_iff_right t, or_comm]; rfl
    · rw [if_neg t]
      refine .inl ⟨f, k, _, rfl, congrArg (List.set · c _) r, fun j d => ?_⟩
      show (j, d) ∈ (s.called g a p).fast.marks.map (·.1) ↔ _
      rw [e, or_iff_left fun z => t z.1]; rfl
  | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact .inr ⟨r, e⟩
theorem told_short (N : Nice g s) {l pool ts msg x y} (ha : s.runs[c]? = some a) (up : a.party ∉ G.corrupt) (hp : a.result = some (some pool))
    (ne : ts ≠ []) (free : ∀ τ ∈ ts, pool.image τ ≠ none) (hy : y ∈ (briefOf g l (shortened s c a pool ts msg) s.runs.length (a.short ts msg) x
      (fastSigning a.transcript.task a.party pool ts msg)).support) (h : Told g y.1.2) : Told g s := by
  rcases brief_form hy with ⟨f, k, m, -, e, mk⟩ | ⟨e, f⟩
  · refine told_opened N ha (e.trans (set_last _ _ _ List.length_set.symm)) le_rfl (fun j d z => (mk j d).2 (.inl z)) (fun j d z => ?_) h
    refine ((mk j d).1 z).imp_right ?_
    rintro ⟨-, rfl, rfl⟩
    exact N.opens a (List.mem_of_getElem? ha) up pool hp ts msg ne free
  · exact told_opened N ha e zero_le_one (fun j d => (marked_of f j d).2) (fun j d m => .inl ((marked_of f j d).1 m)) h
omit [Bad] in
theorem pre_on {d : Transcript G} {r} (p : d.Pre (a.on r).transcript) : d = (a.on r).transcript ∨ ∃ n, d = back a.transcript n := by
  have e := pre_back p
  generalize (a.on r).transcript.past.length - d.past.length = n at e
  cases n
  exacts [.inl e, .inr ⟨_, e⟩]
theorem told_onward (N : Nice g s) {l k r x y} (ha : s.runs[c]? = some a) (up : a.party ∉ G.corrupt) (hk : s.fast.waits.lookup c = some k)
    (hy : y ∈ (briefOf g l (s.onward c a r) c (a.on r) x (k r 0)).support) (h : Told g y.1.2) : Told g s ∨ Strikes g s (marksOf s) c r := by
  obtain ⟨fresh, unmarked, chain⟩ := N.goes c a k r ha up hk
  have mem := List.mem_of_getElem? ha
  rcases brief_form hy with ⟨f, k', m, hd, e, mk⟩ | ⟨e, f⟩
  swap
  · have mk (j d) : y.1.2.Marked j d ↔ s.Marked j d := marked_of f j d
    refine .inl (told_calm N (stays_of (alike_set (a' := a.on r) ha ⟨rfl, rfl, fun _ _ => rfl⟩) (e.trans (List.append_nil _).symm))
      (fun j d => (mk j d).2) (fun j d m => .inl ((mk j d).1 m)) (fun x hx _ => ?_) h)
    rcases List.mem_or_eq_of_mem_set (e ▸ hx) with hx | rfl
    · exact old_run hx
    · refine .inr (.inr ⟨a, mem, rfl, rfl, rfl, fun d p z => ?_⟩)
      rcases pre_on p with rfl | ⟨n, rfl⟩
      exacts [absurd ((mk ..).1 z) unmarked, back_pre ..]
  replace e : y.1.2.runs = s.runs.set c { a.on r with log := (f, m) :: a.log } := e.trans (List.set_set ..)
  replace mk (j d) : y.1.2.Marked j d ↔ s.Marked j d ∨ f.holds ((marksOf s a.party a.transcript).getD 0) ∧ j = a.party ∧ d = (a.on r).transcript := mk j d
  obtain ⟨size, chain⟩ := chain f k' hd
  have st : Stays s y.1.2 := stays_of (alike_set (a' := { a.on r with log := (f, m) :: a.log }) ha ⟨rfl, rfl, fun _ _ => rfl⟩)
    (e.trans (List.append_nil _).symm)
  have mono (j d) (z : s.Marked j d) : y.1.2.Marked j d := (mk j d).2 (.inl z)
  obtain ⟨b, hb, ub, post, v, pre, d, hl, p, len, m0, m1, m2, hit⟩ := h
  rcases List.mem_or_eq_of_mem_set (e ▸ hb) with hb | rfl
  · have old {d' : Transcript G} (p' : d'.Pre b.transcript) (z : y.1.2.Marked b.party d') : s.Marked b.party d' :=
      ((mk ..).1 z).resolve_right fun q => fresh b hb q.2.1 (q.2.2 ▸ p')
    exact .inl (told_old N st mono hb ub hl p len (old p m0) (old ((back_pre ..).trans p) m1) m2 hit)
  have two := hit_stage hit
  have old {n} (z : y.1.2.Marked a.party (back a.transcript n)) : s.Marked a.party (back a.transcript n) :=
    ((mk ..).1 z).resolve_right fun q => back_on_ne a r n q.2.2
  replace hl : (f, m) :: a.log = post ++ v :: pre := hl
  rcases post with _ | ⟨u, post⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    rcases pre_on p with rfl | ⟨n, rfl⟩
    · refine .inr ⟨(a, f), ?_, up, (((mk ..).1 m0).resolve_left unmarked).1, hit_congr hit fun x _ _ hx =>
        total_stays N st mem up (.refl _) ((chain 1).2 ⟨le_rfl, le_trans one_le_two two⟩) rfl x hx⟩
      simp only [upcoming, ha, hk, hd, Option.bind_some, Option.mem_def]
    · rw [back_twice] at m1
      have := ((chain (n + a.log.length + 1)).1 (old m1)).2
      omega
  · replace hl : a.log = post ++ v :: pre := (List.cons.inj hl).2
    rcases pre_on p with rfl | ⟨n, rfl⟩
    · refine absurd (mono _ _ ((chain _).2 ⟨Nat.le_add_left .., ?_⟩)) m2
      rw [← size, hl, List.length_append, List.length_cons]
      omega
    · refine .inl (told_old N st mono mem up hl (back_pre ..) len (old m0) ?_ m2 hit)
      rw [back_twice] at m1 ⊢
      exact old m1
end MoulinHelped.Adaptive.Liar
