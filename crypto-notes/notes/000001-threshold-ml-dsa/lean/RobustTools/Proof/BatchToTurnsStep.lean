import RobustTools.Proof.BatchToTurnsFront
import RobustTools.Proof.BatchToStrictTools
/-! One call of the environment keeps the invariant. -/
noncomputable section
namespace RobustTools.Proof.Batch.Turns
open Finset Function Classical Common
open SeedEngine (Setting parts)
open SeedEngine.Setting SeedEngine.Proof.Game Extra Strict
variable {G : Setting} [G.Chosen] {E : Extra G} {X : G.Profile} {M : G.Program → G.Matching}
  {m : E.Mem} {s : Hy E} {R : G.Real} {a : Aux G} {T T₀ : Tape G} {tb : Tb₁ E} {i : G.H} {n : ℕ} {u : Course G}

abbrev acts₄ (X : G.Profile) (M : G.Program → G.Matching) := Extra.front (E := E) X (fun z => up₁ (.hash z)) hash₁ ((hyb X M up₁ drawn).core X) True

theorem done_flag {α : Type} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} (h : s.flag) : Leaves (fun r => r.2.flag) (doneH up₁ s p) :=
  ends_then _ fun _ => ends_bind (P := fun y : Lay E => y.2) (ends_then _ fun _ => ends_then _ fun _ => Or.inl h) fun _ k => k
theorem commits_flag (i n c u) (h : s.flag) : Leaves (fun r => r.2.2.flag) (commits' X hash₁ ((hyb X M up₁ drawn).core X) m i n c u s) :=
  ends_ite (ends_bind (P := fun r : (E.tallies.Entry × Prop) × Hy E => r.2.flag) (ends_bind (done_flag h) fun _ k => ends_then _ fun _ => k)
    fun _ k => ends_then _ fun _ => k) h
theorem front_flag (c : E.Call) (h : s.flag) : Leaves (fun r => r.2.2.flag) (acts₄ X M c (m, s)) := by
  rcases c with (z | z) | ask
  · exact ends_any _ fun _ => h
  · exact ends_any _ fun _ => h
  have run {i n} {f : Course G → Prog (Ask₁ E) (Ans₁ E) (E.Answer × E.Mem × Hy E)} (hf : ∀ u, Leaves (fun r => r.2.2.flag) (f u)) :
      Leaves (fun r => r.2.2.flag) ((m.runs i n).elim (pure (Answer.refused, m, s)) f) := by
    cases m.runs i n
    · exact h
    · exact hf _
  cases ask with
  | fix => exact ends_map (P := Hy.flag) (ends_then _ fun _ => ends_map (done_flag h) fun _ h => h) fun _ h => h
  | draw => exact ends_map (done_flag h) fun _ h => h
  | result => exact ends_any _ fun _ => h
  | start i name priv =>
    refine ends_bind (done_flag h) fun ⟨o, y⟩ hy => ?_
    rcases o with _ | ⟨n, r, rid⟩
    · exact hy
    · exact ends_map (commits_flag _ _ _ _ hy) fun _ h => h
  | root | pads | entry => exact run fun u => ends_ite h h
  | list =>
    exact run fun u => ends_ite (ends_then _ fun _ => ends_ite h (ends_ite h (ends_ite (ends_any _ fun _ => h)
      (ends_then _ fun _ => ends_bind (done_flag h) fun _ h => h)))) h
  | reply =>
    refine run fun u => ends_ite (ends_ite h (ends_bind (done_flag h) fun ⟨o, y⟩ hy => ?_)) h
    rcases o with _ | ⟨v, _ | w⟩
    · exact hy
    · exact ends_map (commits_flag _ _ _ _ hy) fun _ h => h
    · exact hy
  | ready => exact run fun u => ends_ite (ends_then _ fun _ => ends_ite
      (ends_map (P := Hy.flag) (ends_map (done_flag h) fun _ h => h) fun _ h => h) h) h
  | «open» => exact run fun u => ends_ite (ends_map (done_flag h) fun _ h => h) h

theorem Turn.fail (f : Fine E X M) {h} (k : Turn X M m h R a T) (e : m.runs i n = some u) (p : u.phase = .live ∨ u.phase = .closing) :
    Turn X M (m.put i n { u with phase := .failed }) h R a T := by
  have jd : Joined u.phase := by rcases p with p | p <;> rw [p] <;> exact ⟨nofun, nofun⟩
  have fl := k.book.filed e
  exact k.phase f e (.phase (fun _ => ⟨⟨nofun, nofun⟩, nofun⟩) (by rintro (z | z) <;> rcases p with p | p <;> cases p.symm.trans z)
    (by rcases p with p | p <;> rw [p] <;> nofun)) ((k.link.tied _ _ _ e).phase (by rcases p with p | p <;> rw [p] <;> nofun) ⟨nofun, nofun, nofun⟩
    (fun _ => jd) nofun (by rintro (z | z | z) <;> cases z)) ⟨(by rintro (z | z | z) <;> cases z), fun _ => fl.joined jd,
      (by rintro (z | z) <;> cases z), nofun, fl.noted⟩

theorem Why.started (f : Fine E X M) {h h' : E.Sim} (k : Turn X M m h R a T) {m' : E.Mem} (o : Onward m.runs m'.runs)
    (tight : m'.tally = m.tally) {R' : G.Real} {L : G.Live} {y : G.Request} (new : m.runs i n = none)
    (fresh : ∀ n' u', m.runs i n' = some u' → u'.view.rid ≠ L.view.rid) (mem : i ∈ honest y.prog)
    (req : ∀ l n' u', m.runs l n' = some u' → u'.view.rid = L.view.rid → u'.req = y) (hid : R'.hid = R.hid) (known : R'.known = R.known)
    (runs : R'.runs = put R.runs i n (.joining L)) (v₁ : h'.verdict = h.verdict) (v₂ : h'.world = h.world) (v₃ : h'.shown = h.shown) :
    Why X m' h' R' := by
  have w := k.why.mem f k.link.sane o (m' := m') fun _ _ => tight ▸ id
  refine ⟨v₁ ▸ w.tight, fun r v b q => ?_, by rw [v₁, v₂, v₃]; exact w.world, by rw [v₂, v₃]; exact w.shown⟩
  rw [v₁] at q
  obtain ⟨rfl, P, ne, all, z⟩ := w.verdict r v b q
  refine ⟨rfl, P, ne, all, fun x y' => ?_⟩
  have d : L.view.rid ≠ v.rid := fun d => by
    obtain ⟨-, P', ⟨l, hl⟩, all', -⟩ := k.why.verdict _ v b q
    obtain ⟨n₀, u₀, b₀, rfl, v₀, -⟩ := all' l hl
    obtain ⟨n₁, u₁, b₁, -, w₁, -⟩ := all' i (req _ _ _ b₀ (by rw [v₀, d]) ▸ mem)
    exact fresh _ _ b₁ (by rw [w₁, d])
  have one {j n' L'} (q : L'.view.rid = v.rid) : living (R'.runs j n') = some L' ↔ living (R.runs j n') = some L' := by
    rw [runs]
    rcases put_cases (rfl : put R.runs i n (.joining L) j n' = _) with ⟨rfl, rfl, z⟩ | ⟨-, z⟩
    · rw [← z, (k.link.idle _ _ new).1]
      exact ⟨fun t => by cases t; exact absurd q d, nofun⟩
    · rw [← z]
  have same : runOn R' v.rid = runOn R v.rid := funext fun j =>
    congrArg (fun p : G.Live → Prop => if h : ∃ L, p L then some h.choose else none)
      (funext fun L' => propext (and_congr_left fun q => exists_congr fun _ => one q))
  have car : carOf R' P v.rid = carOf R P v.rid := by unfold carOf carAt; rw [same]
  have tab : R'.table P = R.table P := by simp only [Real.table, hid, known]
  rw [Zero, car, tab]
  exact z (v₂ ▸ x) ⟨y'.1, fun l hl =>
    let ⟨n', L', x', p', q'⟩ := AllIn.run (s := (R', T)) y' hl; ⟨n', copy L', copied_mirror.2 ⟨L', (one q').1 x', rfl⟩, p', q'⟩⟩

theorem start_good (f : Fine E X M) (k : Turn X M m s.sim R a T) (g : Grows T.tab T₀.tab) (odd : ¬ s.odd) {x priv r}
    (hr : r ∈ (lawWith (below X M) (acts₄ X M (.inr (.start i x priv)) (m, s)) (((R, T₀), a), tb)).support) : Good X M r.1.2.1 r.1.2.2 r.2.1 := by
  simp only [acts₄, Extra.front] at hr
  obtain ⟨⟨⟨o, s'⟩, ⟨⟨R', T'⟩, a'⟩, tb'⟩, ho, hr⟩ := mem_lawWith_seq.1 hr
  have spec := start_next f k.link g ho
  rcases o with _ | ⟨n, y, rid⟩ <;> dsimp only at hr spec
  · obtain rfl := mem_lawWith_pure.1 hr
    refine (Classical.em s'.flag).imp_right fun ok => ?_
    replace spec := spec ok
    exact ⟨fun q => odd (spec.odd q), T', ⟨spec.link, k.book, k.why.move f k.link.sane spec.link.sane spec.back .refl (fun _ _ => id)
      spec.verdict spec.world spec.shown⟩, .refl _⟩
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  by_cases ok : s'.flag
  · exact .inl (lawWith_leaves (commits_flag _ _ _ _ ok) _ z hz)
  obtain ⟨new, o₁, fresh, mem, req, lk, ⟨hid, known, L, rfl, runs⟩, v₁, v₂, v₃⟩ := spec ok
  generalize hu : (⟨y, ⟨L.view.rid, []⟩, .joining, 0, fun _ => L.view.rid⟩ : Course G) = u at lk hz
  have p : u.phase = .joining := by rw [← hu]
  have e : put m.runs i n (some u) i n = some u := Plain.put_self ..
  have o : Onward m.runs (m.put i n { u with phase := .over }).runs := fun _ _ w q => ⟨w, put_new new q, .refl⟩
  have lk' := lk.phase e (u' := { u with phase := .over }) rfl rfl ((lk.tied _ _ _ e).phase (by rw [p]; nofun) ⟨nofun, nofun, nofun⟩
    (fun z => absurd rfl z.2) nofun (by rintro (z | z | z) <;> cases z))
  simp only [put, update_idem, update_self] at lk'
  exact commit_good f (check := false) ⟨lk', k.book.put o ⟨(by rintro (z | z | z) <;> cases z), fun z => absurd rfl z.2,
    (by rintro (z | z) <;> cases z), nofun, fun z => absurd ((lk.tied _ _ _ e).zero p) (by dsimp only at z; omega)⟩,
    Why.started f k o rfl new fresh mem req hid known runs v₁ v₂ v₃⟩ (.refl _) (fun q => odd (o₁ q)) lk p nofun hz

theorem list_good (f : Fine E X M) (k : Turn X M m s.sim R a T) (g : Grows T.tab T₀.tab) (odd : ¬ s.odd) {l r}
    (hr : r ∈ (lawWith (below X M) (acts₄ X M (.inr (.list i n l)) (m, s)) (((R, T₀), a), tb)).support) : Good X M r.1.2.1 r.1.2.2 r.2.1 := by
  have stay : Good X M m s ((R, T₀), a) := .inr ⟨odd, T, k, g⟩
  simp only [acts₄, Extra.front] at hr
  rcases e : m.runs i n with _ | u <;> rw [e] at hr
  · obtain rfl := mem_lawWith_pure.1 hr; exact stay
  rw [Option.elim_some] at hr
  by_cases p : u.phase = .joining ∨ u.phase = .closing
  swap
  · rw [if_neg p] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact stay
  rw [if_pos p] at hr
  obtain ⟨⟨⟨o, t⟩, st, tb'⟩, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl : st = ((R, T₀), a) := mem_aside _ _ (fun x => mem_hash₁ _) hy
  obtain ⟨y₁, y₂⟩ := ToIdeal.leaves_via (leaves_test m.tally _ l) _ _ _ _ hy
  have k₁ : Turn X M { m with tally := t } s.sim R a T := by
    rcases y₁ with rfl | ⟨x, q, rfl⟩
    exacts [k, k.books f (k.book.again q rfl .inl) rfl rfl]
  have up {κ j} (q : m.tally.seat κ j ≠ none) : t.seat κ j ≠ none ∧ t.tight = m.tally.tight ∧ t.freed = m.tally.freed := by
    rcases y₁ with rfl | ⟨x, -, rfl⟩
    · exact ⟨q, rfl, rfl⟩
    · refine ⟨?_, rfl, rfl⟩
      simp only [Committing.State.put, put_eq]
      split_ifs
      exacts [nofun, q]
  have fl := k₁.book.filed e
  dsimp only at hr y₂
  by_cases q₁ : o = none
  · rw [if_pos q₁] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact .inr ⟨odd, T, k₁, g⟩
  rw [if_neg q₁] at hr
  by_cases q₂ : o ≠ some True <;> by_cases q₃ : u.phase = .closing <;> simp only [q₂, q₃, if_true, if_false, ne_eq, not_false_eq_true] at hr
  · obtain rfl := mem_lawWith_pure.1 hr; exact .inr ⟨odd, T, k₁.fail f e (.inr q₃), g⟩
  · obtain rfl := mem_lawWith_pure.1 hr
    have p := p.resolve_right q₃
    exact .inr ⟨odd, T, k₁.phase f e (.phase (by rw [p]; exact fun z => absurd rfl z.1.1) (by rw [p]; rintro (z | z) <;> cases z) (by rw [p]; nofun))
      ((k.link.tied _ _ _ e).phase (by rw [p]; nofun) ⟨nofun, nofun, nofun⟩ (fun z => absurd rfl z.2) nofun (by rintro (z | z | z) <;> cases z))
      ⟨(by rintro (z | z | z) <;> cases z), fun z => absurd rfl z.2, (by rintro (z | z) <;> cases z), nofun, fl.noted⟩, g⟩
  · obtain ⟨x, seat, may⟩ := y₂ (not_not.1 q₂)
    simp only [q₃, decide_true] at seat may
    obtain ⟨all, tight⟩ := k.book.passed k.link e seat may
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    obtain ⟨z₁, v, z₂, z₃⟩ := mem_latch (P := fun r => r.2.noted = m.locks.noted ∧ ∀ d j, r.2.locked d j ↔ m.locks.locked d j ∨
      (d = (u.view.rid, true) ∧ j = i ∧ m.locks.noted (u.view.rid, true) i ≠ none)) (by exact ⟨rfl, fun _ _ => .rfl⟩) hz
    have k₂ := k₁.phase f e (u' := { u with phase := .locked }) (.phase (fun _ => ⟨⟨nofun, nofun⟩, nofun⟩) (fun _ => .inl rfl) (by rw [q₃]; nofun))
      ((k.link.tied _ _ _ e).phase (by rw [q₃]; nofun) ⟨nofun, nofun, nofun⟩ (fun _ => by rw [q₃]; exact ⟨nofun, nofun⟩) nofun fun _ => .inl q₃)
      ⟨fun _ => fl.shut (.inl q₃), fun _ => fl.joined (by rw [q₃]; exact ⟨nofun, nofun⟩), fun _ => ⟨fun j hj => (up (all j hj)).1, by
        rw [(up (all i (k.link.tied _ _ _ e).mem)).2.1, (up (all i (k.link.tied _ _ _ e).mem)).2.2]; exact tight⟩, nofun, fl.noted⟩
    refine .inr ⟨odd, T, ?_, by rw [z₁]; exact g⟩
    rw [z₁, z₂]
    exact k₂.books f (k₂.book.locks (v := v) (fun _ _ _ q => z₃.1 ▸ q) (fun d j q => (z₃.2 d j).2 (.inl q)) fun d j q => ((z₃.2 d j).1 q).imp_right
      fun ⟨x, y, _⟩ => y ▸ ⟨n, _, Plain.put_self .., x.symm, .inl rfl⟩) rfl rfl
  · have p := p.resolve_right q₃
    obtain ⟨x, seat, may⟩ := y₂ (not_not.1 q₂)
    simp only [q₃, decide_false] at seat may
    obtain ⟨all, -⟩ := k.book.passed k.link e seat may
    obtain ⟨⟨⟨o', m₂⟩, st, tb''⟩, hz, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨z₁, v, z₂, z₃⟩ := mem_latch (P := fun r => r.2.locked = m.locks.locked ∧ ∀ d j y, m.locks.noted d j = some y → r.2.noted d j = some y)
      (by
        simp only [Locking.steps]
        split_ifs with c
        · refine fun _ _ => ⟨rfl, fun d j y q => ?_⟩
          dsimp only
          rw [put_eq, if_neg fun z => (by rw [z.1, z.2, c.2] at q; cases q), q]
        · exact ⟨rfl, fun _ _ _ => id⟩) hz
    dsimp only at z₁ z₂ z₃ hr
    subst z₁ z₂
    have k₂ := k₁.books f (k₁.book.locks z₃.2 (fun _ _ q => z₃.1 ▸ q) fun _ _ q => .inl (z₃.1 ▸ q)) rfl rfl
    obtain ⟨y, hy', hr⟩ := mem_lawWith_seq.1 hr
    obtain rfl := mem_lawWith_pure.1 hr
    by_cases ok : y.1.2.flag
    · exact .inl ok
    have nx := go_next f k₂.link g e p (k.book.allIn f k.link e (by rw [p]; rintro (z | z) <;> cases z) all) hy' ok
    exact .inr ⟨fun q => odd (nx.odd q), _, k₂.next f e (u' := { u with phase := .live, rounds := 1 }) ⟨rfl, rfl, (by rw [p]; exact fun z => absurd rfl z.1.1),
      (by rw [p]; rintro (z | z) <;> cases z), (by rw [p]; nofun)⟩ ⟨(by rintro (z | z | z) <;> cases z), fun _ j hj => (up (all j hj)).1,
      (by rintro (z | z) <;> cases z), nofun, (k₂.book.filed e).noted⟩ nx, .refl _⟩

theorem reply_good (f : Fine E X M) (k : Turn X M m s.sim R a T) (g : Grows T.tab T₀.tab) (odd : ¬ s.odd) {str r}
    (hr : r ∈ (lawWith (below X M) (acts₄ X M (.inr (.reply i n str)) (m, s)) (((R, T₀), a), tb)).support) : Good X M r.1.2.1 r.1.2.2 r.2.1 := by
  have stay : Good X M m s ((R, T₀), a) := .inr ⟨odd, T, k, g⟩
  simp only [acts₄, Extra.front] at hr
  rcases e : m.runs i n with _ | u <;> rw [e] at hr
  · obtain rfl := mem_lawWith_pure.1 hr; exact stay
  rw [Option.elim_some] at hr
  by_cases p : u.phase = .live
  swap
  · rw [if_neg p] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact stay
  rw [if_pos p] at hr
  by_cases q : (m.locks.noted (u.view.rid, true) i).map (·.2) ≠ some ((if u.view.len = 0 then E.notes str else u.notes) i)
  · rw [if_pos q] at hr; obtain rfl := mem_lawWith_pure.1 hr; exact .inr ⟨odd, T, k.fail f e (.inl p), g⟩
  rw [if_neg q] at hr
  obtain ⟨⟨⟨o, s'⟩, ⟨⟨R', T'⟩, a'⟩, tb'⟩, ho, hr⟩ := mem_lawWith_seq.1 hr
  have spec := reply_next f k.link g e p ho
  have fl := k.book.filed e
  have jd : Joined u.phase := by rw [p]; exact ⟨nofun, nofun⟩
  have mv {u' : Course G} (a : u'.req = u.req) (b : u'.view.rid = u.view.rid) : Moves u u' :=
    ⟨a, b, fun z => absurd p z.2, (by rw [p]; rintro (z | z) <;> cases z), (by rw [p]; nofun)⟩
  rcases o with _ | ⟨v, _ | y⟩ <;> dsimp only [after] at hr spec
  · obtain rfl := mem_lawWith_pure.1 hr
    exact (Classical.em s'.flag).imp_right fun ok => ⟨fun z => odd ((spec ok).1.odd z), T', k.next f e (u' := { u with phase := .failed }) (mv rfl rfl)
      ⟨(by rintro (z | z | z) <;> cases z),
      fun _ => fl.joined jd, (by rintro (z | z) <;> cases z), nofun, fl.noted⟩ (spec ok).1, .refl _⟩
  · obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
    by_cases ok : s'.flag
    · exact .inl (lawWith_leaves (commits_flag _ _ _ _ ok) _ z hz)
    obtain ⟨nx, rid⟩ := spec ok
    generalize hu : ({ u with view := v, phase := .closing, notes := if u.view.len = 0 then E.notes str else u.notes } : Course G) = u' at nx hz
    obtain ⟨p', req, rid, nt⟩ : u'.phase = .closing ∧ u'.req = u.req ∧ u'.view.rid = u.view.rid ∧
        u'.notes = if u.view.len = 0 then E.notes str else u.notes := hu ▸ ⟨rfl, rfl, rid, rfl⟩
    have e' : put m.runs i n (some u') i n = some u' := Plain.put_self ..
    have lk' := nx.link.phase e' (u' := { u' with phase := .over }) rfl rfl ((nx.link.tied _ _ _ e').phase (by rw [p']; nofun)
      ⟨nofun, nofun, nofun⟩ (fun z => absurd rfl z.2) nofun (by rintro (z | z | z) <;> cases z))
    simp only [put, update_idem, update_self] at lk'
    exact commit_good f (check := true) (k.next f e (u' := { u' with phase := .over }) (mv req rid) ⟨(by rintro (z | z | z) <;> cases z),
      fun z => absurd rfl z.2, (by rintro (z | z) <;> cases z), nofun, fun _ => by dsimp only; rw [rid, nt]; exact not_not.1 q⟩
      (st := ((R', T'), a')) ⟨nx.odd, lk', nx.back, nx.verdict, nx.world, nx.shown⟩) (.refl _) (fun z => odd (nx.odd z)) nx.link p'
      (fun _ => req ▸ rid ▸ fl.joined jd) hz
  · obtain rfl := mem_lawWith_pure.1 hr
    refine (Classical.em s'.flag).imp_right fun ok => ⟨fun z => odd ((spec ok).1.odd z), T', k.next f e
      (u' := { u with view := v, rounds := u.rounds + 1, notes := if u.view.len = 0 then E.notes str else u.notes }) (mv rfl (spec ok).2)
      ⟨?_, fun _ => ?_, ?_, ?_, fun _ => ?_⟩ (spec ok).1, .refl _⟩ <;> dsimp only
    · rw [p]; rintro (z | z | z) <;> cases z
    · rw [(spec ok).2]; exact fl.joined jd
    · rw [p]; rintro (z | z) <;> cases z
    · rw [p]; nofun
    · rw [(spec ok).2]; exact not_not.1 q

end RobustTools.Proof.Batch.Turns
