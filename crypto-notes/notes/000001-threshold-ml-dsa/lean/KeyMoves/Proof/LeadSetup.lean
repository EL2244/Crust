import KeyMoves.Proof.LeadSetupEnd
import KeyMoves.Proof.LeadQuit
import KeyMoves.Statement.Progress

/-! # One set-up beside an honest coordinator -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {X : Type} {ok : Pos T → Val T → Prop} {z z' : X × State T × (ℕ → T.V)} {A : Cheats T X}
  {K : Com T} {kind : Kind} {G I L : Finset ℕ} {s s' : State T}

theorem Ready.crew (h : Reached D C z.2) (a : Ready D z.2.1 K kind G I) : Troupe D (.setup K kind I) (fun j => j.index ∈ G) z.2.1 := by
  obtain ⟨tr, h⟩ := h
  obtain ⟨⟨i, hi⟩, seated, -, lines, -⟩ := a
  exact ⟨fun j _ g => have b := seated _ (of_decide_eq_true g); ⟨(h.seat_ok (.head _) b.1).1, b.2, b.1⟩, fun _ _ _ => ⟨0, rfl⟩,
    fun l hl => lines _ (mem_roles_left.1 hl).2, fun _ => (h.seat_ok (.head _) (seated i hi).1).2.2.2, fun _ _ _ _ g e => by rwa [(Prod.mk.inj e).2]⟩
/-- What one run gives. -/
def Result (D : Design T) (C : Picks T) (A : Cheats T X) (K : Com T) (kind : Kind) (G I : Finset ℕ) (s : State T) (res : Found × Option (Finset ℕ × T.Name))
    (z : X × State T × (ℕ → T.V)) : Prop :=
  Reached D C z.2 ∧ Calm (.setup K kind I) (fun j => j.index ∈ G) (fun _ => none) s z.2.1 ∧ Fair A (fun j => j.index ∈ G) (roles I ∅) res.1 ∧
    match res.2 with | some w => Recorded z.2.1 K kind (G.filter (old · ∉ res.1.map (·.1))) w | none => res.1 ≠ []
/-- One run, from what rounds 0 and 1 leave. -/
theorem Goes.lead_of (hH : Injective D.H) {res} (e : Goes ok (lead D C A K kind G I) z res z') (ready : Ready D z.2.1 K kind G I) (crew : Troupe D (.setup K kind I) (fun j => j.index ∈ G) z.2.1)
    (steady : A.faults = false) (talks : ∀ y z₁, Goes ok (talk D C A (.setup K kind I) fun j => j.index ∈ G) z y z₁ → Reached D C z₁.2 ∧
      Calm (.setup K kind I) (fun j => j.index ∈ G) (fun _ => none) z.2.1 z₁.2.1 ∧ Talked D A True (.setup K kind I) (fun j => j.index ∈ G) y z₁.2.1) :
    Result D C A K kind G I z.2.1 res z' := by
  unfold KeyMoves.lead at e
  extract_lets v good own at e
  replace e := e.bind
  obtain ⟨y, z₁, e₁, e⟩ := e
  extract_lets L F t num stop true_ heard at e
  obtain ⟨h₁, c₁, tk⟩ := talks y z₁ e₁
  have cast (l : Role) : l ∈ roles L ∅ ↔ l ∈ y.cast := by
    simp only [mem_roles_left, L, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨a, i, hi, e⟩ => ?_, fun h => ⟨(mem_roles_left.1 (tk.invited l h)).1, l, h, rfl⟩⟩
    have := (mem_roles_left.1 (tk.invited i hi)).1
    obtain ⟨_, _⟩ := l; obtain ⟨_, _⟩ := i; cases a; cases this; cases e; exact hi
  have halt {out w} (e : Goes ok (stop out) w res z') (h : Reached D C w.2) (c : Calm v good (fun _ => none) z₁.2.1 w.2.1) (f : Fair A good y.cast out)
      (ne : y.found ++ out ≠ []) : Result D C A K kind G I z.2.1 res z' := by
    obtain ⟨rfl, rfl⟩ := e.pure
    exact ⟨h, c₁.trans c, (tk.fair.fair trivial).append (f.mono tk.invited), ne⟩
  have more {out : Found} (ne : out ≠ []) : y.found ++ out ≠ [] := fun e => ne (List.append_eq_nil_iff.1 e).2
  split at e
  · next no =>
    refine halt e h₁ .refl .nil fun e => no ?_
    have : L = I := Finset.ext fun i => ⟨fun h => (mem_roles_left.1 (tk.invited _ ((cast (old i)).1 (mem_roles_left.2 ⟨rfl, h⟩)))).2, fun h =>
      (mem_roles_left.1 ((cast (old i)).2 ((tk.split _ (mem_roles_left.2 ⟨rfl, h⟩)).2 (by simp [(List.append_eq_nil_iff.1 e).1])))).2⟩
    simp only [F, this]; exact ready.2.2.2.2
  rename_i fits; replace fits := not_not.1 fits
  have c : Staged D K kind I L good y := ⟨tk.nodup, tk.invited, tk.apart, cast, fits.wood fun i hi => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (crew.lines _ (tk.invited _ ((cast (old i)).1 (mem_roles_left.2 ⟨rfl, hi⟩))))
    exact Com.mem_all_of_line hx⟩
  have timely {x out} (no : ∀ w : Role × Bool, w ∈ out ↔ w.1 ∈ y.cast ∧ good w.1 = true ∧ A.late x w.1 = true ∧ w.2 = false) (e : out = []) {j}
      (hj : j ∈ y.cast) (g : good j = true) : A.late x j = false := timely_of no hj g (by simp [e])
  have kept {s s' j} (a : Calm v good num s s') (hj : j ∈ y.cast) (g : good j = true) : Kept (K.owner j.index) (some (y.num j)) s s' :=
    a.kept j (tk.invited j hj) g
  -- The task and Send.
  replace e := e.bind; obtain ⟨r₂, z₂, e₂, e⟩ := e
  replace e := e.bind; obtain ⟨r₃, z₃, e₃, e⟩ := e
  extract_lets no at e
  replace e := e.bind; obtain ⟨_, z₄, e₄, e⟩ := e
  replace e := e.now.memory
  extract_lets given part lacks liars formed at e
  obtain ⟨h₂, m₂, c₂, no₂, p₂⟩ := e₂.tasks hH h₁ tk cast fun _ _ _ => ⟨rfl, rfl, fits⟩
  obtain ⟨h₃, c₃, no₃, p₃⟩ := e₃.sends hH c h₂ fun j hj g l => let ⟨r, a, b, d, f, _⟩ := p₂ j hj g (m₂ ▸ l); ⟨r, a, b, d, f⟩
  obtain ⟨h₄, c₄⟩ := e₄.gap hH h₃ steady
  have k₄ := (c₂.trans c₃).trans c₄.none
  split at e
  · exact halt e h₄ k₄ ((Fair.refused no₂).append (.refused no₃)) (more ‹_›)
  rename_i f; replace p₃ := fun j hj g => p₃ j hj g (timely no₃ (List.append_eq_nil_iff.1 (not_not.1 f)).2 hj g)
  have mine {g} (hg : good (old g) = true) (x) : given g x = some (true_ g x) ∧ part g x = true_ g x := by
    have : given g x = some (true_ g x) := if_pos (of_decide_eq_true hg)
    exact ⟨this, by simp only [part, this, Option.getD_some]⟩
  split at e
  · refine halt e h₄ k₄ (fun w hw => ?_) (more ‹_›)
    obtain ⟨x, hx, hw⟩ := List.mem_flatMap.1 hw
    refine (Fair.judge (A := A) (good := good) (fun j hj g => .inr ⟨true_ j.index x, ?_, decide_eq_true ⟨List.length_map _, fun _ => ?_⟩⟩) w hw).imp_left
      fun h => (List.mem_filter.1 h).1
    · rw [(mine (g := j.index) g x).1]
      exact if_pos (decide_eq_true ⟨rfl, .inl g⟩)
    · obtain ⟨hj, ne⟩ := List.mem_filter.1 hj
      exact c₄.wraps ((p₃ j hj g).2 x (mem_rising.1 hx) (of_decide_eq_true ne)).1
  rename_i full
  have parts {g x} (hg : g ∈ L) (hx : x ∈ L) (ne : F.part L g x ≠ []) :
      (part g x).stream = (true_ g x).stream ∧ (part g x).keys.length = (F.part L g x).length ∧ z₄.2.1.Wrapped D (part g x) := by
    obtain ⟨w, a, b⟩ := (passes_judge (List.mem_filter.2 ⟨c.mem hg, decide_eq_true ne⟩)).1
      (by rw [List.flatMap_eq_nil_iff.1 (not_not.1 full) x (mem_rising.2 hx)]; nofun)
    obtain ⟨a, d⟩ := Option.filter_eq_some_iff.1 a
    have : part g x = w := congrArg (Option.getD · _) a
    rw [this]; exact ⟨(of_decide_eq_true d).1, (of_decide_eq_true b).1, (of_decide_eq_true d).2.elim (fun g => .inl ((of_decide_eq_true b).2 g)) id⟩
  -- Complaints.
  replace e := e.bind; obtain ⟨blamed, z₅, e₅, e⟩ := e
  obtain ⟨h₅, c₅, f₅, calm⟩ := e₅.complaints hH h₄ (t := t) (S := True) tk.apart tk.nodup (fun _ h => h) (fun l hl g => ⟨by rw [(c.role hl).1]; rfl, fun i hi b => by
      rw [(c.role hi).1]; exact c.peer (c.role hi).2 (c.wood.part_ne (of_decide_eq_true b).1).1,
      let ⟨r, a, b, d, _⟩ := (p₃ l hl g).1.kept (kept c₄ hl g); ⟨r, .inl a, d, by unfold Run.Waits; rw [d.invite]; exact b⟩⟩) fun l hl i hi g => by
    refine decide_eq_false fun ⟨ne, f⟩ => (Bool.eq_false_iff.1 f) ((Talk.valid_good g).2 ?_)
    have := c₄.tags ((p₃ i hi g).2 _ (c.role hl).2 ne).2
    rw [(mine (g := i.index) g _).2, (c.role hl).1, (c.role hi).1]; exact this
  split at e
  · exact halt e h₅ (k₄.trans c₅) (f₅.fair trivial) (more ‹_›)
  rename_i f; obtain ⟨rfl, valid⟩ := calm (not_not.1 f)
  -- Roots.
  replace e := e.bind; obtain ⟨r₆, z₆, e₆, e⟩ := e
  extract_lets no' at e
  replace e := e.bind; obtain ⟨_, z₇, e₇, e⟩ := e
  replace e := e.now.memory
  extract_lets said mute entry entries su at e
  obtain ⟨h₆, c₆, no₆, p₆⟩ := e₆.rooted hH c h₄ fun x hx g => ⟨(p₃ x hx g).1.kept (kept c₄ hx g), fun i hi ne => by
    obtain ⟨a, b, d⟩ := parts hi (c.role hx).2 ne
    refine ⟨a, b, d, ?_⟩
    have := Talk.valid_tagged (eq_true_of_ne_false fun f => of_decide_eq_false (valid x hx g _ (c.mem hi)) ⟨ne, f⟩)
    rw [(c.role hx).1] at this; exact this⟩
  obtain ⟨h₇, c₇⟩ := e₇.gap hH h₆ steady
  have k₇ := (k₄.trans c₆).trans c₇.none
  replace p₆ := fun j hj g l => (p₆ j hj g l).kept (kept c₇ hj g)
  split at e
  · refine halt e h₇ k₇ ((Fair.refused no₆).append (.judge fun j hj g => ?_)) (more ‹_›)
    rcases l : A.late _ j with _ | _
    · obtain ⟨r, a, -⟩ := p₆ j hj g l
      exact .inr ⟨_, (if_pos g).trans (congrArg _ a.run), rfl⟩
    · rcases said j with _ | a
      exacts [.inl ⟨rfl, _, _, l⟩, .inr ⟨a, rfl, rfl⟩]
  rename_i f; replace p₆ := fun j hj g => p₆ j hj g (timely no₆ (List.append_eq_nil_iff.1 (not_not.1 f)).1 hj g)
  have told {j l} (hj : j ∈ L) (g : good (old j) = true) (hl : l ∈ L.erase j) : entry j l = formed j l := by
    obtain ⟨r, a, -, -, b⟩ := p₆ _ (c.mem hj) g
    have : said (old j) = some fun l => (r.entry D F l).2 := (if_pos g).trans (congrArg _ a.run)
    simp only [entry, this, Option.map_some, Option.getD_some]
    exact congrArg Prod.snd (b l hl)
  split at e
  · -- Disclosure and replay.
    rename_i a b hit
    obtain ⟨ha, hb, lt⟩ := mem_pairs.1 (List.mem_of_find?_eq_some hit)
    have differ := List.find?_some hit
    replace differ := of_decide_eq_true differ
    replace e := e.bind; obtain ⟨shut, z₈, e₈, e⟩ := e
    obtain ⟨h₈, c₈, f₈, -⟩ := e₈.disclosure hH h₇ (t := t) (S := True) tk.apart tk.nodup
      (fun l hl g => let ⟨r, a, b, d, _⟩ := p₆ l hl g; ⟨r, .inl a, d, by omega⟩) fun _ => steady
    refine halt e h₈ (k₇.trans (c₈.calm trivial)) ?_ (more ?_) <;> split_ifs with u w
    · exact f₈.fair trivial
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hj, x, -, -, ne⟩ : j ∈ y.cast ∧ ∃ x ∈ L, F.part L j.index x ≠ [] ∧ part j.index x ≠ true_ j.index x := by simpa only [liars, List.mem_filter, decide_eq_true_eq] using hj
      exact ⟨hj, fun g => (ne (mine (g := j.index) g x).2).elim⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hj, ne⟩ := List.mem_filter.1 hj
      have : j.1 ∈ L ∧ j.2 ∈ L.erase j.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        exacts [⟨ha, mem_erase.2 ⟨lt.ne', hb⟩⟩, ⟨hb, mem_erase.2 ⟨lt.ne, ha⟩⟩]
      exact ⟨c.mem this.1, fun g => (of_decide_eq_true ne (told this.1 g this.2)).elim⟩
    · exact u
    · simpa using w
    · have same : formed a b = formed b a := congrArg Prod.snd (c.formed_symm (part := part) ha hb lt.ne fun g hg x hx ne => by_contra fun n =>
        w (List.ne_nil_of_mem (List.mem_filter.2 ⟨c.mem hg, decide_eq_true ⟨x, hx, ne, n⟩⟩)))
      intro n
      have := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 n)
      exact differ ((not_not.1 (mt decide_eq_true (this (a, b) (by simp)))).trans
        (same.trans (not_not.1 (mt decide_eq_true (this (b, a) (by simp)))).symm))
  -- Accept and Admit.
  rename_i agree
  replace e := e.bind; obtain ⟨r₈, z₈, e₈, e⟩ := e
  extract_lets no'' at e
  replace e := e.bind; obtain ⟨_, z₉, e₉, e⟩ := e
  replace e := e.now.memory
  extract_lets mute' at e
  obtain ⟨h₈, c₈, no₈, p₈⟩ := e₈.accepts hH c h₇ (by simp [entries, Function.comp_def]) (su := su) rfl fun j hj g =>
    let ⟨r, a, b, d, f⟩ := p₆ j hj g; ⟨r, a, b, d, fun l hl => by
      have mem := (c.role hj).2
      have one : (y.formed D K kind I L part j.index l).2 = entry j.index l := (told mem g hl).symm
      obtain ⟨ne, hl'⟩ := mem_erase.1 hl
      rw [f l hl]
      rcases lt_or_gt_of_ne ne with o | o
      · have p := mem_pairs.2 (⟨hl', mem, o⟩ : (l, j.index).1 ∈ L ∧ (l, j.index).2 ∈ L ∧ _)
        exact List.mem_map.2 ⟨_, p, Prod.ext (Prod.ext (min_eq_right o.le).symm (max_eq_left o.le).symm)
          ((not_not.1 (mt decide_eq_true (List.find?_eq_none.1 agree _ p))).trans one.symm)⟩
      · exact List.mem_map.2 ⟨(j.index, l), mem_pairs.2 ⟨mem, hl', o⟩, Prod.ext (Prod.ext (min_eq_left o.le).symm (max_eq_right o.le).symm) one.symm⟩⟩
  obtain ⟨h₉, c₉⟩ := e₉.gap hH h₈ steady
  have k₉ := (k₇.trans c₈).trans c₉.none
  split at e
  · refine halt e h₉ k₉ ((Fair.refused no₈).append fun x hx => ?_) (more ‹_›)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hj, ne⟩ := List.mem_filter.1 hj
    exact ⟨hj, fun g => ⟨rfl, _, j, eq_true_of_ne_false fun l => of_decide_eq_true ne ⟨.inl g, c₉.signed (p₈ j hj g l).1⟩⟩⟩
  rename_i f; obtain ⟨f₁, f₂⟩ := List.append_eq_nil_iff.1 (not_not.1 f)
  replace e := e.bind; obtain ⟨r₁₀, z₁₀, e₁₀, e⟩ := e
  obtain ⟨rfl, rfl⟩ := e.pure
  obtain ⟨h₁₀, c₁₀, no₁₀, p₁₀⟩ := e₁₀.admits hH c h₉
    (fun l hl => (not_not.1 (mt decide_eq_true (List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 f₂) _ (c.mem hl)))).2) fun j hj g =>
      ⟨(crew.calm (c₁.trans k₉)).sits j (tk.invited j hj) g, (p₈ j hj g (timely no₈ f₁ hj g)).2.kept (kept c₉ hj g)⟩
  have stays {j} (hj : j ∈ G.filter (old · ∉ (y.found ++ refused r₁₀).map (·.1))) : old j ∈ y.cast ∧ good (old j) = true ∧ old j ∉ (refused r₁₀).map (·.1) := by
    obtain ⟨g, out⟩ := mem_filter.1 hj
    rw [List.map_append, List.mem_append, not_or] at out
    exact ⟨(tk.split _ (mem_roles_left.2 ⟨rfl, ready.2.2.1 g⟩)).2 out.1, decide_eq_true g, out.2⟩
  exact ⟨h₁₀, (c₁.trans k₉).trans c₁₀, (tk.fair.fair trivial).append ((Fair.refused no₁₀).mono tk.invited), fun j hj => (c.role (stays hj).1).2, fun j hj =>
    let ⟨a, b, d⟩ := stays hj; let ⟨x, u, w, rest⟩ := p₁₀ _ a b (timely_of no₁₀ a b d); ⟨x, u, w rfl, rest⟩⟩

end KeyMoves
