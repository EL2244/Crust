import MoulinHelped.Approvals.Proof.Same
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinMajority
open MoulinHelped.Approvals.Wire (runAt Steps)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G} {f : ℕ → ℕ} {I : GameState G → Prop}

theorem word_sharp (m : Sharp h d z f) (w : OperatorCall G) : Wp k o h (w.answer k) d z fun _ d' _ => Sharp h d' z f := by
  have go {d₁ : Hosts G} (m : Sharp h d₁ z f) (a b) : Sharp h { d₁ with grants := a, approved := b } z f :=
    m.words ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩ rfl rfl rfl
  cases w with
  | key hh roster =>
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify]
    exact ⟨fun _ => go (m.saw _) _ _, fun _ => m.saw _⟩
  | approve hh x y =>
    simp only [OperatorCall.answer, wp_bind, wp_certified, wp_need, wp_modify]
    exact ⟨fun u => wp_own (fun l => (m.saw _).saw _) fun e l _ _ => go ((m.saw _).saw _) _ _, fun _ => m.saw _⟩
  | vouch hh r =>
    simp only [OperatorCall.answer, wp_bind, wp_holding, wp_modify]
    exact wp_own (fun l => m.saw _) fun e l _ _ => ((m.saw _).saw _).words
      ⟨fun _ => id, fun _ => id, fun _ => id, List.subset_cons_self _ _, fun _ => id⟩ rfl rfl rfl
  | withdraw hh y =>
    simp only [OperatorCall.answer, wp_modify]
    exact go m _ _
  | reshare hh joins x old new runs =>
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_certified, wp_need]
    refine ⟨fun u => ?_, fun _ => ((m.saw _).saw _).saw _⟩
    cases joins
    · simp only [Bool.false_eq_true, if_false, wp_bind, wp_map, wp_modify]
      exact wp_own (fun l => (((m.saw _).saw _).saw _).saw _) fun e l u _ => go ((((m.saw _).saw _).saw _).saw _) _ _
    · simp only [if_true, wp_bind, wp_get, wp_need]
      refine ⟨fun _ => ?_, fun _ => ((m.saw _).saw _).saw _⟩
      split
      · simp only [wp_bind, wp_keyHash, wp_need, wp_pure, wp_modify]
        exact ⟨fun _ => go (((((m.saw _).saw _).saw _).saw _).saw _) _ _, fun _ => ((((m.saw _).saw _).saw _).saw _).saw _⟩
      · simp only [wp_bind, wp_pure, wp_modify]
        exact go (((m.saw _).saw _).saw _) _ _
  | restart hh =>
    simp only [OperatorCall.answer, wp_modify]
    have s (a b c) : Grows d { d with grants := a, approved := b, traces := c } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
    refine m.keep (s ..) rfl m.found .refl rfl (fun τ a => ?_) (fun c τ l a b n => ?_) m.apart
    · obtain ⟨τ₀, a₀, rfl⟩ := List.mem_map.1 a; exact m.names τ₀ a₀
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at a
      obtain ⟨τ, a, rfl⟩ := a
      exact (m.lines c τ l a b n).mono (s _ _ _) (by exact List.prefix_rfl) .refl rfl _ l.isOpen id
theorem admits_pays {τ g kind roster name more l} (a : Admits k o h d d'.seen τ g kind roster name more) (gd : Good k o h d z)
    (w : WireFacts o h z) (c : Calm z z') (n : ¬ Clash h d'.seen) (s : Grows d d')
    (r : Reads o h z' l) (e : l.party = τ.party) (e' : l.parts = τ.parts) (tz : l.task.attempts = 0) :
    ∃ x, g = some x ∧ x.r.name = τ.parts.getD 5 [] ∧ Pays d' τ.party x l.task := by
  obtain ⟨ok, hj, -, v, K, ro, se, nm, r⟩ := r
  obtain ⟨v', K', se', p⟩ := a.parts
  have home {y ρ} (u : Home z'.1 y ρ) : (ρ, y) ∈ d.committees := gd.home.2 (by simpa only [Home, c.1] using u)
  have n' : ¬ Clash h d.seen := fun u => n (u.mono s.seen)
  have nw := a.new; have jn := a.joins
  rw [e] at hj; rw [e', p] at r
  generalize l.task = t at ok hj r tz
  cases t with
  | keygen ρ =>
    simp only [List.cons.injEq, and_true] at r
    obtain ⟨⟨-, rfl, -, rfl, -, rfl, rfl⟩, u⟩ := r
    obtain ⟨x, rfl, -, -, -, x1, x2⟩ := a.grant.resolve_left (by decide)
    have nw : τ.new = roster := nw
    exact ⟨x, rfl, by simp [p, x1], show (ρ, x.new) ∈ _ from x2 ▸ nw ▸ s.rosters (home u)⟩
  | batch S key K => exact (batch_tries ok ⟨_, _, _, rfl⟩ tz).elim
  | reshare S key ρ =>
    obtain ⟨new, r, u, u', j₀, pb⟩ := r
    simp only [List.cons.injEq, and_true] at r
    obtain ⟨-, rfl, -, rfl, -, rfl, rfl⟩ := r
    have nw : τ.new = new := nw
    obtain ⟨x, rfl, xm, x0, xj, x1, x2⟩ := a.grant.resolve_left (by decide)
    obtain ⟨k1, k2, k3, k4⟩ := a.key (by decide)
    obtain ⟨e₀, m₀, -, f1, f2⟩ := gd.of_pub (c.pubs ▸ pb)
    have ky := key_inj n k4 (s.seen (gd.filed e₀ m₀).key) (by rw [f1, f2]; simpa using k3.symm)
    have js : τ.joins ↔ τ.party ∉ S := by
      rw [jn, nw]; simp only [decide_eq_true_eq]
      refine ⟨fun v m => ok.2.2.2.1 (gd.roster_of w n' (home u') ((show G.committee τ.party = key.committee from mem_on.1 (ok.1 m)) ▸ v.2)), fun v => ⟨by decide, ?_⟩⟩
      have : G.committee τ.party = ρ := by simpa [Task.parties, Task.receivers, v, mem_on] using (Finset.mem_sdiff.1 hj).1
      exact this ▸ home u'
    have xr : x.r = τ.r := by
      have := a.record
      split_ifs at this with b
      · simpa using this
      · obtain ⟨j', b1, b2⟩ := gd.grants x xm (xj ▸ b)
        exact (Prod.mk.inj (gd.named n' b2 this (b1.trans x0) (x1.trans k2.symm))).2
    exact ⟨x, rfl, by simp [p, x1],
      xj ▸ js, x2 ▸ nw ▸ s.rosters (home u'), xr ▸ k1 ▸ s.rosters (home u), xr ▸ ky.1.trans f1, xr ▸ ky.2.trans f2⟩

variable (o h) in
def replied (d : Hosts G) (c : ℕ) (τ : Trace G) (common private' : Bytes) (stores : Bool) : Hosts G :=
  let τ' := τ.next h common private'; let d₁ : Hosts G := { d.saw (τ.inputs h common) with traces := d.traces.set c τ' }
  if stores then { d₁.saw [keyIn o h τ'.r, imageIn o τ'.r] with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: d.disk } else d₁
theorem respond_iff {c : ℕ} {τ common private'} {P} (e : d.traces[c]? = some τ) (lv : τ.live)
    (free : τ.stores → d.read k (k.host τ.party) τ.new = none) : Wp k o h (act k (.reply c common private')) d z P ↔
      ∀ y z', Makes k o h (.reply c common private') z y z' → P y (replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
  have fin : Wp k o h (do
      let y ← pass (.reply c common private') id
      if τ.stores ∧ 1 < y.length then
        let τ' := τ.next h common private'
        let _ ← τ'.r.keyHash
        modify fun s => { s with disk := (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) :: s.disk }
      pure y) { d.saw (τ.inputs h common) with traces := d.traces.set c (τ.next h common private') } z P ↔ ∀ y z',
        Makes k o h (.reply c common private') z y z' → P y (replied o h d c τ common private' (τ.stores ∧ ∃ b ∈ y, 1 < b.length)) z' := by
    simp only [wp_bind, wp_pass, id]
    refine forall₃_congr fun y z' mk => ?_
    cases y with
    | none => simp [replied]
    | some y =>
      by_cases a : τ.stores ∧ 1 < y.length
      · simp only [if_pos a, wp_bind, wp_keyHash, wp_modify, wp_pure, replied]
        rw [if_pos (by simpa using a)]; rfl
      · simp only [if_neg a, wp_pure, replied]
        rw [if_neg (by simpa using a)]
  rw [← fin]
  simp only [act, respond, wp_bind, wp_get, e, wp_need, lv, true_implies, not_true, false_implies, and_true]
  rw [wp_ite, and_iff_right fun u => (u.2 (free u.1)).elim, forall_prop_of_true fun u => u.2 (free u.1)]
  by_cases n : τ.n = 0
  · rw [if_pos n]; simp only [wp_bind, wp_hashed, wp_modify, wp_ite, Trace.next, Trace.inputs, if_pos n, lv]; exact Iff.rfl
  · rw [if_neg n]; simp only [wp_bind, wp_hashed, wp_modify, wp_pure, wp_ite, Trace.next, Trace.inputs, if_neg n, lv]; exact Iff.rfl
theorem get_add {α : Type} {L : List α} {a b : α} {c : ℕ} (u : (L ++ [a])[c]? = some b) : L[c]? = some b ∨ c = L.length ∧ b = a := by
  by_cases e : c = L.length
  · subst e; simp at u; exact .inr ⟨rfl, u.symm⟩
  · exact .inl (append_ne e ▸ u)

variable (ok : k.Ok) (C : Steps o I) (w : WireFacts o h z) (i : Wire.Tied o h I z.1 z.2) (g : Good k o h d z) (m : Sharp h d z f)
include ok C i m
theorem plain_move {x y} (nr : ∀ c a b, x ≠ .reply c a b) (mk : Makes k o h x z y z') :
    Wrote o h x z y z' ∧ Quiet z.1 z'.1 ∧ Idles z.2 z'.2 :=
  ⟨(wire_step ok C i mk).2, walk_path (b := (y, z'.1)) (answer_quiet (hit := fun _ => True) x nr m.found fun _ _ => trivial) mk,
    ⟨path_extends C mk i.core, fun sn => (path_stays C ok.1 (answer_stepless x nr m.found) mk i.core sn).1⟩,
    fun sn => (path_stays C ok.1 (answer_stepless x nr m.found) mk i.core sn).2⟩
theorem calm_sharp {x y} (nr : ∀ c a b, x ≠ .reply c a b) (mk : Makes k o h x z y z') (s : Grows d d') (e : d'.disk = d.disk) (sp : d'.spent = d.spent)
    (t : d'.traces = d.traces) {c} (u : Wrote o h x z y z' → pubs z'.2 = pubs z.2 ∧ Closed c z.1 z'.1) : Sharp h d' z' f :=
  let ⟨a, q, x⟩ := plain_move ok C i m nr mk; m.still s e sp t q x (u a).1 (u a).2
theorem roster_sharp (ρ data) : Wp k o h (act k (.committee ρ data)) d z fun _ d' z' => Sharp h d' z' f := by
  simp only [act, wp_bind, wp_pass, wp_hashed, wp_modify, wp_pure, id]
  intro y z' mk
  cases y with
  | none => exact calm_sharp (c := 0) ok C i m (fun _ _ _ e => by cases e) mk grows_refl rfl rfl rfl fun u => ⟨by rw [u.1], .inl u.2.1⟩
  | some y =>
    exact calm_sharp (c := 0) ok C i m (fun _ _ _ e => by cases e) mk ⟨fun _ m => List.mem_cons_of_mem _ m, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
      rfl rfl rfl fun u => ⟨by rw [u.1], .inl u.2.1⟩
theorem stop_sharp (c) : Wp k o h (act k (.abort c)) d z fun _ d' z' => Sharp h d' z' f := by
  simp only [act, wp_bind, wp_pass, wp_get, wp_need]
  exact ⟨fun _ y z' mk => calm_sharp ok C i m (fun _ _ _ e => by cases e) mk grows_refl rfl rfl rfl fun u => ⟨u.1.pubs, u.2⟩, fun _ => m⟩
include w g
theorem wave_sharp (c data) : Wp k o h (act k (.sign c data)) d z fun _ d' z' => Sharp h d' z' f := by
  simp only [act, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 m
  rename_i τ a b m' _ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  simp only [wp_bind, wp_need, wp_ite, wp_set, wp_pass, wp_modify, wp_pure, id]
  suffices u : ∀ O y z', Makes k o h (.sign c data) z y z' → match y with
      | some _ => Sharp h { d with opened := O, traces := d.traces ++ [τ] } z' f | none => Sharp h { d with opened := O } z' f from
    ⟨fun _ => ⟨fun _ y z' mk => by have := u ((τ.party, m') :: d.opened) y z' mk; cases y <;> exact this,
      fun _ y z' mk => by have := u d.opened y z' mk; cases y <;> exact this⟩, fun _ => m⟩
  intro O y z' mk
  have s (t) : Grows d { d with opened := O, traces := t } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
  obtain ⟨⟨-, p, -, u⟩, q, x⟩ := plain_move ok C i m (fun _ _ _ e => by cases e) mk
  rcases u with ⟨rfl, u, v⟩ | ⟨sm, l, l', a', b', m'', _, hl, hd, hl', bt, e3, e4, e5, bg⟩
  · exact m.still (c := 0) (s _) rfl rfl rfl q x p (.inl u)
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 sm
  have nz : l'.task.attempts ≠ 0 := e5 ▸ batch_tries (w.links l (List.mem_of_getElem? hl)).1 (by revert bt; cases l.task <;> simp)
  have old {c₁ : ℕ} {l₁} (b : z'.1.links[c₁]? = some l₁) (n : l₁.task.attempts = 0) : z.1.links[c₁]? = some l₁ :=
    (get_add (a := l') (hl' ▸ b)).resolve_right fun v => nz (v.2 ▸ n)
  refine m.keep (s _) rfl q x p (fun τ' a => ?_) (fun c₁ τ₁ l₁ a b n => ?_) fun c₁ c₂ l₁ l₂ a b n n' => m.apart _ _ _ _ (old a n) (old b n') n n'
  · rcases List.mem_append.1 a with a | a
    exacts [m.names _ a, List.mem_singleton.1 a ▸ m.names _ (List.mem_of_getElem? e1)]
  · have lt : c₁ < d.traces.length := g.traces.1 ▸ (List.getElem?_eq_some_iff.1 (old b n)).1
    exact (m.lines c₁ τ₁ l₁ ((List.getElem?_append_left lt).symm.trans a) (old b n) n).mono (s _) (by exact List.prefix_rfl) x.1 rfl τ₁.live l₁.isOpen id
theorem start_tail {j data τ gr kind roster name more} (l : List Bytes) (e : decodeParts data = some τ.parts) (sj : τ.party = j)
    (a : Admits k o h d (l ++ d.seen) τ gr kind roster name more) : ∀ y z', Makes k o h (.start j data) z y z' → match y with
      | some _ => ¬ Clash h (l ++ d.seen) → ∃ f', Sharp h { d.saw l with
          grants := gr.elim d.grants d.grants.erase, spent := gr.toList.map (j, ·) ++ d.spent, traces := d.traces ++ [τ] } z' f'
      | none => ¬ Clash h (l ++ d.seen) → ∃ f', Sharp h (d.saw l) z' f' := fun y z' mk => by
  obtain ⟨⟨c, u⟩, q, x⟩ := plain_move ok C i m (fun _ _ _ e => by cases e) mk
  rcases u with ⟨rfl, u⟩ | ⟨sm, L, hl, e1, e2, e3⟩
  · exact fun _ => ⟨f, m.still (c := 0) (grows_saw l) rfl rfl rfl q x c.pubs (.inl u)⟩
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 sm
  intro n
  set d₁ : Hosts G := { d.saw l with
    grants := gr.elim d.grants d.grants.erase, spent := gr.toList.map (j, ·) ++ d.spent, traces := d.traces ++ [τ] }
  have s : Grows d d₁ := ⟨fun _ => id, fun _ => id, List.subset_append_right .., fun _ => id, List.subset_append_right ..⟩
  have low {c₁ : ℕ} {l₁} (b : z.1.links[c₁]? = some l₁) (tz : l₁.task.attempts = 0) : c₁ ≠ z.1.links.length ∧ f c₁ < d.spent.length := by
    have lt := (List.getElem?_eq_some_iff.1 b).1
    obtain ⟨_, v, -⟩ := (m.lines c₁ _ l₁ (List.getElem?_eq_getElem (g.traces.1 ▸ lt)) b tz).paid
    exact ⟨lt.ne, by simpa using (List.getElem?_eq_some_iff.1 v).1⟩
  refine ⟨update f z.1.links.length d.spent.length, m.keep s rfl q x c.pubs (fun τ' b jn => ?_) (fun c₁ τ₁ l₁ a₁ b tz => ?_) fun c₁ c₂ l₁ l₂ b b' tz tz' v => ?_⟩
  · rcases List.mem_append.1 b with b | b
    · exact m.names _ b jn
    obtain rfl := List.mem_singleton.1 b
    obtain ⟨v', K', se', p⟩ := a.parts
    obtain ⟨y, rfl, -, -, -, y1, -⟩ := a.grant.resolve_left fun k2 => by simp [a.joins, k2] at jn
    have := a.record
    rw [if_pos jn] at this
    rw [← Option.some.inj this, y1, p]; rfl
  · rcases get_add (hl ▸ b) with b | ⟨rfl, rfl⟩
    · have lt : c₁ < d.traces.length := g.traces.1 ▸ (List.getElem?_eq_some_iff.1 b).1
      exact (m.lines c₁ τ₁ l₁ ((List.getElem?_append_left lt).symm.trans a₁) b tz).mono s (by simp [d₁]) x.1 (update_of_ne (low b tz).1 ..) τ₁.live l₁.isOpen id
    obtain rfl : τ = τ₁ := by simpa [d₁, ← g.traces.1] using a₁
    obtain ⟨y, rfl, y1, y2⟩ := admits_pays (d' := d₁) a g w c n s ((wire_step ok C i mk).1.reads l₁ (by simp [hl])) (e1.trans sj.symm)
      (Option.some.inj (e2.symm.trans e)) tz
    exact ⟨⟨y, by simp [d₁, sj], y1, y2⟩, fun _ u => (u e3).elim⟩
  · rcases get_add (hl ▸ b) with b | ⟨rfl, rfl⟩ <;> rcases get_add (hl ▸ b') with b' | ⟨e₄, e₅⟩
    · rw [update_of_ne (low b tz).1, update_of_ne (low b' tz').1] at v; exact m.apart _ _ _ _ b b' tz tz' v
    · rw [e₄, update_of_ne (low b tz).1, update_self] at v; exact ((low b tz).2.ne v).elim
    · rw [update_of_ne (low b' tz').1, update_self] at v; exact ((low b' tz').2.ne v.symm).elim
    · exact e₄.symm
theorem start_sharp (j data) : Wp k o h (act k (.start j data)) d z fun _ d' z' => ¬ Clash h d'.seen → ∃ f', Sharp h d' z' f' := by
  have gd := g
  simp only [act, starting, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 fun _ => ⟨f, m⟩
  rename_i v kind K roster seats name more e
  simp only [wp_bind, wp_need]
  refine ⟨fun gr => ?_, fun _ => fun _ => ⟨f, m⟩⟩
  split
  swap; · exact wp_failure.2 fun _ => ⟨f, m⟩
  rename_i r er
  generalize en : (if kind = 3 then more.headD [] else roster) = new at *
  generalize ej : decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) = joins at *
  generalize eg : (if kind = 2 ∨ kind = 4 then none else d.grants.find? _) = g at *
  have a (l : List Bytes) (u : kind ≠ 1 → r.committee = roster ∧ r.name = name ∧ more.getLast? = some (keyOf o h r.rho r.t) ∧ keyIn o h r ∈ l) :
      Admits k o h d l ⟨j, v :: [kind] :: K :: roster :: seats :: name :: more, r, new, decide (kind = 1), joins, 0, [], true⟩ g kind roster name more := by
    refine ⟨⟨_, _, _, rfl⟩, en.symm, rfl, ej.symm, or_iff_not_imp_left.2 fun k2 => ?_, ?_, u⟩
    · obtain ⟨x, mx, -⟩ := gr.resolve_left k2
      obtain rfl : g = some x := mx
      rw [if_neg k2] at eg
      exact ⟨x, rfl, List.mem_of_find?_eq_some eg, by simpa using List.find?_some eg⟩
    · show if joins then _ else _
      split_ifs at er ⊢ with b
      · exact er
      · obtain ⟨e', b1, rfl⟩ := Option.map_eq_some_iff.1 er
        obtain ⟨b2, b3⟩ := Option.filter_eq_some_iff.1 b1
        obtain rfl : e'.1 = j := by simpa using b3
        exact (read_some b2).1
  simp only [wp_ite, wp_bind, wp_keyHash, wp_need, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun _ => ⟨fun u y z' mk => ?_, fun _ _ => ⟨f, m.saw _⟩⟩, fun k1 y z' mk => ?_⟩
  · have := start_tail ok C w i gd m [keyIn o h r, imageIn o r] e rfl (a _ fun _ => ⟨u.1, u.2.1, u.2.2, by simp⟩) y z' mk
    cases y <;> exact this
  · have := start_tail ok C w i gd m [] e rfl (a _ fun u => (k1 u).elim) y z' mk
    cases y <;> exact this
end MoulinHelped.Approvals.Exact
