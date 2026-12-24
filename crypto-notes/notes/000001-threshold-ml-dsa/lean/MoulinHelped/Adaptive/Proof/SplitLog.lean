import MoulinHelped.Adaptive.Proof.SplitKin
/-! # The logs stay in step with the tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open MoulinHelped.Adaptive.Tags
variable {G : Setup} {g : Oracles} {s s' : State G} {cs : List (Crowd G)} {C : Crowd G} {a a' : OnlineRun G} {c : ℕ} {i : Party G}
  {d : Transcript G} {w w' : World G} {ds : List (Due G)}

section
omit [Bad]
/-- The step is no step of a tag test. -/
def Untagged (x : Step) : Prop := ∀ k of y sm, x ≠ .tag k of y sm
/-- Logs keep their entries, and new entries are no steps of a test. -/
theorem Logged.same (h : Logged s cs) (tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ ∀ C ∈ cs, Tests C → ∀ k ∈ Icc 2 5, ¬ AtStep C τ.2.1 k)
    (sub : s.tags ⊆ s'.tags) (fwd : ∀ a ∈ s.runs, ∃ b ∈ s'.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ a.log ⊆ b.log)
    (back : ∀ b ∈ s'.runs, ∀ y ∈ b.log, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1 ∧ y ∈ a.log) ∨ Untagged y.1.step) :
    Logged s' cs := by
  refine ⟨fun b hb k of x sm ⟨y, hy, e⟩ => ?_, fun C hC t τ hτ k hk st => ?_⟩
  · obtain ⟨a, ha, e1, e2, m⟩ := (back b hb y hy).resolve_right fun u => u _ _ _ _ e
    obtain ⟨C, hC, t, hk, τ, hτ, r⟩ := h.tag a ha k of x sm ⟨y, m, e⟩
    exact ⟨C, e2 ▸ hC, t, hk, τ, sub hτ, e1 ▸ r⟩
  · obtain ⟨a, ha, e1, e2, y, hy, e⟩ := h.log C hC t τ ((tags τ hτ).resolve_right fun u => u C hC t k hk st) k hk st
    obtain ⟨b, hb, f1, f2, m⟩ := fwd a ha
    exact ⟨b, hb, f1.trans e1, f2.trans e2, y, m hy, e⟩
theorem set_fwd (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (p : a'.party = a.party) (o : a'.own.1 = a.own.1) (l : a.log ⊆ a'.log) :
    ∀ x ∈ s.runs, ∃ b ∈ s'.runs, b.party = x.party ∧ b.own.1 = x.own.1 ∧ x.log ⊆ b.log := fun x hx => by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hx
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  by_cases q : n = c
  · subst q
    obtain rfl := Option.some.inj (hn.symm.trans ha)
    exact ⟨a', e ▸ List.mem_of_getElem? (List.getElem?_set_self lt), p, o, l⟩
  · exact ⟨x, e ▸ List.mem_of_getElem? ((List.getElem?_set_ne (Ne.symm q)).trans hn), rfl, rfl, fun _ => id⟩
/-- A run is replaced, and its new entries are no steps of a test. -/
theorem Logged.set (h : Logged s cs) (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (p : a'.party = a.party) (o : a'.own.1 = a.own.1)
    (l : a.log ⊆ a'.log) (new : ∀ y ∈ a'.log, y ∈ a.log ∨ Untagged y.1.step)
    (tags : ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ ∀ C ∈ cs, Tests C → ∀ k ∈ Icc 2 5, ¬ AtStep C τ.2.1 k) (sub : s.tags ⊆ s'.tags) : Logged s' cs :=
  h.same tags sub (set_fwd ha e p o l) fun b hb y hy => by
    rcases List.mem_or_eq_of_mem_set (e ▸ hb) with hb | rfl
    exacts [.inl ⟨b, hb, rfl, rfl, hy⟩, (new y hy).imp_left fun m => ⟨a, List.mem_of_getElem? ha, p.symm, o.symm, m⟩]
theorem Logged.put (h : Logged s cs) (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c a') (p : a'.party = a.party) (o : a'.own.1 = a.own.1)
    (l : a'.log = a.log) (t : s'.tags = s.tags) : Logged s' cs :=
  h.set ha e p o (l ▸ fun _ => id) (fun _ m => .inl (l ▸ m)) (fun _ m => .inl (t ▸ m)) (t ▸ fun _ => id)
theorem Logged.add (h : Logged s cs) (e : s'.runs = s.runs ++ [a]) (l : a.log = []) (t : s'.tags = s.tags) : Logged s' cs :=
  h.same (fun _ m => .inl (t ▸ m)) (t ▸ fun _ => id) (fun x hx => ⟨x, e ▸ List.mem_append_left _ hx, rfl, rfl, fun _ => id⟩) fun b hb y hy => by
    rcases List.mem_append.1 (e ▸ hb) with hb | hb
    · exact .inl ⟨b, hb, rfl, rfl, hy⟩
    · rw [List.mem_singleton.1 hb, l] at hy; cases hy
end
theorem Logged.called {β : Type} (h : Logged s cs) (a : OnlineRun G) (p : PostCommit G β) : Logged (s.called g a p) cs :=
  h.same (fun _ m => .inl ((called_tags (g := g) p).1 ▸ m)) ((called_tags (g := g) (s := s) (a := a) p).1 ▸ fun _ => id)
    (fun x hx => ⟨x, (called_runs g s a p).symm ▸ hx, rfl, rfl, fun _ => id⟩) fun b hb _ hy => .inl ⟨b, called_runs g s a p ▸ hb, rfl, rfl, hy⟩

theorem sends_tag {f q k} (t : Tests C) (hk : k ∈ Icc 2 5) (x : C.at d = C.lag k) (h : (C.flow g i d).head g = .send f q) : f = C.tagSent i d k := by
  have D := C.does g i d
  generalize (C.flow g i d).asks g = l at D
  rw [h] at D
  generalize e' : PartySteps.send f q = p at D
  obtain ⟨h2, h5⟩ := mem_Icc.1 hk
  have off {n : ℕ} {ρ} (m : C.t = .keygen ρ) (e : C.at d = n) (hn : n < 4) : False := by rw [x, Crowd.lag, m] at e; dsimp only at e; omega
  cases D with
  | tag hb hk' hn =>
    cases e'
    rw [lag_inj (by omega) (by have := (mem_Icc.1 hk').1; omega) (x.symm.trans hn)]
  | key0 m e => exact (off m e (by decide)).elim
  | key1 m e => exact (off m e (by decide)).elim
  | key2 m e => exact (off m e (by decide)).elim
  | key3 m e => exact (off m e (by decide)).elim
  | store _ e => have := lag_inj (C := C) (by omega) (by decide) (x.symm.trans e); omega
  | hand0 m e => have := (lag_bounds (C := C) k).1; omega
  | report => cases e'
  | fail => cases e'
  | load2 => cases e'
  | _ => exact absurd (by rw [‹C.t = _›]) t
theorem tester_of {f q k of y sm} (ok : C.t.Ok) (re : s.Reached C i d) (h : (C.flow g i d).head g = .send f q) (e : f.step = .tag k of y sm) :
    i ∈ C.t.testers := by
  obtain ⟨t, hk, x, -⟩ := step_tag h e
  by_cases c : k = 2
  swap
  · exact (re.rows 2 (by decide) t (x ▸ lag_lt (by decide) (by have := (mem_Icc.1 hk).1; omega))).1
  subst c
  rcases t.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
  · have := (mem_sdiff.1 re.seat).1
    rw [new_make m, union_empty] at this
    rw [Task.testers, if_pos (new_make m)]; exact this
  · rw [Task.testers, if_neg (new_hand ok m)]
    by_contra n
    rw [Crowd.flow_hand m, x, Crowd.lag_hand m] at h
    have : noPool (handCoin C.t i key ρ C.no (C.rep d 1).sum) = .fail := by
      show ((require _).bind _).bind _ = _
      rw [require_bind, if_neg n]; rfl
    have h' : PartySteps.head g (noPool (handCoin C.t i key ρ C.no (C.rep d 1).sum)) = _ := h
    rw [this] at h'; cases h'
/-- A run goes on with the steps of its session. -/
theorem Logged.ends {s₀ : State G} (T : s₀.Tidy g cs) (h : Logged s cs) (ha : s.runs[c]? = some a) (hC : cs[a.own.1]? = some C)
    (u : C.Under a.transcript) {p} (hp : ∀ f q, PartySteps.head g p = .send f q → (C.flow g a.party a.transcript).head g = .send f q ∧
      ∀ k of y sm, f.step = .tag k of y sm → a.party ∈ C.t.testers) : Logged (s.ends g c a p).2 cs := by
  have h' := h.called (g := g) a p
  have ha' : (s.called g a p).runs[c]? = some a := (called_runs g s a p).symm ▸ ha
  have mC := List.mem_of_getElem? hC
  have no : C.no = a.own.1 := (T.crowds.2 _ C hC).1
  unfold State.ends
  generalize s.called g a p = s₁ at h' ha'
  rcases e : p.head g with b | _ | ⟨f, q⟩ | _
  · exact h'.put (a' := a.ready b) ha' (by show List.modify _ _ _ = _; rw [List.modify_eq_set_getElem?, ha']; rfl) rfl rfl rfl rfl
  · exact h'
  swap
  · exact h'
  obtain ⟨fl, te⟩ := hp f q e
  let a' := (a.send f (f.body a.own.2) q s₁.tags).1
  have here : a' ∈ (s₁.sends c a f q).2.runs := List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha').1)
  have sub : s₁.tags ⊆ (s₁.sends c a f q).2.tags := by
    simp only [State.sends, Run.send]; split_ifs
    exacts [List.subset_cons_self .., fun _ => id]
  have fwd := set_fwd (s' := (s₁.sends c a f q).2) (a' := a') ha' rfl rfl rfl (List.subset_cons_self ..)
  refine ⟨fun b hb k of x sm ⟨y, hy, e'⟩ => ?_, fun C' hC' t τ hτ k hk st => ?_⟩
  · have old {b₀} (h₀ : b₀ ∈ s₁.runs) (m : y ∈ b₀.log) (e1 : b₀.party = b.party) (e2 : b₀.own.1 = b.own.1) :
        ∃ C, cs[b.own.1]? = some C ∧ Tests C ∧ k ∈ Icc 2 5 ∧ ∃ τ ∈ (s₁.sends c a f q).2.tags,
          τ.1 = b.party ∧ AtStep C τ.2.1 k ∧ of = C.keyNo ∧ x = C.record τ.2.1 ∧ sm = C.sums τ.2.1 := by
      obtain ⟨C, hC, t, hk, τ, hτ, r⟩ := h'.tag b₀ h₀ k of x sm ⟨y, m, e'⟩
      exact ⟨C, e2 ▸ hC, t, hk, τ, sub hτ, e1 ▸ r⟩
    rcases List.mem_or_eq_of_mem_set hb with hb | rfl
    · exact old hb hy rfl rfl
    rcases List.mem_cons.1 hy with rfl | hy
    swap
    · exact old (List.mem_of_getElem? ha') hy rfl rfl
    obtain ⟨t, hk, at', ef, -⟩ := step_tag fl e'
    have m : a.party ∈ f.echo := by rw [ef]; exact te _ _ _ _ e'
    rw [ef] at e'
    cases e'
    exact ⟨C, hC, t, hk, (a.party, a.transcript, (f.body a.own.2).entry), by simp only [State.sends, Run.send, if_pos m, List.mem_cons_self],
      rfl, ⟨u, at'⟩, rfl, rfl, rfl⟩
  · have old (m : τ ∈ s₁.tags) : ∃ b ∈ (s₁.sends c a f q).2.runs, b.party = τ.1 ∧ b.own.1 = C'.no ∧
        Sent b k C'.keyNo (C'.record τ.2.1) (C'.sums τ.2.1) := by
      obtain ⟨x, hx, e1, e2, y, hy, e⟩ := h'.log C' hC' t τ m k hk st
      obtain ⟨b, hb, f1, f2, l⟩ := fwd x hx
      exact ⟨b, hb, f1.trans e1, f2.trans e2, y, l hy, e⟩
    simp only [State.sends, Run.send] at hτ
    split_ifs at hτ
    swap
    · exact old hτ
    rcases List.mem_cons.1 hτ with rfl | hτ
    swap
    · exact old hτ
    obtain rfl := crowd_unique T hC' mC st.1 u
    exact ⟨a', here, rfl, no.symm, _, List.mem_cons_self, by rw [sends_tag t hk st.2 fl]; rfl⟩
omit [Bad] in
theorem Logged.briefly {p y} (h : Logged s cs) (ha : s.runs[c]? = some a) (hy : s.Briefly g c a p y)
    (hp : ∀ f q, p.head g = .send f q → Untagged f.step) : Logged y.2 cs := by
  let _ : Bad := ⟨fun _ => False⟩
  have h' := h.called (g := g) a p
  unfold State.Briefly at hy
  split at hy
  · rename_i f q e
    obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := hy
    exact h'.set (a := a) (a' := { a with log := (f, { sum := v }) :: a.log }) ((called_runs g s a p).symm ▸ ha) rfl rfl rfl
      (List.subset_cons_self ..) (fun y m => (List.mem_cons.1 m).symm.imp_right fun r => by rw [r]; exact hp f q e) (fun _ => .inl) fun _ => id
  · exact hy ▸ h'
theorem brief_untagged (key : KeyInfo) : Untagged (C.briefSent g i d key).step := by
  unfold Crowd.briefSent; dsimp only; split <;> nofun

theorem logged_answer (hG : G.Ok) (W : Well w g s ds) (h : Logged s (w.crowds ds)) (x : OnlineMove G) (wide : Bool → X Vals) {pad : Pad G}
    (fits : Pad.Fits g pad) : ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Logged r.2 (w.crowds ds) := by
  have same {β : Type} {y : β} {s' : State G} (h : Logged s' (w.crowds ds)) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Logged r.2 (w.crowds ds) := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  have T := W.tidy
  cases x with
  | ora z => exact same h
  | look => exact same h
  | peek c r => rw [fixed_peek]; exact same h
  | next c r p =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have put : Logged (s.put c (a.took r)) (w.crowds ds) := h.put ha rfl rfl rfl rfl rfl
    split
    · exact same h
    · exact same put
    rename_i P tk
    rw [fixed_settle g wide _ _ (put_get ha _)]
    intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have mem := List.mem_of_getElem? ha
    obtain ⟨C, hC, fine⟩ := T.runs a mem
    refine put.ends (a := a.took r) T (put_get ha _) hC (fine.under.1.cons r) fun f q e => ?_
    rcases (truth G g s _ hG T a mem C hC).1 r p P tk with rfl | ⟨rfl, re⟩
    · cases e
    · exact ⟨e, fun _ _ _ _ => tester_of (crowd_facts T (List.mem_of_getElem? hC)).1 re e⟩
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    rename_i a ha
    split
    swap
    · exact same h
    rename_i pool hk
    split_ifs with o
    swap
    · exact same h
    rw [fixed_settle g wide _ _ (waved_get ..)]
    intro y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    have mem := List.mem_of_getElem? ha
    obtain ⟨C, hC, fine⟩ := T.runs a mem
    have one : Logged (s.waved c a pool ts msg) (w.crowds ds) :=
      (h.put (s' := s.put c (a.left pool ts)) ha rfl rfl rfl rfl rfl).add rfl rfl rfl
    obtain ⟨e, re, -⟩ := (truth G g s _ hG T a mem C hC).2 pool ts msg hk o.1 o.2.1 o.2.2.1
    refine one.ends (a := a.wave ts msg) T (waved_get ..) hC (fine.under.1.cons _) fun f q e' => ?_
    have e'' : (C.flow g a.party (a.wave ts msg).transcript).head g = .send f q := (congrArg (PartySteps.head g) e).symm.trans e'
    exact ⟨e'', fun _ _ _ _ => tester_of (crowd_facts T (List.mem_of_getElem? hC)).1 re e''⟩
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same h
    rename_i a ha
    split
    swap
    · exact same h
    rename_i pool hk
    split_ifs
    swap
    · exact same h
    intro y hy
    have one : Logged (s.briefed c a pool ts msg) (w.crowds ds) :=
      (h.put (s' := s.put c (a.left pool ts)) ha rfl rfl rfl rfl rfl).add rfl rfl rfl
    refine one.briefly (briefed_get ..) (briefly_of g wide fits (briefed_get ..) x _ y hy) fun f q e => ?_
    rw [short_eq] at e
    cases e; nofun
  | fastNext c r x =>
    rw [answer_onward]; split
    swap
    · exact same h
    rename_i a k ha hk
    intro y hy
    have one : Logged (s.onward c a r) (w.crowds ds) := h.put ha rfl rfl rfl rfl rfl
    refine one.briefly (onward_get ha r) (briefly_of g wide fits (onward_get ha r) x _ y hy) fun f q e => ?_
    obtain ⟨a', ha', C, hC, ⟨-, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (mem_lookup hk)
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    obtain ⟨C', hC', fine⟩ := T.runs a (List.mem_of_getElem? ha)
    obtain rfl := Option.some.inj (hC.symm.trans hC')
    rw [Crowd.brief_next fine.under.1 hd] at e
    exact (Crowd.brief_fly e).1 ▸ brief_untagged key
theorem logged_enter (W : Well w g s ds) (h : Logged s (w.crowds ds)) {no D} (j r) (wide : Bool → X Vals) (pad : Pad G) (hD : ds[no]? = some D) :
    ∀ y ∈ (fixed g (State.enter (plainHooks wide pad) (entryOf D no j r w) s)).support, Logged y.2 (w.crowds ds) := by
  intro y hy
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hy
  obtain ⟨u, -, hy⟩ := hy
  rw [fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hy
  subst hy
  have hC : (w.crowds ds)[no]? = some (crowdOf w no D) := by rw [Hand.crowds_get, hD]; rfl
  have under : (crowdOf w no D).Under (entryOf D no j r w).transcript := Queue.head_under r
  have at0 : (crowdOf w no D).at (entryOf D no j r w).transcript = 0 := Queue.head_at r
  have fl := entry_flow (e := entryOf D no j r w) W.tidy hC under at0 rfl rfl rfl
  refine (h.add (s' := s.add _) rfl rfl rfl).ends W.tidy (add_get ..) hC under fun f q e => ?_
  rw [fl] at e
  refine ⟨e, fun k _ _ _ e' => ?_⟩
  obtain ⟨-, hk, x, -⟩ := step_tag e e'
  have := (lag_bounds (C := crowdOf w no D) k).1
  have := (mem_Icc.1 hk).1
  omega
theorem logged_first {I v D} (W : Well w g s ds) (h : Logged s (w.crowds ds)) (W' : Well (w'.with I v) g s (ds ++ [D]))
    (e : w'.committed = w.committed) : Logged s ((w'.with I v).crowds (ds ++ [D])) := by
  have len : ds.length = w'.committed.length := e ▸ W.owes.length_eq
  have cr := Up.crowds_with len I v D
  rw [Up.crowds_congr e] at cr
  refine ⟨fun b hb k of x sm m => ?_, fun C hC t τ hτ k hk st => ?_⟩
  · obtain ⟨C, hC, r⟩ := h.tag b hb k of x sm m
    exact ⟨C, by rw [cr, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hC).1]; exact hC, r⟩
  · rcases List.mem_append.1 (cr ▸ hC) with m | m
    · exact h.log C m t τ hτ k hk st
    obtain ⟨-, -, b, hb, nb, -⟩ := tag_under W'.tidy hC hτ st.1
    obtain ⟨C', hC', -⟩ := W.tidy.runs b hb
    have := (List.getElem?_eq_some_iff.1 hC').1
    rw [nb, List.mem_singleton.1 m, Up.crowds_length] at this
    exact absurd this (lt_irrefl _)
omit [Bad] in
theorem logged_congr (h : Logged s (w.crowds ds)) (e : w'.committed.map (·.1) = w.committed.map (·.1)) (t : s'.tags = s.tags)
    (r : s'.runs.map (fun b => (b.party, b.own.1, b.log)) = s.runs.map fun b => (b.party, b.own.1, b.log)) : Logged s' (w'.crowds ds) := by
  let _ : Bad := ⟨fun _ => False⟩
  have one {s s' : State G} (r : s'.runs.map (fun b => (b.party, b.own.1, b.log)) = s.runs.map fun b => (b.party, b.own.1, b.log)) :
      ∀ a ∈ s.runs, ∃ b ∈ s'.runs, b.party = a.party ∧ b.own.1 = a.own.1 ∧ b.log = a.log := fun a ha => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 (r ▸ List.mem_map_of_mem (f := fun b : OnlineRun G => (b.party, b.own.1, b.log)) ha)
    exact ⟨b, hb, congrArg (·.1) e, congrArg (·.2.1) e, congrArg (·.2.2) e⟩
  have h' : Logged s' (w.crowds ds) := h.same (fun _ m => .inl (t ▸ m)) (t ▸ fun _ => id)
    (fun a ha => let ⟨b, hb, e1, e2, e3⟩ := one r a ha; ⟨b, hb, e1, e2, e3 ▸ fun _ => id⟩)
    fun b hb y hy => let ⟨a, ha, e1, e2, e3⟩ := one r.symm b hb; .inl ⟨a, ha, e1, e2, e3 ▸ hy⟩
  have like (n D) : crowdOf w' n D = { crowdOf w n D with E := (crowdOf w' n D).E } := by simp only [crowdOf, of_rids e]
  refine ⟨fun b hb k of x sm m => ?_, fun C hC t τ hτ k hk st => ?_⟩
  · obtain ⟨C, hC, r⟩ := h'.tag b hb k of x sm m
    obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 ((Hand.crowds_get _).symm.trans hC)
    exact ⟨crowdOf w' b.own.1 D, by rw [Hand.crowds_get, hD]; rfl, by rw [like]; exact r⟩
  · obtain ⟨n, D, hD, rfl⟩ := mem_crowds.1 hC
    rw [like] at t st ⊢
    exact h'.log _ (mem_crowds.2 ⟨n, D, hD, rfl⟩) t τ hτ k hk st
theorem logs : Logs := fun _ _ _ _ _ hG W h => ⟨fun x wide _ fits => logged_answer hG W h x wide fits,
  fun _ _ j r wide pad hD _ _ => logged_enter W h j r wide pad hD, fun _ _ _ _ => logged_first W h, fun _ _ => logged_congr h⟩
end MoulinHelped.Adaptive.Rift
