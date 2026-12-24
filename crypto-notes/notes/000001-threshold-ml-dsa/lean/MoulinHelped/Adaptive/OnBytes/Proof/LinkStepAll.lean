-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepAll`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepFall
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepRelay
import MoulinHelped.Adaptive.OnBytes.Proof.FastStepVault
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {tabs : Tabs G} {names names' : ℕ → Party G → Prop} {w w' : World G} {s : State G} {z z' : Stand G} {fl op ln ln'}

theorem lookup_ne_none {ι γ : Type} [DecidableEq ι] {l : List ι} {m : List (ι × γ)} (h : List.Forall₂ (fun j b => b.1 = j) l m) (j : ι) :
    m.lookup j ≠ none ↔ j ∈ l := by
  induction h with
  | nil => simp
  | @cons a b _ _ e _ ih =>
    obtain ⟨b, c⟩ := b; subst e
    by_cases q : j = b
    · simp [q]
    · rw [List.lookup_cons, beq_eq_false_iff_ne.2 q]; simp [ih, q]
/-- The tables of pads that half keeps by context agree with those of the game by transcript. -/
structure Tied (L : List (Link G × Transcript G)) (tabs : Tabs G) (links : Lst G) : Prop where
  both : ∀ y ∈ L, ∃ T, tabs.lookup (padKey y.1) = some T ∧ links.lookup y.2 = some T
  keys : ∀ I, ¬ Real I → (tabs.lookup I).isSome → ∃ y ∈ L, padKey y.1 = I
  pads : ∀ d, (links.lookup d).isSome → ∃ y ∈ L, y.2 = d
theorem padKey_not_real (l : Link G) : ¬ Real (padKey l) := by simp [Real, padKey]
variable {L : List (Link G × Transcript G)} {links : Lst G}
theorem Tied.mono {tabs₁ : Tabs G} (h : Tied L tabs links) (e : ∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I) : Tied L tabs₁ links :=
  ⟨fun y m => by rw [e _ (padKey_not_real _)]; exact h.both y m, fun I hI c => h.keys I hI (by rwa [← e I hI]), h.pads⟩
theorem Tied.lookup (h : Tied L tabs links) (l : Link G) (d) (iff : ∀ y ∈ L, padKey y.1 = padKey l ↔ y.2 = d) :
    tabs.lookup (padKey l) = links.lookup d := by
  rcases e : links.lookup d with _ | T
  · rcases e' : tabs.lookup (padKey l) with _ | T'
    · rfl
    · obtain ⟨y, hy, q⟩ := h.keys _ (padKey_not_real l) (by simp [e'])
      obtain ⟨T₁, -, h2⟩ := h.both y hy
      rw [(iff y hy).1 q, e] at h2; cases h2
  · obtain ⟨y, hy, q⟩ := h.pads d (by simp [e])
    obtain ⟨T₁, h1, h2⟩ := h.both y hy
    rw [q, e] at h2; cases h2
    rw [← (iff y hy).2 q]; exact h1
theorem Tied.add (h : Tied L tabs links) (l : Link G) (d) (iff : ∀ y ∈ L, padKey y.1 = padKey l ↔ y.2 = d) {T} (e : links.lookup d = some T) :
    Tied ((l, d) :: L) tabs links := by
  refine ⟨fun y m => ?_, fun I hI c => (h.keys I hI c).imp fun y u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩,
    fun d' c => (h.pads d' c).imp fun y u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩⟩
  rcases List.mem_cons.1 m with rfl | m
  · exact ⟨T, (h.lookup l d iff).trans e, e⟩
  · exact h.both y m
theorem lookup_append_none {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a b : α} {v : β} (h : l.lookup a = none) :
    (l ++ [(a, v)]).lookup b = if b = a ∧ l.lookup b = none then some v else l.lookup b := by
  induction l with
  | nil => by_cases e : b = a <;> simp [e]
  | cons p l ih =>
    obtain ⟨x, w⟩ := p
    by_cases e : b = x
    · subst e; simp [List.lookup_cons]
    · have hx : a ≠ x ∨ True := .inr trivial
      simp only [List.cons_append, List.lookup_cons, beq_false_of_ne e]
      by_cases e' : a = x
      · subst e'; simp [List.lookup_cons] at h
      · simp only [List.lookup_cons, beq_false_of_ne e'] at h; exact ih h
theorem Tied.grow (h : Tied L tabs links) (l : Link G) (d) (iff : ∀ y ∈ L, padKey y.1 = padKey l ↔ y.2 = d) (e : links.lookup d = none) (π : Table G) :
    Tied ((l, d) :: L) ((padKey l, π) :: tabs) (links ++ [(d, π)]) := by
  have e0 := (h.lookup l d iff).trans e
  refine ⟨fun y m => ?_, fun I hI c => ?_, fun d' c => ?_⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨π, by simp, by rw [lookup_append_none e]; simp [e]⟩
    · obtain ⟨T, h1, h2⟩ := h.both y m
      have ne : padKey y.1 ≠ padKey l := fun q => by rw [(iff y m).1 q, e] at h2; cases h2
      refine ⟨T, by simp only [List.lookup_cons, beq_false_of_ne ne]; exact h1, ?_⟩
      rw [lookup_append_none e]; simp [h2]
  · by_cases q : I = padKey l
    · exact ⟨(l, d), List.mem_cons_self .., q.symm⟩
    · simp only [List.lookup_cons, beq_false_of_ne q] at c
      exact (h.keys I hI c).imp fun y u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩
  · rw [lookup_append_none e] at c
    by_cases q : d' = d
    · exact ⟨(l, d), List.mem_cons_self .., q.symm⟩
    · simp only [q, false_and, if_false] at c
      exact (h.pads d' c).imp fun y u => ⟨List.mem_cons_of_mem _ u.1, u.2⟩
variable (k : Kit G) (g : (z : Ora ⊕ Cell) → Two Ora.Ans Cell.Ans z)
theorem move_le (x : Vault G) (m : Move G) (sh : HiddenStore G) {F F'} (h : avg (fixed (fun z => g (.inl z)) (z.answer (.move m)))
    (fun y => F (y.1, y.2, sh, tabs)) ≤ avg (fixed (fun z => g (.inl z)) (z'.answer (.move m))) fun y => F' (y.1, y.2, sh)) :
    avg (fixed g ((bare (.move m)).serve (filled k x) (z, sh, tabs))) F ≤ avg (fixed g ((bare (.move m)).serve (lowI k) (z', sh))) F' := by
  rw [serve_bare, serve_bare]
  simp only [filled, lowI, fixed_map, avgM, fixed_ora]
  exact h
theorem SRel.late (h : SRel names tabs z z') (s o) : SRel names tabs { z with s := s, opened := o } { z' with s := s, opened := o } :=
  ⟨by rw [h.eq], h.bears, h.w⟩
theorem SRel.opened (h : SRel names tabs z z') : z'.opened = z.opened := by rw [h.eq]
theorem after_le (h : SRel names tabs z z') (x : Vault G) (m : OnlineMove G) (hs : ∀ c ts msg v, m ≠ .fastSign c ts msg v)
    (hn : ∀ c r v, m ≠ .fastNext c r v) (sh : HiddenStore G) {F F'}
    (hF : ∀ y z₁ z₁', SRel names tabs z₁ z₁' → z₁'.links = z'.links → F (y, z₁, sh, tabs) ≤ F' (y, z₁', sh)) :
    avg (fixed g ((bare (.move (.online m))).serve (filled k x) (z, sh, tabs))) F ≤
      avg (fixed g ((bare (.move (.online m))).serve (lowI k) (z', sh))) F' := by
  refine move_le k g x _ sh ?_
  simp only [answer_online _ _ hs hn, fixed_map, avgM, h.fallen, h.s, h.opened]
  exact avg_le_avg fun _ _ => hF _ _ _ (h.late ..) rfl
theorem look_le (h : SRel names tabs z z') (x : Vault G) (sh : HiddenStore G) {F F'} (hF : ∀ y, F (y, z, sh, tabs) ≤ F' (y, z', sh)) :
    avg (fixed g ((bare (.move (.online .look))).serve (filled k x) (z, sh, tabs))) F ≤
      avg (fixed g ((bare (.move (.online .look))).serve (lowI k) (z', sh))) F' := by
  refine move_le k g x _ sh ((avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
  obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
  obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
  exact hF _
theorem stop_eq (e : ℕ) : Stand.answer (.move (.abort e)) (⟨fl, w, s, op, ln⟩ : Stand G) = letI := Bad.of fl.toFinset
    (fun r => (r.1, ⟨fl, r.2.1, r.2.2, op, ln⟩)) <$> (fun r => (r.1.1, r.1.2, r.2)) <$> (answer Task.plan (plainMode realHooks) (.abort e) w).run s := rfl
theorem stop_le (h₀ : SRel names tabs ⟨fl, w, s, op, ln⟩ ⟨fl, w', s, op, ln'⟩) (l : Link G) {e : ℕ} (he : l.runBelow = .inl e)
    (hs : ∀ a ∈ w.runs[e]?, a.party = l.party ∧ a.transcript.task = l.task ∧ l.seeds.length = seedCount l.task a.party) (sh : HiddenStore G) {F F'}
    (hF₀ : ∀ y z₁ z₁' sh₁, SRel names tabs z₁ z₁' → z₁'.links = ln' → F (y, z₁, sh₁, tabs) ≤ F' (y, z₁', sh₁)) :
    avg (fixed g (((Vault.abort l).answer true).serve (filled k (.abort l)) (⟨fl, w, s, op, ln⟩, sh, tabs))) F ≤
      avg (fixed g (((Vault.abort l).answer true).serve (lowI k) (⟨fl, w', s, op, ln'⟩, sh))) F' := by
  letI := Bad.of fl.toFinset
  have h : WRel names tabs w w' := h₀.w
  have hF (y w₁ w₁' sh₁) (r : WRel names tabs w₁ w₁') : F (y, ⟨fl, w₁, s, op, ln⟩, sh₁, tabs) ≤ F' (y, ⟨fl, w₁', s, op, ln'⟩, sh₁) := hF₀ _ _ _ _ ⟨rfl, h₀.bears, r⟩ rfl
  simp only [Vault.answer, he]
  refine (congrArg (fun p => avg (fixed g p) F) (Law.serve_bind ..)).trans_le
    (le_of_le_of_eq ?_ (congrArg (fun p => avg (fixed g p) F') (Law.serve_bind ..)).symm)
  refine (congrArg (avg · F) (fixed_bind ..)).trans_le (le_of_le_of_eq ?_ (congrArg (avg · F') (fixed_bind ..)).symm)
  rw [avgB, avgB]
  refine move_le k g _ _ sh ?_
  rw [stop_eq, stop_eq, answer_stop, answer_stop]
  refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
  rcases ha : w.runs[e]? with _ | a
  · rw [h.miss ha]
    exact (avg_pure ..).trans_le ((hF none _ _ sh h).trans_eq (avg_pure (none, (⟨fl, w', s, op, ln'⟩ : Stand G), sh) F').symm)
  obtain ⟨a', ha', u⟩ := h.get ha
  obtain ⟨e1, e2, e3⟩ := hs a ha
  have q := h.quit u
  rw [ha']
  by_cases c : a.wait.isSome ∧ a.transcript.task.attempts ≠ 0 ∧ a.transcript.past ≠ [] ∧ ∀ y ∈ a.log.head?, ¬ y.1.step matches .commit
  · have c' : a'.wait.isSome ∧ a'.transcript.task.attempts ≠ 0 ∧ a'.transcript.past ≠ [] ∧ ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit := by
      rwa [u.wait, u.dg, u.log]
    obtain ⟨x, t, ex⟩ := List.exists_cons_of_ne_nil c.2.2.1
    have al := u.alike (w := w) h.tables (I := _) (by simp only [Transcript.sid, ex, List.getLast?_cons]; rfl)
    dsimp only
    rw [if_pos (by exact c), if_pos (by exact c')]
    refine (sec_le k g _ (Secs.seq (P' := fun _ => True) (secs_seeds l _ a.own.2) (secs_keys l (w.own a).streams) fun _ _ => trivial)
      _ _ sh fun b sh₁ _ => hF b _ _ sh₁ q).trans_eq (congrArg (fun p => avg (fixed g p) F') ?_)
    refine (Law.serve_bind ..).trans (Eq.trans ?_ (Law.serve_bind ..).symm)
    rw [serve_map, serve_map, seeds_eq k l (d' := a'.own.2) fun c hc => u.dith c (by rwa [e3, ← e2] at hc)]
    refine congrArg _ (funext fun r => (serve_map ..).trans (Eq.trans ?_ (serve_map ..).symm))
    rw [keys_eq k l (e1 ▸ e2 ▸ al.keys)]
  · have c' : ¬ (a'.wait.isSome ∧ a'.transcript.task.attempts ≠ 0 ∧ a'.transcript.past ≠ [] ∧ ∀ y ∈ a'.log.head?, ¬ y.1.step matches .commit) := by
      rwa [u.wait, u.dg, u.log]
    dsimp only
    rw [if_neg (by exact c), if_neg (by exact c')]
    exact (avg_pure ..).trans_le ((hF none _ _ sh q).trans_eq (avg_pure (none, (⟨fl, _, s, op, ln'⟩ : Stand G), sh) F').symm)
theorem names_mono (μ : Watch G) (z sh) (x : Vault G) (y) (e j) (h : μ.Names e j) : (μ.note z sh x y).Names e j := by
  obtain ⟨v, hv, u⟩ := h
  refine ⟨v, ?_, u⟩
  unfold Watch.note
  dsimp only
  split
  · rename_i l _ _ _
    cases l.runBelow with
    | inl e => dsimp only [Sum.elim_inl]; split_ifs; exacts [List.mem_cons_of_mem _ hv, hv, hv]
    | inr e => exact hv
  all_goals exact hv
theorem names_eq {e : ℕ} {p : Private G} (h : ∀ a ∈ z.w.runs[e]?, ∀ j, p.named j ≠ none → j ∈ z.fallen ∨ a.transcript.task matches .keygen _) :
    z.names e p = p := by
  unfold Stand.names
  split_ifs with c
  · obtain ⟨a, ha, c⟩ := c
    refine congrArg (fun n => ({ p with named := n } : Private G)) (funext fun j => ?_)
    split_ifs with m
    · rfl
    · by_contra q
      refine (h a ha j fun u => q u.symm).elim m fun u => c ?_
      rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at u
      · rfl
      · rfl
      · cases u
  · rfl
theorem reply_at (fit : G.Fit) (μ : Watch G) (h : SRel μ.Names tabs z z') {l : Link G} {r p e} (he : l.runBelow = .inl e) (hx : μ.Steps z (.step l r p))
    {nm : Party G → Option (PairStreams × PairStreams)} (hnm : ∀ j, nm j ≠ none ↔ j ∈ others l ∧ l.n = 1 ∧ j ∈ l.apart)
    (new : l.n = 1 → ∀ j, nm j ≠ none → names' e j) (mono : ∀ e j, μ.Names e j → names' e j) (sh : HiddenStore G) (d₀ v₀) {F F'}
    (hF : ∀ x z₁ z₁' tabs₁, SRel names' tabs₁ z₁ z₁' → (∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I) → z₁'.links = z'.links →
      F (x, z₁, sh, tabs₁) ≤ F' (x, z₁', sh)) :
    avg (fixed g ((bare (.reply e r { p with named := nm } d₀ v₀)).serve (filled k (.step l r p)) (z, sh, tabs))) F ≤
      avg (fixed g ((bare (.reply e r { p with named := nm } d₀ v₀)).serve (lowI k) (z', sh))) F' := by
  simp only [Watch.Steps, he, Sum.elim_inl] at hx
  obtain ⟨a, ha, hw, hs, ht, -, hn, h2, hl, h1, hd, hc, hv⟩ := hx
  obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
  obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
  letI := Bad.of fl'.toFinset
  have hr : WRel μ.Names tabs w w' := h.w
  have ne : Stand.names (⟨fl', w', s', op', ln'⟩ : Stand G) e { p with named := nm } = { p with named := nm } := names_eq fun a' ha' j q => by
    obtain ⟨b, hb, u⟩ := hr.get' ha'
    obtain rfl : b = a := Option.some.inj (hb.symm.trans ha)
    rw [u.dg, ht]
    exact (h1 ((hnm j).1 q).2.1).2.2.1 j ((hnm j).1 q).2.2
  have := reply_le (names' := names') (s := s') (nm := nm) g (ok_at fit h.bears) hr ha hw hs ht hn h2 hl
    (fun c => ⟨(h1 c).1, (h1 c).2.1, fun j m => ((h1 c).2.2.1 j m).imp_left mem_bad.2, fun j m q => (h1 c).2.2.2 j m (mem_bad.1 q)⟩) hd hc hv
    (fun c j => ⟨by rw [hnm]; simp [c], new c j⟩) mono
    (F := fun y t => F (y.1, ⟨fl', y.2.1, y.2.2, op', ln⟩, sh, t)) (F' := fun y => F' (y.1, ⟨fl', y.2.1, y.2.2, op', ln'⟩, sh))
    fun x w₁ w₁' s₁ tabs₁ q nr => hF _ _ _ _ ⟨rfl, h.bears, q⟩ nr rfl
  rw [serve_bare, serve_bare]
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · simp only [filled, ← ite_bind', fixed_bind, fixed_map, avgB, avgM, fixed_ora, StepCall.answer]
  · simp only [lowI, stepI, Stand.answer, Stand.move, fixed_map, avgM, fixed_ora]
    rw [ne]; rfl
theorem secs_pads (l : Link G) : Secs (fun _ => True) (l.pads true) :=
  (secs_mapM (Q := fun _ _ => True) _ fun _ => Secs.seq (secs_safely _) (secs_safely _) fun _ _ => trivial).map fun _ _ => trivial
theorem secs_signed (l : Link G) (y j) : Secs (fun _ => True) (l.signed y j) := Secs.seq (secs_safely _) (secs_safely _) fun _ _ => trivial
theorem secs_repad (l : Link G) : Secs (fun _ => True) (l.repad true) := by
  refine (secs_mapM (Q := fun _ _ => True) _ fun j => (secs_signed l _ j).bind fun _ _ => Secs.map (P := fun _ => True) ?_ fun _ _ => trivial).map fun _ _ => trivial
  split_ifs
  exacts [secs_signed l l.sid j, trivial]
theorem openPre_spec {c ts msg} {s : State G} {q} (h : openPre c ts msg s = some q) : ∃ a, s.runs[c]? = some a ∧
    a.party ∈ a.transcript.task.signers ∧ ∃ a₁, q.2.1.runs[q.1]? = some a₁ ∧ a₁.party = a.party ∧
      a₁.transcript = ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩ := by
  unfold openPre at h
  rcases h1 : s.runs[c]? with _ | a <;> simp only [h1] at h
  · cases h
  rcases h2 : a.result with _ | _ | pool <;> simp only [h2] at h
  · cases h
  · cases h
  split_ifs at h with hc
  cases h
  refine ⟨a, rfl, hc.2.2.2, ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩,
    ?_, rfl, rfl⟩
  simp [List.getElem?_append_right, List.length_set]
theorem nextPre_spec {c r} {s : State G} {q} (h : nextPre c r s = some q) : ∃ a, s.runs[c]? = some a ∧
    q.1.runs[c]? = some { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } := by
  unfold nextPre at h
  rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only [h1, h2] at h <;> try cases h
  refine ⟨a, rfl, ?_⟩
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h1).1]
theorem SRel.retab {tabs₁ : Tabs G} (h : SRel names tabs z z') (e : realOf tabs₁ = realOf tabs) : SRel names tabs₁ z z' := by
  refine ⟨h.eq, h.bears, ?_⟩
  obtain ⟨tb, tg, ps, ln, rn⟩ := h.w
  exact @WRel.mk (Bad.of z.fallen) G names tabs₁ _ _ (tb.trans e.symm) tg ps ln fun e' a a' u u' => e ▸ rn e' a a' u u'
theorem lookup_map' {α β γ : Type} [BEq β] (l : List α) (k : α → β) (v : α → γ) (d : β) :
    (l.map fun x => (k x, v x)).lookup d = (l.find? fun x => d == k x).map v := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.lookup_cons, List.find?_cons]; cases d == k x <;> simp [ih]
theorem find?_filter_of {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x, q x = true → p x = true) : (l.filter p).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases hq : q x = true
    · simp [h x hq, hq]
    · cases hp : p x <;> simp [hq, ih]
theorem find?_none_of {α : Type} (l : List α) (p q : α → Bool) (h : ∀ x, q x = true → p x = false) : (l.filter p).find? q = none := by
  rw [List.find?_eq_none]; intro x hx; have := (List.mem_filter.1 hx).2; exact fun e => by simp [h x e] at this
theorem find?_of_lookup {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (a : α) (b : β) (h : l.lookup a = some b) :
    l.find? (fun x => a == x.1) = some (a, b) := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    by_cases e : a = k
    · subst e; simp only [List.lookup_cons, beq_self_eq_true] at h; cases h; simp
    · simp only [List.lookup_cons, beq_false_of_ne e] at h; simp [List.find?_cons, beq_false_of_ne e, ih h]
theorem padsOk_of (μ : Watch G) (h : Tied μ.pads tabs z'.links) (tr : ∀ y ∈ μ.pads, y.2 = ⟨y.1.task, y.1.past⟩) :
    PadsOk (μ.pads.map (·.1)) tabs z' := by
  intro j l hl
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
  simp only [padsOf, Stand.history]
  rw [lookup_map' _ (fun l : Link G => (⟨l.task, l.past⟩ : Transcript G)), lookup_map' _ (fun x : Transcript G × Table G => x.1)]
  by_cases hj : j ∈ y.1.task.signers
  · obtain ⟨T, h1, h2⟩ := h.both y hy
    rw [tr y hy] at h2
    rw [find?_filter_of _ _ _ (fun x e => by simp only [beq_iff_eq] at e; rw [← (Transcript.mk.inj e).1]; simpa using hj),
      find?_filter_of _ _ _ (fun x e => by simp only [beq_iff_eq] at e; rw [← congrArg Transcript.task e]; simpa using hj)]
    rw [find?_of_lookup _ _ _ h2]
    rcases hf : List.find? (fun x : Link G => (⟨y.1.task, y.1.past⟩ : Transcript G) == ⟨x.task, x.past⟩) (μ.pads.map (·.1)) with _ | l'
    · exact absurd (List.find?_eq_none.1 hf y.1 hl) (by simp)
    have pk := List.find?_some hf
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hf)
    simp only [beq_iff_eq] at pk
    obtain ⟨T', h1', h2'⟩ := h.both y' hy'
    rw [tr y' hy', ← pk, h2] at h2'; cases h2'
    rw [hf]; simp only [Option.map_some, h1', Option.getD_some]
  · rw [find?_none_of _ _ _ (fun x e => by simp only [beq_iff_eq] at e; rw [← (Transcript.mk.inj e).1]; simpa using hj),
      find?_none_of _ _ _ (fun x e => by simp only [beq_iff_eq] at e; rw [← congrArg Transcript.task e]; simpa using hj)]
    rfl
theorem SRel.relink (h : SRel names tabs z z') (L : Lst G) : SRel names tabs z { z' with links := L } := by
  obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
  obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
  exact ⟨rfl, h.bears, h.w⟩
theorem note_pads_fast (μ : Watch G) (z sh) (x : Vault G) (y) (l : Link G) (c : ℕ) (rq : Broadcast G) (hs : shortOf x = some (l, c, rq)) :
    (μ.note z sh x y).pads = (if sentOf x y ∧ l.party ∈ l.task.signers then ((nextDg z c rq).map (l, ·)).toList else []) ++ μ.pads := by
  simp only [Watch.note, hs]
  split_ifs with q <;> simp [Option.filter, q]
theorem sentOf_fast (l : Link G) (c ts msg) (r : Response G) : sentOf (Vault.fastSign l c ts msg) r = true ↔ (r matches .sent _) = true := by
  cases r <;> simp [sentOf]
theorem sentOf_step (l : Link G) (r₀ p) (r : Response G) : sentOf (Vault.step l r₀ p) r = true ↔ (r matches .sent _) = true := by
  cases r <;> simp [sentOf]
theorem vault_le (fit : G.Fit) (μ : Watch G) (h : SRel μ.Names tabs z z') (tied : Tied μ.pads tabs z'.links)
    (tr : ∀ y ∈ μ.pads, y.2 = ⟨y.1.task, y.1.past⟩) (x : Vault G) (hx : μ.Steps z x) (sh : HiddenStore G) {F F'}
    (hF : ∀ y z₁ z₁' sh₁ tabs₁, SRel (μ.note z sh x y).Names tabs₁ z₁ z₁' → Tied (μ.note z sh x y).pads tabs₁ z₁'.links →
      (∀ w ∈ (μ.note z sh x y).pads, w.2 = ⟨w.1.task, w.1.past⟩) → F (y, z₁, sh₁, tabs₁) ≤ F' (y, z₁', sh₁)) :
    avg (fixed g ((x.answer true).serve (filled k x) (z, sh, tabs))) F ≤ avg (fixed g ((x.answer true).serve (lowI k) (z', sh))) F' := by
  have real (y z₁ z₁' sh₁ tabs₁) (r : SRel μ.Names tabs₁ z₁ z₁') (tl : Tied (μ.note z sh x y).pads tabs₁ z₁'.links)
      (tr' : ∀ w ∈ (μ.note z sh x y).pads, w.2 = ⟨w.1.task, w.1.past⟩) : F (y, z₁, sh₁, tabs₁) ≤ F' (y, z₁', sh₁) := by
    refine hF _ _ _ _ _ ⟨r.eq, r.bears, ?_⟩ tl tr'
    letI := Bad.of z₁.fallen
    simpa [← r.w.tables] using r.w.mono (names_mono μ _ sh x y) fun _ _ c => c
  have up (hx' : shortOf x = none) (y z₁ z₁' sh₁ tabs₁) (r : SRel μ.Names tabs₁ z₁ z₁') (nr : ∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I)
      (ln : z₁'.links = z'.links) : F (y, z₁, sh₁, tabs₁) ≤ F' (y, z₁', sh₁) := by
    have np : (μ.note z sh x y).pads = μ.pads := by simp [Watch.note, hx']
    exact real _ _ _ _ _ r (by rw [np, ln]; exact tied.mono nr) (by rw [np]; exact tr)
  have nr₀ : ∀ I, ¬ Real I → tabs.lookup I = tabs.lookup I := fun _ _ => rfl
  cases x with
  | ora z₀ => exact after_le k g h _ _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) sh fun _ _ _ r ln => up rfl _ _ _ _ _ r nr₀ ln
  | sign c ts msg => exact after_le k g h _ _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) sh fun _ _ _ r ln => up rfl _ _ _ _ _ r nr₀ ln
  | look =>
    simp only [Vault.answer, serve_map, fixed_map, avgM]
    exact after_le k g h _ _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) sh fun _ _ _ r ln => up rfl _ _ _ _ _ r nr₀ ln
  | peek c r => exact after_le k g h _ _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) sh fun _ _ _ r ln => up rfl _ _ _ _ _ r nr₀ ln
  | count =>
    simp only [Vault.answer, serve_map, fixed_map, avgM]
    refine move_le k g _ _ sh ((avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm))
    letI := Bad.of z.fallen
    exact (up rfl z.w.runs.length _ _ sh tabs h nr₀ rfl).trans_eq (congrArg (fun n => F' (n, z', sh)) h.w.len.symm)
  | start j t =>
    refine move_le k g _ _ sh ?_
    obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
    obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
    letI := Bad.of fl'.toFinset
    have hr : WRel μ.Names tabs w w' := h.w
    have e (v : World G) (ln₀ : Lst G) : Stand.answer (.move (.start j t)) (⟨fl', v, s', op', ln₀⟩ : Stand G) =
        (fun r => (r.1.1, ⟨fl', r.1.2, r.2, op', ln₀⟩)) <$> (Adaptive.begin (plainMode realHooks) j t v).run s' := rfl
    rw [e, e, begin_eq, begin_eq]
    refine (avg_pure ..).trans_le (le_of_le_of_eq ?_ (avg_pure ..).symm)
    have i : Begins w' s' j t ↔ Begins w s' j t := by unfold Begins; rw [hr.len]
    by_cases c : Begins w s' j t
    · simp only [if_pos c, if_pos (i.2 c)]
      exact up rfl _ _ _ _ _ ⟨rfl, h.bears, hr.begun (ok_at fit h.bears) c.1 (mem_sdiff.1 c.2.1).2⟩ nr₀ rfl
    · simp only [if_neg c, if_neg fun q => c (i.1 q)]; exact up rfl _ _ _ _ _ h nr₀ rfl
  | sec y free => exact sec_le k g _ (secs_safely y) _ _ sh fun _ _ _ => up rfl _ _ _ _ _ h nr₀ rfl
  | audit l b => exact sec_le k g _ (secs_seeds ..) _ _ sh fun _ _ _ => up rfl _ _ _ _ _ h nr₀ rfl
  | owed l => exact sec_le k g _ (secs_repad l) _ _ sh fun _ _ _ => up rfl _ _ _ _ _ h nr₀ rfl
  | abort l =>
    rcases he : l.runBelow with e | e
    · obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
      obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
      exact stop_le k g h l he (hx e he) sh fun _ _ _ _ r ln => up rfl _ _ _ _ _ r nr₀ ln
    · simp only [Vault.answer, he]
      exact (avg_pure ..).trans_le ((up rfl none _ _ sh tabs h nr₀ rfl).trans_eq (avg_pure (none, z', sh) F').symm)
  | fall hh P Fb links rounds =>
    simp only [Vault.answer, if_true, serve_bind', fixed_bind, avgB]
    have hp : PadsOk (roundsOf (.fall hh P Fb links rounds)) tabs z' := by
      rw [show roundsOf (.fall hh P Fb links rounds) = rounds from rfl, hx.1]; exact padsOk_of μ tied tr
    refine falls_le k g _ sh P h hp fun L L' z₁ z₁' r kins ln => ?_
    have e : links.map (·.fixes Fb L) = links.map (·.fixes Fb L') := List.map_congr_left fun l hl => fixes_eq kins l Fb fun c => by
      obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 c
      obtain ⟨a, ha, -, sid, len⟩ := hx.2.2.2.2.2 l hl I hI
      obtain ⟨r₀, -, rfl⟩ := Option.map_eq_some_iff.1 sid
      simp only [cnt, Option.mem_def.1 ha, Option.elim_some, seedCount, len, le_refl]
    have e' : rounds.flatMap (·.roundFixes Fb L) = rounds.flatMap (·.roundFixes Fb L') := by
      refine List.flatMap_congr fun l hl => roundFixes_eq kins l Fb ?_
      exact List.mem_map.2 ⟨l, hl, rfl⟩
    dsimp only
    rw [e, e', shown_eq kins]
    exact sec_le k g _ ((secs_safely _).map (P' := fun _ => True) fun _ _ => trivial) _ _ sh fun _ _ _ => up rfl _ _ _ _ _ r nr₀ ln
  | fastSign l c ts msg =>
    obtain ⟨a, ha, hpa, hta, hpast, hfl, hiff⟩ := hx
    have dq : nextDg z c { request := (ts, msg), fast := true } = some ⟨l.task, l.past⟩ := by
      simp only [nextDg, Option.mem_def.1 ha, Option.map_some, Option.some.injEq]; rw [hta, hpast]
    simp only [Vault.answer, Link.round, if_true, serve_bind', fixed_bind, avgB]
    refine sec_le k g _ (secs_pads l) _ _ sh fun v sh₁ _ => ?_
    rw [serve_bare, serve_bare]
    show avg (fixed g (fastFilled (.fastSign l c ts msg) c (.inl (ts, msg)) v (z, sh₁, tabs))) F ≤
      avg (fixed g ((fun r => (r.1, r.2, sh₁)) <$> onOra (stepI (.fastSign c ts msg v) z'))) F'
    rw [@iStep_sign G (Bad.of z'.fallen)]
    have sig_of (q) (hq : pre c (.inl (ts, msg)) z.s = some q) : l.party ∈ l.task.signers := by
      obtain ⟨a', ha', hs', -⟩ := openPre_spec hq
      rw [Option.mem_def.1 ha] at ha'; cases ha'; rw [← hpa, ← hta]; exact hs'
    have run_of (q) (hq : pre c (.inl (ts, msg)) z.s = some q) : ∃ a₁, q.2.1.runs[q.1]? = some a₁ ∧ a₁.party = l.party ∧
        a₁.transcript = ⟨l.task, l.past⟩ := by
      obtain ⟨a', ha', hs', a₁, h₁, e₁, e₂⟩ := openPre_spec hq
      rw [Option.mem_def.1 ha] at ha'; cases ha'
      exact ⟨a₁, h₁, e₁.trans hpa, by rw [e₂, hta, hpast]⟩
    have iff' (sg : l.party ∈ l.task.signers) : ∀ y ∈ μ.pads, padKey y.1 = padKey l ↔ y.2 = ⟨l.task, l.past⟩ := by
      rw [hpast]; exact hiff sg
    refine fast_vault g _ l c (.inl (ts, msg)) v ⟨_, rfl⟩ h (fun ⟨q, hq⟩ => sig_of q hq) sh₁ (fun q hq => ?_) (fun r s₂ o hs => ?_)
      (fun π r s₂ o d hd hs hn ht => ?_)
    · obtain ⟨a₁, h₁, e₁, e₂⟩ := run_of q hq
      exact ⟨a₁, h₁, e₁, by rw [e₂], by rw [e₂]; exact tied.lookup l _ (iff' (sig_of q hq))⟩
    · have np := note_pads_fast μ z sh (.fastSign l c ts msg) r l c { request := (ts, msg), fast := true } rfl
      rw [dq] at np
      refine real _ _ _ _ _ (h.late s₂ o) ?_ ?_
      · rw [np]
        split_ifs with q
        · obtain ⟨T, hT⟩ := hs ((sentOf_fast ..).1 q.1)
          exact (tied.add l _ (iff' q.2) ((tied.lookup l _ (iff' q.2)).symm.trans hT))
        · exact tied
      · rw [np]; intro w hw
        split_ifs at hw with q
        · rcases List.mem_cons.1 hw with rfl | hw
          exacts [rfl, tr w hw]
        · exact tr w hw
    · obtain ⟨q, a₁, hq, h₁, rfl⟩ := hd
      obtain ⟨a₁', h₁', -, e₂⟩ := run_of q hq
      rw [h₁] at h₁'; cases h₁'
      have sg := sig_of q hq
      have np := note_pads_fast μ z sh (.fastSign l c ts msg) r l c { request := (ts, msg), fast := true } rfl
      rw [dq, if_pos ⟨(sentOf_fast ..).2 hs, sg⟩] at np
      letI : Bad := Bad.of z.fallen
      refine real _ _ _ _ _ ((h.late s₂ o).relink _ |>.retab (realOf_cons_pad (pad_not_real l))) ?_ ?_
      · rw [np, e₂]; rw [e₂] at hn; exact tied.grow l _ (iff' sg) hn π
      · rw [np]; intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        exacts [rfl, tr w hw]
  | step l r p =>
    rcases he : l.runBelow with e | e
    · have hs0 : shortOf (.step l r p) = none := by simp [shortOf, he]
      have np (y) : (μ.note z sh (.step l r p) y).pads = μ.pads := by simp [Watch.note, hs0]
      simp only [Vault.answer, he, Sum.elim_inl, not_true_eq_false, and_false, if_false, pure_bind, false_or, serve_bind', fixed_bind, avgB]
      refine sec_le k g _ (secs_mapM (Q := fun j b => b.1 = j) _ fun j => Secs.seq (secs_arc ..) (secs_arc ..) fun _ _ => rfl)
        _ _ sh fun named sh₁ hb => ?_
      dsimp only
      have m (j) : named.lookup j ≠ none ↔ j ∈ others l ∧ l.n = 1 ∧ j ∈ l.apart := by
        rw [lookup_ne_none hb, List.mem_filter]; simp only [decide_eq_true_eq]
      have go (d₀ v₀) {F₁ F₁'} := reply_at (names' := (μ.note z sh (.step l r p) .quiet).Names) k g fit μ h he hx m
        (fun n1 j c => ⟨(e, ridOf l.task r, l), by simp [Watch.note, he, n1], rfl, ((m j).1 c).1, ((m j).1 c).2.2⟩) (names_mono μ _ _ _ _) sh₁ d₀ v₀
        (F := F₁) (F' := F₁')
      have fin (y z₁ z₁' tabs₁) (c : SRel (μ.note z sh (.step l r p) .quiet).Names tabs₁ z₁ z₁') (nr : ∀ I, ¬ Real I → tabs₁.lookup I = tabs.lookup I)
          (ln : z₁'.links = z'.links) (sh₂) : F (y, z₁, sh₂, tabs₁) ≤ F' (y, z₁', sh₂) :=
        hF _ _ _ _ _ c (by rw [np, ln]; exact tied.mono nr) (by rw [np]; exact tr)
      cases l.wide with
      | none => exact go _ _ fun x z₁ z₁' tabs₁ c nr ln => fin x _ _ _ c nr ln _
      | some x =>
        simp only [wideStep, if_true, serve_bind', fixed_bind, avgB]
        refine look_le k g h _ sh₁ fun b => go _ _ fun said z₁ z₁' tabs₁ c nr ln => look_le k g c _ sh₁ fun n => ?_
        refine sec_le k g _ (P := fun _ => True) ?_ _ _ sh₁ fun y' sh₂ _ => fin y' _ _ _ c nr ln sh₂
        dsimp only
        split_ifs
        exacts [trivial, (secs_safely _).map fun _ _ => trivial]
    · simp only [Watch.Steps, he, Sum.elim_inr] at hx
      simp only [Vault.answer, he, Sum.elim_inr]
      split_ifs with hf
      · rw [if_pos hf] at hx
        obtain ⟨sg, a, ha, hpa, hta, hpast, hfl, hiff⟩ := hx
        have hsx : shortOf (.step l r p) = some (l, e, r) := by simp [shortOf, hf, he]
        have dq : nextDg z e r = some ⟨l.task, l.past⟩ := by
          simp only [nextDg, Option.mem_def.1 ha, Option.map_some, Option.some.injEq]; rw [hta, hpast]
        simp only [Link.round, if_true, serve_bind', fixed_bind, avgB]
        refine sec_le k g _ (secs_pads l) _ _ sh fun v sh₁ _ => ?_
        rw [serve_bare, serve_bare]
        show avg (fixed g (fastFilled (.step l r p) e (.inr r) (v + l.extra) (z, sh₁, tabs))) F ≤
          avg (fixed g ((fun r => (r.1, r.2, sh₁)) <$> onOra (stepI (.fastNext e r (v + l.extra)) z'))) F'
        rw [@iStep_next G (Bad.of z'.fallen)]
        have run_of (q) (hq : pre e (.inr r) z.s = some q) : ∃ a₁, q.2.1.runs[q.1]? = some a₁ ∧ a₁.party = l.party ∧
            a₁.transcript = ⟨l.task, l.past⟩ := by
          simp only [pre, Sum.elim_inr, Option.map_eq_some_iff] at hq
          obtain ⟨q', hq', rfl⟩ := hq
          obtain ⟨a', ha', h₁⟩ := nextPre_spec hq'
          rw [Option.mem_def.1 ha] at ha'; cases ha'
          exact ⟨_, h₁, hpa, by rw [hta, hpast]⟩
        have iff' : ∀ y ∈ μ.pads, padKey y.1 = padKey l ↔ y.2 = ⟨l.task, l.past⟩ := by rw [hpast]; exact hiff sg
        refine fast_vault g _ l e (.inr r) (v + l.extra) ⟨_, hsx⟩ h (fun _ => sg) sh₁ (fun q hq => ?_) (fun r' s₂ o hs => ?_)
          (fun π r' s₂ o d hd hs hn ht => ?_)
        · obtain ⟨a₁, h₁, e₁, e₂⟩ := run_of q hq
          exact ⟨a₁, h₁, e₁, by rw [e₂], by rw [e₂]; exact tied.lookup l _ iff'⟩
        · have np := note_pads_fast μ z sh (.step l r p) r' l e r hsx
          rw [dq] at np
          refine real _ _ _ _ _ (h.late s₂ o) ?_ ?_
          · rw [np]
            split_ifs with q
            · obtain ⟨T, hT⟩ := hs ((sentOf_step ..).1 q.1)
              exact (tied.add l _ iff' ((tied.lookup l _ iff').symm.trans hT))
            · exact tied
          · rw [np]; intro w hw
            split_ifs at hw with q
            · rcases List.mem_cons.1 hw with rfl | hw
              exacts [rfl, tr w hw]
            · exact tr w hw
        · obtain ⟨q, a₁, hq, h₁, rfl⟩ := hd
          obtain ⟨a₁', h₁', -, e₂⟩ := run_of q hq
          rw [h₁] at h₁'; cases h₁'
          have np := note_pads_fast μ z sh (.step l r p) r' l e r hsx
          rw [dq, if_pos ⟨(sentOf_step ..).2 hs, sg⟩] at np
          letI : Bad := Bad.of z.fallen
          refine real _ _ _ _ _ ((h.late s₂ o).relink _ |>.retab (realOf_cons_pad (pad_not_real l))) ?_ ?_
          · rw [np, e₂]; rw [e₂] at hn; exact tied.grow l _ iff' hn π
          · rw [np]; intro w hw
            rcases List.mem_cons.1 hw with rfl | hw
            exacts [rfl, tr w hw]
      · have hs0 : shortOf (.step l r p) = none := by simp [shortOf, hf]
        rw [if_neg hf] at hx
        rw [serve_bare, serve_bare]
        obtain ⟨fl, w, s, op, ln⟩ := z; obtain ⟨fl', w', s', op', ln'⟩ := z'
        obtain ⟨rfl, -, rfl, rfl, -⟩ := Stand.mk.inj h.eq
        letI := Bad.of (Stand.fallen (⟨fl', w, s', op', ln⟩ : Stand G))
        simp only [filled, lowI, stepI, StepCall.answer, answer_online (OnlineMove.next e r p) _ (fun _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h), onl, fixed_map,
          avgM, fixed_ora, bare_next hx, List.append_nil]
        exact avg_le_avg fun b _ => up hs0 _ _ _ _ _ (h.late b.2 op') nr₀ rfl
theorem half_le (ok : k.Ok) {α : Type} (last : α → Stand G → X Bool) (out : Outward last) (B : Above G α) :
    (half k last).chance B ≤ (ideal k last).chance B := by
  refine on_le_lost id (fun _ v => v) injective_id (fun _ => PMF.map_id _) (fun σ => σ.2.misstep)
    (fun σ τ => τ.2 = σ.1.2.1 ∧ SRel σ.2.Names σ.1.2.2 σ.1.1 τ.1 ∧ Tied σ.2.pads σ.1.2.2 τ.1.links ∧
      ∀ w ∈ σ.2.pads, w.2 = ⟨w.1.task, w.1.past⟩) (fun g => ?_) B
  refine ⟨fun F F' h => ?_, fun x σ b r hr => ?_, fun a σ b => ?_, fun x σ τ F F' r h0 h => ?_, fun a σ τ r => ?_⟩
  · simp only [fixed_map, avgM]
    refine avg_le_avg fun y _ => h _ _ _ ⟨rfl, ⟨rfl, fun ρ => by simp [Stand.init, Stand.fallen], ?_⟩, ?_, ?_⟩
    · exact @WRel.mk (Bad.of _) G _ _ _ _ rfl rfl rfl rfl fun _ _ _ c => by cases c
    · refine ⟨fun _ c => ?_, fun I _ c => ?_, fun d c => ?_⟩
      all_goals first | cases c | (simp [Stand.init] at c)
    · intro w c; cases c
  · rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact Bool.or_eq_true_iff.2 (.inl b)
  · rw [fixed_map, map_true]
    simp [b, indB, avg]
  · obtain ⟨⟨z, sh, tabs⟩, μ⟩ := σ
    obtain ⟨z', sh'⟩ := τ
    obtain ⟨rfl, r, tl, tr⟩ := r
    rw [fixed_map, avgM]
    by_cases c : μ.Steps z x
    · exact vault_le k g ok.1 μ r tl tr x c sh' fun y z₁ z₁' sh₁ tabs₁ q ql qr => h _ _ _ ⟨rfl, q, ql, qr⟩
    · refine le_trans (avg_le_avg fun y _ => (h0 _ _ (Bool.or_eq_true_iff.2 (.inr (decide_eq_true c)))).le) ?_
      rw [avg_const]; exact zero_le
  · have e : last a σ.1.1 = last a τ.1 := out a _ _ (by rw [r.2.1.eq]) r.2.1.s.symm r.2.1.opened.symm (@WRel.outward _ _ _ _ _ (Bad.of _) r.2.1.w)
    rw [fixed_map, map_true, e, ← avg_true]
    exact avg_le_avg fun b _ => by cases b <;> cases σ.2.misstep <;> simp [indB]
end MoulinHelped.Adaptive.OnBytes.Linking.Step
namespace MoulinHelped.Adaptive.OnBytes.Linking
theorem stepped : Stepped := fun _ k _ last ok out B => (Step.half_le k ok last out B).trans (Step.ideal_le k last B)
end MoulinHelped.Adaptive.OnBytes.Linking
