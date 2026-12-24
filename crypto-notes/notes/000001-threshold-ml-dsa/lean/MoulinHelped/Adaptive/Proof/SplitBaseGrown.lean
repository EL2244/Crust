import MoulinHelped.Adaptive.Proof.SplitBase
/-! # Each move lets the state grow -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_pure)
open MoulinHelped.Adaptive.Apart
variable {G : Setup} {g : Oracles} {s s' s'' : State G} {c : ℕ} {a a' a'' : OnlineRun G}

/-- The run a' goes on from a. -/
structure Onto (a a' : OnlineRun G) : Prop where
  party : a'.party = a.party
  no : a'.own.1 = a.own.1
  task : a'.transcript.task = a.transcript.task
  log : a.log ⊆ a'.log
  own : strip a'.own.2 = strip a.own.2
theorem Onto.refl (a : OnlineRun G) : Onto a a := ⟨rfl, rfl, rfl, fun _ => id, rfl⟩
theorem Onto.trans (h : Onto a a') (h' : Onto a' a'') : Onto a a'' :=
  ⟨h'.party.trans h.party, h'.no.trans h.no, h'.task.trans h.task, List.Subset.trans h.log h'.log, h'.own.trans h.own⟩
/-- Each run goes on at its place. -/
def Along (l l' : List (OnlineRun G)) : Prop := ∀ (c : ℕ) (a : OnlineRun G), l[c]? = some a → ∃ a', l'[c]? = some a' ∧ Onto a a'
theorem Along.refl (l : List (OnlineRun G)) : Along l l := fun _ a h => ⟨a, h, .refl a⟩
theorem Along.trans {l l' l'' : List (OnlineRun G)} (h : Along l l') (h' : Along l' l'') : Along l l'' := fun c a ha =>
  let ⟨_, e, k⟩ := h c a ha; let ⟨a'', e', k'⟩ := h' c _ e; ⟨a'', e', k.trans k'⟩
theorem Along.find {no : ℕ} {j : Party G} : ∀ {l l' : List (OnlineRun G)}, Along l l' → ∀ a,
    l.find? (fun b => b.party = j ∧ b.own.1 = no) = some a → ∃ a', l'.find? (fun b => b.party = j ∧ b.own.1 = no) = some a' ∧ Onto a a'
  | [], _, _, _, e => nomatch e
  | b :: l, [], h, _, _ => let ⟨_, e, _⟩ := h 0 b rfl; nomatch e
  | b :: l, b' :: l', h, a, e => by
    obtain ⟨x, hx, k⟩ := h 0 b rfl
    obtain rfl : b' = x := Option.some.inj hx
    rw [List.find?_cons] at e ⊢
    rw [k.party, k.no]
    split at e
    · exact ⟨b', rfl, Option.some.inj e ▸ k⟩
    · exact Along.find (fun c y hy => h (c + 1) y hy) a e
theorem Along.grows (h : Along s.runs s'.runs) : Grows s s' := by
  refine ⟨fun a ha => ?_, fun no j ⟨b, hb, e⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
    obtain ⟨a', e, k⟩ := h c a hc
    exact ⟨a', List.mem_of_getElem? e, k.party, k.no, k.task, k.log⟩
  · rcases ha : s.runs.find? (fun b => b.party = j ∧ b.own.1 = no) with _ | a
    · exact absurd (decide_eq_true e) (List.find?_eq_none.1 ha b hb)
    obtain ⟨a', e', k⟩ := h.find a ha
    simp only [Rift.points, State.sharesOf, ha, e', Option.elim, k.own]
theorem along_more (l l' : List (OnlineRun G)) : Along l (l ++ l') := fun _ a h =>
  ⟨a, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h, .refl a⟩
theorem along_set {l : List (OnlineRun G)} (h : l[c]? = some a) (k : Onto a a') : Along l (l.set c a') := fun n b hb => by
  by_cases e : c = n
  · subst e
    obtain rfl := Option.some.inj (h.symm.trans hb)
    exact ⟨a', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, k⟩
  · exact ⟨b, (List.getElem?_set_ne e).trans hb, .refl b⟩
theorem along_wave {l : List (OnlineRun G)} (h : l[c]? = some a) (pool ts) (b : OnlineRun G) : Along l (l.set c (a.left pool ts) ++ [b]) :=
  (along_set (a' := a.left pool ts) h ⟨rfl, rfl, rfl, fun _ => id, rfl⟩).trans (along_more _ _)
theorem onto_ready (a : OnlineRun G) (b) : Onto a (a.ready b) := by
  refine ⟨rfl, rfl, rfl, fun _ => id, ?_⟩
  cases b
  · rfl
  · funext y
    simp only [strip, OnlineRun.ready, Option.elim]
    split_ifs with h
    · exact update_of_ne (by rintro rfl; simp at h) ..
    · rfl
theorem along_ends (h : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch)) : Along s.runs (s.ends g c a p).2.runs := by
  let _ : Bad := ⟨fun _ => False⟩
  have e := called_runs g s a p
  unfold State.ends; dsimp only; split
  · show Along _ (List.set _ c _)
    rw [e]; exact along_set h ⟨rfl, rfl, rfl, List.subset_cons_self .., rfl⟩
  · rw [e, List.modify_eq_set_getElem?, h]; exact along_set h (onto_ready a _)
  · rw [e]; exact .refl _
theorem along_briefly (h : s.runs[c]? = some a) {p : PostCommit G Unit} {y} (hy : s.Briefly g c a p y) : Along s.runs y.2.runs := by
  let _ : Bad := ⟨fun _ => False⟩
  have e := called_runs g s a p
  unfold State.Briefly at hy
  split at hy
  · obtain ⟨v, _, ⟨pads, notes, extra, m, -, rfl⟩, rfl⟩ := hy
    show Along _ (List.set (State.called g s a p).runs c _)
    rw [e]; exact along_set h ⟨rfl, rfl, rfl, List.subset_cons_self .., rfl⟩
  · rw [hy, e]; exact .refl _
theorem along_put (h : s.runs[c]? = some a) (r : Broadcast G) : Along s.runs (s.put c (a.took r)).runs :=
  along_set h ⟨rfl, rfl, rfl, fun _ => id, rfl⟩
theorem along_onward (h : s.runs[c]? = some a) (r : Broadcast G) : Along s.runs (s.onward c a r).runs :=
  along_set h ⟨rfl, rfl, rfl, fun _ => id, rfl⟩
theorem along_enter (e : Entry G) (s : State G) (u : Vals) : Along s.runs (enterOf g e s u).2.runs := by
  let _ : Bad := ⟨fun _ => False⟩
  exact (along_more s.runs _).trans (along_ends (s := s.add (e.run s u)) (add_get ..) _)
theorem along_next [Bad] (s : State G) (c r p) : Along s.runs (nextOf g s c r p).2.runs := by
  unfold nextOf
  rcases ha : s.runs[c]? with _ | a
  · exact .refl _
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [.refl _, along_put ha r, (along_put ha r).trans (along_ends (put_get ha _) P)]
theorem along_open (s : State G) (c ts msg) : Along s.runs (openOf g s c ts msg).2.runs := by
  unfold openOf
  rcases ha : s.runs[c]? with _ | a
  · exact .refl _
  dsimp only
  rcases a.result with _ | _ | pool
  · exact .refl _
  · exact .refl _
  dsimp only
  split_ifs
  · exact (along_wave ha pool ts _).trans (along_ends (s := { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] }) (by simp) _)
  · exact .refl _
theorem along_short (h : Short g s s') : Along s.runs s'.runs := by
  let _ : Bad := ⟨fun _ => False⟩
  cases h with
  | opens c a pool ts msg y ha _ hy => exact (along_wave ha pool ts _).trans (along_briefly (shortened_get ..) hy)
  | goes c a k r y ha _ hy => exact (along_onward ha r).trans (along_briefly (onward_get ha r) hy)
theorem along_without (z : Stand G) (j : Party G) : Along z.s.runs (z.without j).s.runs := fun c a ha => by
  refine ⟨_, by simp only [Stand.without, List.getElem?_map, ha, Option.map_some]; rfl, ?_⟩
  split_ifs
  exacts [⟨rfl, rfl, rfl, fun _ => id, rfl⟩, .refl a]
theorem along_went {z z' : Stand G} (h : Went g z z') : Along z.s.runs z'.s.runs := by
  cases h with
  | fall j => exact along_without z j
  | next c r p => exact @along_next G g (Bad.of z.fallen) _ c r p
  | sign c ts msg => exact along_open _ _ _ _
  | three s o π h => exact along_short h
  | reply c r p a k w v y _ _ _ _ hy =>
    cases k with
    | ask x _ => exact x.elim
    | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .refl _
    | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .refl _
    | done κ =>
      unfold landed at hy
      dsimp only at hy
      generalize Transcript.sid _ = o at hy
      rcases o with _ | I
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact .refl _
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact along_enter _ _ _
  | _ => exact .refl _

variable [Bad] {wide : Bool → X Vals} {pad : Pad G}
theorem along_settle {l p} (h : Along l s.runs) (ha : s.runs[c]? = some a) :
    ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c p s)).support, Along l r.2.runs := fun r hr => by
  rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.trans (along_ends ha p)
theorem along_entered (e : Entry G) : ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, Along s.runs r.2.runs := fun r hr => by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  exact along_settle (s := s.add _) (along_more _ _) (add_get ..) r hr
theorem along_answer (fits : Pad.Fits g pad) (x : OnlineMove G) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Along s.runs r.2.runs := by
  have same {β : Type} {y : β} {s' : State G} (h : Along s.runs s'.runs) :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Along s.runs r.2.runs := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  cases x with
  | ora z => exact same (.refl _)
  | look => exact same (.refl _)
  | peek c r => rw [fixed_peek]; exact same (.refl _)
  | next c r p =>
    rw [answer_next]; split
    · exact same (.refl _)
    · rename_i a ha
      split
      exacts [same (.refl _), same (along_put ha r), along_settle (along_put ha r) (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · split_ifs
        exacts [along_settle (along_wave ha _ _ _) (waved_get ..), same (.refl _)]
      · exact same (.refl _)
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · split_ifs
        · exact fun r hr => (along_wave ha _ _ _).trans (along_briefly (briefed_get ..) (briefly_of g wide fits (briefed_get ..) x _ r hr))
        · exact same (.refl _)
      · exact same (.refl _)
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => (along_onward ha r).trans (along_briefly (onward_get ha r) (briefly_of g wide fits (onward_get ha r) x _ y hy))
    · exact same (.refl _)
omit [Bad] in
theorem grown : Grown := fun _ g => ⟨fun _ _ h => (along_went h).grows, fun _ =>
  ⟨fun x r hr => (along_answer (fits_padded g) x r hr).grows, fun e r hr => (along_entered e r hr).grows,
    fun _ h => ⟨Broken.grows h, fun _ _ _ => BornAt.grows h⟩⟩⟩
end MoulinHelped.Adaptive.Rift
