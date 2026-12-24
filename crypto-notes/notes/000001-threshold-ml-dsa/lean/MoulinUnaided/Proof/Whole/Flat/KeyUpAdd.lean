import Moulin.Proof.Majority.Roster.FlatUpAdd
import MoulinUnaided.Proof.Whole.Flat.KeyUpBase
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Kinds
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {g : Passed G} {z z' z₁ z₁' : State G} {t : Bool → State G}
  {u : Run G} {M : Party G → PartyRun G} {H : Party G → Held} {f : Bool}

structure Added (g : Passed G) (u : Run G) (M : Party G → PartyRun G) (H : Party G → Held) (f : Bool) (z z₁ : State G) : Prop where
  runs : z₁.runs = z.runs ++ [u]
  member : z₁.place = update z.place z.runs.length M
  held : z₁.held = update z.held z.runs.length H
  fair : z₁.fair = if f then z.runs.length :: z.fair else z.fair
  waves : z₁.requests = z.requests
  tags : z₁.tags = z.tags
  recs : z₁.stored = z.stored
  reports : z₁.reports = z.reports
  met : z₁.met = z.met
  made : z₁.made = z.made + if g.makes then 1 else 0
  batches : z₁.batches = z.batches + if g.task.kind matches .batch .. then 1 else 0
  hands : z₁.reshares = z.reshares + if g.task.kind matches .hand .. then 1 else 0
theorem Gates.pick_cases (e : Gates.pick (gs ++ [g]) s r = some r') :
    (r < gs.length ∧ gs.pick s r = some r') ∨ r = gs.length ∧ g.side = s ∧ r' = gs.count s := by
  have := (Gates.pick_iff.1 e).1
  rw [List.length_append, List.length_singleton, Nat.lt_succ_iff_lt_or_eq] at this
  rcases this with lt | rfl
  · exact .inl ⟨lt, Gates.pick_append lt ▸ e⟩
  · rw [Gates.pick_last] at e
    split_ifs at e with k
    exact .inr ⟨rfl, k, (Option.some.inj e).symm⟩
theorem Ran.append {g'} (h : Ran gs g' u) : Ran (gs ++ [g]) g' u := by
  cases u
  exacts [h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.append⟩, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.append⟩]
theorem Marked.member_append (h : Marked gs x z) (lt : r < gs.length) (j) :
    Gates.member (gs ++ [g]) (z.place r j) = gs.member (z.place r j) := by
  have := h.shaped r _ (List.getElem?_eq_getElem lt) j
  generalize z.place r j = a at this
  obtain ⟨L, st⟩ := a
  cases st <;> try rfl
  simp only [Gates.member, Gates.record_append this.2.lt]
theorem Marked.run_append (h : Marked gs x z) {y} (hy : y ∈ z.runs.zipIdx) : y.2 < gs.length ∧ Gates.run (gs ++ [g]) y.2 y.1 = gs.run y.2 y.1 := by
  obtain ⟨u, r⟩ := y
  have e := List.mk_mem_zipIdx_iff_getElem?.1 hy
  have lt : r < gs.length := h.length ▸ (List.getElem?_eq_some_iff.1 e).1
  obtain ⟨u', e', k⟩ := h.ran (List.getElem?_eq_getElem lt)
  cases e.symm.trans e'
  refine ⟨lt, ?_⟩
  cases u
  · simp [Gates.run, List.getElem?_append_left lt]
  · simp only [Gates.run, Gates.record_append k.2.2.2.lt]
  · simp only [Gates.run, Gates.record_append k.2.2.2.lt]
theorem Holding.lists (k : Holding gs s z z') (h : Marked gs x z) :
    z'.runs = z.runs.zipIdx.filterMap (fun y => (Gates.pick (gs ++ [g]) s y.2).map fun _ => Gates.run (gs ++ [g]) y.2 y.1) ∧
    z'.requests = z.requests.filterMap (fun a => (Gates.pick (gs ++ [g]) s a.run).map fun r => { a with run := r }) ∧
    z'.tags = z.tags.filterMap (fun y => (Gates.pick (gs ++ [g]) s y.2.1).map fun r => (y.1, r, y.2.2)) ∧
    z'.stored = z.stored.filterMap (fun y => (Gates.pick (gs ++ [g]) s y.2.run).map fun _ => (y.1, Gates.record (gs ++ [g]) y.2)) ∧
    z'.reports = z.reports.filterMap (fun y => (Gates.pick (gs ++ [g]) s y.2.run).map fun _ => (y.1, Gates.record (gs ++ [g]) y.2)) ∧
    z'.fair = z.fair.filterMap (Gates.pick (gs ++ [g]) s) := by
  refine ⟨k.runs.trans (List.filterMap_congr fun y hy => ?_), k.waves.trans (List.filterMap_congr fun y hy => ?_),
    k.tags.trans (List.filterMap_congr fun y hy => ?_), k.recs.trans (List.filterMap_congr fun y hy => ?_),
    k.reports.trans (List.filterMap_congr fun y hy => ?_), k.fair.trans (List.filterMap_congr fun y hy => ?_)⟩
  · rw [Gates.pick_append (h.run_append (g := g) hy).1, (h.run_append hy).2]
  · obtain ⟨_, e, _⟩ := h.waves y hy
    rw [Gates.pick_append (List.getElem?_eq_some_iff.1 e).1]
  · rw [Gates.pick_append (h.tags y hy)]
  · rw [Gates.pick_append (h.recs y hy).lt, Gates.record_append (h.recs y hy).lt]
  · rw [Gates.pick_append (h.reports y hy).lt, Gates.record_append (h.reports y hy).lt]
  · rw [Gates.pick_append (h.fair y hy)]
theorem Holding.other (k : Holding gs s z z') (h : Marked gs x z) (a : Added g u M H f z z₁) (ne : g.side ≠ s) :
    Holding (gs ++ [g]) s z₁ z' := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := k.lists (g := g) h
  have old {q q'} (e : Gates.pick (gs ++ [g]) s q = some q') : q ≠ z.runs.length ∧ q < gs.length ∧ gs.pick s q = some q' :=
    (Gates.pick_cases e).elim (fun e => ⟨h.length ▸ e.1.ne, e⟩) fun e => (ne e.2.1).elim
  have last : Gates.pick (gs ++ [g]) s z.runs.length = none := by rw [h.length, Gates.pick_last, if_neg ne]
  have cnt : Gates.count (gs ++ [g]) s = gs.count s := by rw [Gates.count_append, if_neg ne]; rfl
  refine ⟨?_, fun q q' e => ?_, cnt ▸ k.member', fun q q' e => ?_, cnt ▸ k.held', a.waves ▸ l₂, a.tags ▸ l₃, a.recs ▸ l₄,
    a.reports ▸ l₅, ?_, ?_, ?_⟩
  · simp [a.runs, List.zipIdx_append, last, l₁]
  · simp only [a.member, update_of_ne (old e).1, h.member_append (old e).2.1, k.member _ _ (old e).2.2]
  · simp only [a.held, update_of_ne (old e).1, k.held _ _ (old e).2.2]
  · rw [a.fair]; split_ifs <;> simp [last, l₆]
  · simp [k.made, ne]
  · have := k.caps
    rw [a.batches, a.hands, a.met]; omega
theorem Holding.own (k : Holding gs s z z') (h : Marked gs x z) (a : Added g u M H f z z₁)
    (a' : Added g (Gates.run (gs ++ [g]) gs.length u) M H f z' z₁') (eq : g.side = s) (hM : ∀ j, Gates.member (gs ++ [g]) (M j) = M j) :
    Holding (gs ++ [g]) s z₁ z₁' := by
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := k.lists (g := g) h
  have n := h.length
  have n' := k.length h
  have last : Gates.pick (gs ++ [g]) s gs.length = some (gs.count s) := by rw [Gates.pick_last, if_pos eq]
  have cnt : Gates.count (gs ++ [g]) s = gs.count s + 1 := by rw [Gates.count_append, if_pos eq]
  refine ⟨?_, fun q q' e => ?_, fun q e => ?_, fun q q' e => ?_, fun q e => ?_, by rw [a'.waves, a.waves, l₂], by rw [a'.tags, a.tags, l₃],
    by rw [a'.recs, a.recs, l₄], by rw [a'.reports, a.reports, l₅], ?_, ?_, ?_⟩
  · rw [a'.runs, a.runs, List.zipIdx_append, List.filterMap_append, ← l₁]; simp [n, last]
  · rw [a'.member, a.member, n, n']
    rcases Gates.pick_cases e with ⟨lt, e⟩ | ⟨rfl, _, rfl⟩
    · simp only [update_of_ne lt.ne, update_of_ne (Gates.pick_lt e).ne, h.member_append lt, k.member _ _ e]
    · simp [hM]
  · rw [a'.member, n', update_of_ne (by omega), k.member' q (by omega)]
  · rw [a'.held, a.held, n, n']
    rcases Gates.pick_cases e with ⟨lt, e⟩ | ⟨rfl, _, rfl⟩
    · simp only [update_of_ne lt.ne, update_of_ne (Gates.pick_lt e).ne, k.held _ _ e]
    · simp
  · rw [a'.held, n', update_of_ne (by omega), k.held' q (by omega)]
  · rw [a'.fair, a.fair, n, n']; split_ifs <;> simp [last, l₆]
  · simp [a'.made, k.made, eq, List.countP_cons]
  · have := k.caps
    rw [a'.batches, a'.hands, a'.met, a.batches, a.hands, a.met]; omega
def Keyed (gs : Gates G) (x : Lanes) (g : Passed G) (u : Run G) : Prop :=
  (g.makes ∧ g.key = gs.countP (·.makes) ∧ g.own = gs.countP (fun g' => g'.side = g.side && g'.makes) ∧
    ∃ of ρ rid, u = .keygen of ρ rid ∧ g.side = decide (lane G ρ = x.1)) ∨
  ¬ g.makes ∧ ∃ g' ∈ gs, g.key = g'.key ∧ g.own = g'.own ∧ g.side = g'.side
def born : Run G → Option ℕ | .keygen _ ρ _ => some ρ | _ => none
theorem lineOf_eq (of : ℕ) : lineOf z of = (z.runs.filterMap born)[of]?.elim none (lane G) := by
  unfold lineOf; congr
theorem gens_length {gs' : Gates G} {l : List (Run G)} (h : List.Forall₂ (Ran gs) gs' l) :
    (l.filterMap born).length = gs'.countP (·.makes) := by
  induction h with
  | nil => rfl
  | @cons g u _ _ k _ ih => cases u <;> simp [ih, born, List.filterMap_cons, k.2.2]
theorem Marked.add (h : Marked gs x z) (a : Added g u M H f z z₁) (hu : Ran (gs ++ [g]) g u) (hk : Keyed gs x g u)
    (hM : ∀ j, Shaped (gs ++ [g]) gs.length g.makes (M j)) : Marked (gs ++ [g]) x z₁ := by
  have n := h.length
  have line {of} (lt : of < gs.countP (·.makes)) : lineOf z₁ of = lineOf z of := by
    rw [lineOf_eq, a.runs, List.filterMap_append, List.getElem?_append_left (gens_length h.runs ▸ lt), lineOf_eq]
  have key (g') (m : g' ∈ gs) : g.key = g'.key ↔ g.side = g'.side ∧ g.own = g'.own := by
    rcases hk with ⟨_, e, e', _⟩ | ⟨_, g₀, m₀, e, e', e''⟩
    · have := h.below g' m
      refine iff_of_false (by omega) fun k => ?_
      rw [← k.1] at this; omega
    · rw [e, e', e'']; exact h.keys g₀ m₀ g' m
  refine ⟨?_, ?_, ?_, ?_, fun q g' e j => ?_, fun q e => ?_, fun q e => ?_, fun y m => ?_, fun y m => ?_, fun y m => (h.recs y (a.recs ▸ m)).append,
    fun y m => (h.reports y (a.reports ▸ m)).append, fun y m => ?_, by simp [a.made, h.made, List.countP_cons],
    by simp [a.batches, h.batches, List.countP_cons]; cases g.task.kind <;> rfl,
    by simp [a.hands, h.hands, List.countP_cons]; cases g.task.kind <;> rfl⟩
  · rw [a.runs]; exact List.rel_append (h.runs.imp fun _ _ => Ran.append) (.cons hu .nil)
  · simp only [List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun g' m => ⟨h.keys g' m, by rw [eq_comm, key g' m]; simp [eq_comm]⟩, key, by simp⟩
  · simp only [List.forall_mem_append, List.forall_mem_singleton, List.countP_append]
    refine ⟨fun g' m => ⟨by have := h.below g' m; omega, by have := h.below g' m; omega⟩, ?_⟩
    rcases hk with ⟨mk, e, e', _⟩ | ⟨_, g₀, m₀, e, e', e''⟩
    · simp [mk, e, e']
    · have := h.below g₀ m₀
      rw [e, e', e'']; omega
  · simp only [List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨fun g' m => by rw [line (h.below g' m).1]; exact h.line g' m, ?_⟩
    rcases hk with ⟨mk, e, e', of, ρ, rid, rfl, q⟩ | ⟨_, g₀, m₀, e, e', e''⟩
    · rw [q, e, lineOf_eq, a.runs, List.filterMap_append, ← gens_length h.runs]; simp [born]
    · rw [e, e'', line (h.below g₀ m₀).1]; exact h.line g₀ m₀
  · rw [a.member, n]
    by_cases lt : q < gs.length
    · rw [update_of_ne lt.ne]; exact (h.shaped q g' (by rwa [Option.mem_def, List.getElem?_append_left lt] at e) j).append
    · have : q = gs.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
      subst this
      obtain rfl : g = g' := by simpa using e
      rw [update_self]; exact hM j
  · simp at e; rw [a.member, n, update_of_ne (by omega), h.member q (by omega)]
  · simp at e; rw [a.held, n, update_of_ne (by omega), h.held q (by omega)]
  · obtain ⟨g', e, k⟩ := h.waves y (a.waves ▸ m)
    exact ⟨g', by rw [Option.mem_def, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, k⟩
  · have := h.tags y (a.tags ▸ m); simp; omega
  · rw [a.fair] at m
    have : y = gs.length ∨ y ∈ z.fair := by split_ifs at m <;> simp_all
    rcases this with rfl | m
    · simp
    · have := h.fair y m; simp; omega
theorem Seven.add (h : Seven gs x z t) (a : Added g u M H f z z₁) (a' : Added g (Gates.run (gs ++ [g]) gs.length u) M H f (t g.side) z₁')
    (hu : Ran (gs ++ [g]) g u) (hk : Keyed gs x g u) (hM : ∀ j, Shaped (gs ++ [g]) gs.length g.makes (M j))
    (hM' : ∀ j, Gates.member (gs ++ [g]) (M j) = M j) : Seven (gs ++ [g]) x z₁ (update t g.side z₁') := by
  refine ⟨h.1.add a hu hk hM, fun s => ?_⟩
  by_cases e : s = g.side
  · subst e; rw [update_self]; exact (h.2 _).own h.1 a a' rfl hM'
  · rw [update_of_ne e]; exact (h.2 _).other h.1 a (Ne.symm e)
end MoulinUnaided.Whole.Marking.Spot.Kinds
