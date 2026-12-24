import ExactSeeds.Shares.Proof.StepStartRules
/-! The invariant after a start and after the pass of a round of approval. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Start
open Classical Finset Function Common Engine Protocol Setup
open ExactSeeds.Proof

variable {X : Setup} {p : X.Pub} {pend : X.Pend} {m : X.Mem} {T : X.Tb} {st : X.St} {said maced maced' : X.G.Dg → X.G.H → Prop}
  {i j : X.G.H} {r r' : RunReq X.Γ.N} {g : X.G.Dg} {u : X.G.Sight} {n : ℕ}
theorem leads_first (n : X.Named m r) (t : T (.name (m.naming r)) = some g) : X.Leads m T (m.first r g) := ⟨r, g, n, t, .refl⟩
/-- A run whose name is the digest of a view is a run on the request of the view. -/
theorem _root_.ExactSeeds.Shares.Proof.Setup.Order.startSame
    (o : Order p pend) (h : Has p.st j r') (l : p.Leads u) (t : p.T (.name (p.m.naming r')) = some u.g) :
    r' = u.req := congrArg Sight.req (Leads.unique o.tidy (leads_first (o.named j r' h).1 t) l rfl)
/-- A party with no run on a request has sent nothing for it. -/
theorem _root_.ExactSeeds.Shares.Proof.Setup.Order.startSilent
    (o : Order p pend) (h : ¬ Has p.st i r) (u : X.G.Sight) (l : p.Leads u) (e : u.req = r) : ¬ p.said u.g i := by
  intro s
  obtain ⟨u', l', e', -, ⟨x, hx, k, -⟩, -⟩ := o.said _ _ s
  obtain rfl := Leads.unique o.tidy l' l e'
  exact h ⟨x, hx, k.trans e⟩
theorem _root_.ExactSeeds.Shares.Proof.Setup.Order.startNamed
    (o : Order p pend) (h : MayStart X.Γ p.st i r)
    (c : r.attempts.length ≤ X.G.most ∧ r.gates.length ≤ X.G.most ∧ ∀ y ∈ r.attempts ++ r.gates, y.2 < 2 ^ 16) : X.Named p.m r := by
  refine ⟨c.1, c.2.1, h.2.2.2.2.2.1, fun y hy => ⟨c.2.2 y hy, (o.going _).2 (o.reach.batches.passed ?_)⟩, fun y k => ?_⟩
  · rcases List.mem_append.1 hy with k | k
    · exact ((o.reach.runs i).ready (h.2.2.2.2.2.2.2.2.1 y k)).1.1
    · exact ((o.reach.items i).held (k := .gate) (by simp [h.2.2.2.2.2.2.2.2.2.1 y k])).2.1
  · obtain ⟨q, a, b⟩ := ((o.reach.runs i).ready (h.2.2.2.2.2.2.2.2.1 y k)).1.2.1
    exact ⟨q, by rw [o.reqs, List.getElem?_map]; exact a, b⟩
theorem came_first (e : u.round = 0) : p.Came i u := fun u' _ s => by have := follows_round s.follows; omega

/-- The public memory with a new run of party `i`. -/
def opened (m : X.Mem) (i : X.G.H) (u : X.G.Sight) : X.Mem := { m with runs := update m.runs i (m.runs i ++ [some (false, u)]) }
theorem _root_.ExactSeeds.Shares.Proof.Setup.Order.afterStart
    (o : Order ⟨m, T, st, said, maced⟩ none) (hi : i ∉ X.C) (h : MayStart X.Γ st i r) (nm : X.Named m r)
    (t : T (.name (m.naming r)) = some g)
    (hm : ∀ g' j, maced' g' j ↔ maced g' j ∨ (g' = g ∧ j = i ∧ X.Γ.approval = true ∧ r.again = false))
    (hp : pend = if X.Γ.approval ∧ !r.again then none else some (i, (m.runs i).length, m.first r g)) :
    Order ⟨opened m i (m.first r g), T, began st i (startAt X.Γ (st.party i) r) r
      (Fires X.Γ X.C (put st i (startAt X.Γ (st.party i) r)) r), said, maced'⟩ pend := by
  have nx := next_start (cap := X.cap) (E := hintOf X.Γ X.H X.pk) (T := X.topOf) hi h
  have l : X.Leads m T (m.first r g) := leads_first nm t
  have sil := o.startSilent (not_has (o.reach.runs i) h)
  have len : (m.runs i).length = (st.party i).runs.length := o.length i
  exact {
    reach := o.reach.step nx fun _ _ => rfl
    reqs := o.reqs
    going := o.going
    passed := o.passed
    known := o.known
    tidy := ⟨o.tidy.calls, o.tidy.batches, o.tidy.offers⟩
    length := fun j => by
      rw [start_runs]
      by_cases e : j = i
      · subst e; simpa [opened] using len
      · simpa [opened, update_of_ne e] using o.length j
    corrupt := fun j c => by
      have e : j ≠ i := fun e => hi (e ▸ c)
      simpa [opened, update_of_ne e] using o.corrupt j c
    named := fun j r' k => by
      rcases start_has.1 k with k | ⟨-, rfl⟩
      · exact o.named j r' k
      · exact ⟨nm, fun e => by simp [show T (.name (m.naming r')) = none from e] at t⟩
    shut := fun j n k => by
      rcases snoc_cases k with k | ⟨-, -, k⟩
      · exact let ⟨z, a, b⟩ := o.shut j n k; ⟨z, start_old a, b⟩
      · cases k
    waits := fun j n u k q => by
      rcases snoc_cases k with k | ⟨rfl, rfl, k'⟩
      · exact let ⟨a, b⟩ := o.waits j n u k (by simp); ⟨start_old a, b⟩
      · obtain rfl : u = m.first r g := by simpa using k'
        have ap : X.Γ.approval ∧ !r.again := by by_contra c; exact q _ (hp.trans (if_neg c))
        refine ⟨?_, l, rfl, sil⟩
        rw [len, start_new, show (!X.Γ.approval || r.again) = false by simpa using ap]; rfl
    runs := fun j n u k q => by
      rcases snoc_cases k with k | ⟨-, -, k⟩
      · exact let ⟨a, b⟩ := o.runs j n u k (by simp); ⟨start_old a, b⟩
      · simp at k
    pend := fun j n v e => by
      rw [hp] at e
      split_ifs at e with ap
      obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ (m.runs i).length = n ∧ m.first r g = v := by simpa using e
      have s : (m.first r g).step X.t = .top := (First.step (l.grown.first rfl)).2
      refine ⟨hi, by simp [opened], l, by simp [s], sil _ l rfl, came_first rfl, fun u' l' s' e => (sil u' l' e s').elim, true, ?_,
        by simp [Sight.Goes, s]⟩
      rw [len, start_new, show (!X.Γ.approval || r.again) = true by simpa [or_iff_not_imp_left] using ap]; rfl
    said := fun g' j s => let ⟨u, a, b, c, d, e⟩ := o.said g' j s; ⟨u, a, b, c, grows _ _ _ _ _ _ _ _ nx _ _ _ d, e⟩
    line := o.line
    maced := fun g' j => by
      refine (hm g' j).trans ⟨?_, ?_⟩
      · rintro (k | ⟨rfl, rfl, k⟩)
        · exact let ⟨r', a, b⟩ := (o.maced g' j).1 k; ⟨r', start_has.2 (.inl a), b⟩
        · exact ⟨r, start_has.2 (.inr ⟨rfl, rfl⟩), t, k⟩
      · rintro ⟨r', a, b, c⟩
        rcases start_has.1 a with a | ⟨rfl, rfl⟩
        · exact .inl ((o.maced g' j).2 ⟨r', a, b, c⟩)
        · exact .inr ⟨Option.some.inj (b.symm.trans t), rfl, c⟩
    tokens := fun j y k => by
      rw [start_tokens] at k
      exact let ⟨r', a, b⟩ := o.tokens j y k; ⟨r', a, nx.keeps.started b⟩ }

theorem _root_.ExactSeeds.Shares.Proof.Setup.Order.afterPass
    (o : Order ⟨m, T, st, said, maced⟩ none) (h : (m.runs i)[n]? = some (some (false, u)))
    (s : Started X.Γ X.C st u.req.S u.req) :
    Order ⟨m, T, began st i (approvedAt (st.party i) n u.req []) u.req True, said, maced⟩ (some (i, n, u)) := by
  have hi : i ∉ X.C := fun c => by simp [show m.runs i = [] from o.corrupt i c] at h
  obtain ⟨run, l, rd, sil⟩ := o.waits i n u h (by simp)
  have nx := next_approved (cap := X.cap) (E := hintOf X.Γ X.H X.pk) (T := X.topOf) hi run s
  have has {j r} : Has (began st i (approvedAt (st.party i) n u.req []) u.req True) j r ↔ Has st j r := by
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun k => k.mono nx.keeps⟩
    rcases approved_mem hx with hx | ⟨rfl, rfl⟩
    exacts [⟨x, hx, e⟩, ⟨_, List.mem_of_getElem? run, e⟩]
  have old {j n' z} (k : (m.runs j)[n']? = some z) (e : z ≠ some (false, u)) : ¬ (j = i ∧ n' = n) := by
    rintro ⟨rfl, rfl⟩; exact e (Option.some.inj (k.symm.trans h))
  obtain ⟨vw, tp⟩ := First.step (Leads.grown l |>.first rd)
  exact {
    reach := o.reach.step nx fun _ _ => rfl
    reqs := o.reqs
    going := o.going
    passed := o.passed
    known := o.known
    tidy := o.tidy
    length := fun j => by
      rw [approved_runs]
      split_ifs
      · rw [List.length_set]; exact o.length j
      · exact o.length j
    corrupt := o.corrupt
    named := fun j r k => o.named j r (has.1 k)
    shut := fun j n' k => let ⟨z, a, b⟩ := o.shut j n' k; ⟨z, (approved_old (old k (by simp))).trans a, b⟩
    waits := fun j n' u' k q =>
      let ⟨a, b⟩ := o.waits j n' u' k (by simp)
      ⟨(approved_old fun e => q u (by rw [e.1, e.2])).trans a, b⟩
    runs := fun j n' u' k q => let ⟨a, b⟩ := o.runs j n' u' k (by simp); ⟨(approved_old (old k (by simp))).trans a, b⟩
    pend := fun j n' v e => by
      obtain ⟨rfl, rfl, rfl⟩ : i = j ∧ n = n' ∧ u = v := by simpa using e
      refine ⟨hi, (List.getElem?_eq_some_iff.1 h).1, l, by simp [tp], sil _ l rfl, came_first rd,
        fun u' l' s' e => (sil u' l' e s').elim, true, ?_, by simp [Sight.Goes, tp]⟩
      rw [approved_runs, if_pos rfl, vw]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 run).1
    said := fun g' j s => let ⟨u, a, b, c, d, e⟩ := o.said g' j s; ⟨u, a, b, c, grows _ _ _ _ _ _ _ _ nx _ _ _ d, e⟩
    line := o.line
    maced := fun g' j => (o.maced g' j).trans (exists_congr fun r => and_congr_left' has.symm)
    tokens := fun j y k => by
      rcases approved_tokens k with k | rfl
      · exact let ⟨r', a, b⟩ := o.tokens j y k; ⟨r', a, nx.keeps.started b⟩
      · exact ⟨_, rfl, nx.keeps.started s⟩ }

/-! ## The values -/

variable {μ : X.G.Streams} {st₀ : X.St} {L : BoxLog X.G} {x : X.G.Log} {W : VaultLog X.G} {q : Local X.Γ.N} {f : Prop}
theorem _root_.ExactSeeds.Shares.Proof.Setup.Tied.afterBegin
    (t : Tied μ ⟨m, T, st, said, maced⟩ st₀ L x W) (R) (b : ∀ j r' v, HasSent X.Γ (began st i q r f) j r' v → v ≠ [] →
    HasSent X.Γ st j r' v) : Tied μ ⟨{ m with runs := R }, T, began st i q r f, said, maced'⟩ (began st₀ i q r f) L x W :=
  { t with
    same := by rw [t.same]; rfl
    filled := ⟨t.filled.parts, t.filled.hot⟩
    low := fun r' v a g e s c => t.low r' v a g e (fun j k k' => b j r' v (s j k k') (by rintro rfl; cases e)) c
    band := fun r' v a g D j e k s => t.band r' v a g D j e k (b j r' v s (by rintro rfl; cases e)) }
/-- The MACs of a start, from one draw on both sides. -/
theorem _root_.ExactSeeds.Shares.Proof.Setup.Tied.afterMacs
    (t : Tied μ p st₀ L x W) (d : X.Tidy p.m p.T) (l : p.Leads u) (n : x.macs u.g i = none) (y : X.G.H → X.G.Mac) :
    let ends := if i ∈ u.req.S then u.req.O.erase i \ X.C else ∅
    Tied μ p st₀ { L with
        macs := update L.macs u.g (update (L.macs u.g) i (some (ends, fun v => if v ∈ ends then y v else 0)))
        foul := L.foul ∨ L.Fouls X.C (.mac u.g i ends) }
      { x with macs := update x.macs u.g (update (x.macs u.g) i (some fun v =>
        if i ∈ u.req.S ∧ v ∈ u.req.O.erase i then (if v ∈ X.C then p.m.streams.mac u.g i v else y v) else 0)) } W :=
  { t with
    fair := ⟨fun k => k.elim t.fair.1 fun k => k ((t.macsNone _ _).2 n), t.fair.2⟩
    macs := fun u' j l' rd => by
      by_cases e : u'.g = u.g
      · obtain rfl := Leads.unique d l' l e
        by_cases e : j = i
        · subst e
          simp only [update_self, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
          funext v
          by_cases a : j ∈ u'.req.S <;> by_cases b : v ∈ X.C <;> simp [a, b]
        · simpa only [update_self, update_of_ne e] using t.macs u' j l' rd
      · simpa only [update_of_ne e] using t.macs u' j l' rd
    macsNone := fun g j => by
      by_cases e : g = u.g
      · subst e
        by_cases e : j = i
        · subst e; simp
        · simpa only [update_self, update_of_ne e] using t.macsNone _ j
      · simpa only [update_of_ne e] using t.macsNone g j }
end ExactSeeds.Shares.Proof.Start
