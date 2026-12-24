import ExactSeeds.Robust.Proof.RulesParts
import ExactSeeds.Robust.Proof.RulesStep
import ExactSeeds.Proof.RulesRuns
/-! # The runs of a party -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (getElem?_set_cases)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

/-- What holds of a request on which party `j` has started a run. -/
structure Static (st : State Γ τ) (j : Fin Γ.N) (r : Request Γ) : Prop where
  mem : j ∈ r.O
  card : 2 * Γ.f + 1 ≤ #r.O
  ne : r.attempts ≠ []
  nodup : r.attempts.Nodup
  gates : r.gates.Nodup
  slots : r.gates ≠ [] ∧ (range r.gates.length).image r.gateSlot ⊆ (range r.attempts.length).image r.slot
  source : ∀ x ∈ r.attempts ++ r.gates, ∃ P ∈ st.preparers x, r.O ⊆ P
  admits : Γ.admits r.msg
  approves : r.msg ∈ (st.party j).approves
  attempt : ∀ a ∈ r.attempts, Passed st a.1 ∧ IsAttempt st a ∧ (st.party j).joined a.1 = some false
  gate : ∀ y ∈ r.gates, (st.party j).joined y.1 = some false ∧ Passed st y.1 ∧ Makes st .gate y
theorem Static.mono {r} (h : Static st j r) (g : Keeps st st') : Static st' j r :=
  ⟨h.mem, h.card, h.ne, h.nodup, h.gates, h.slots, fun x hx => let ⟨P, a, b⟩ := h.source x hx; ⟨P, g.preparers a, b⟩, h.admits,
    g.approves h.approves, fun a ha => let ⟨x, y, z⟩ := h.attempt a ha; ⟨g.passed x, g.isAttempt y, g.done z⟩,
    fun a ha => let ⟨x, y, z⟩ := h.gate a ha; ⟨g.done x, g.passed y, g.makes z⟩⟩
theorem MayStart.ready {r} (m : MayStart st j r) : ∀ a ∈ r.attempts, (st.party j).ready a = true := m.2.2.2.2.2.2.1
theorem MayStart.free {r} (m : MayStart st j r) : ∀ y ∈ r.gates, (st.party j).hold .gate y = .free := m.2.2.2.2.2.2.2.1
/-- The run has sent Fetch and Shift on the nonce of the attempt `a`. -/
def SpentK (x : Run Γ) (a : Name) : Prop :=
  ∃ i w s φ, x.req.attempts[i]? = some a ∧ [.tops w, .shifts s, .marks φ] <+: x.view ∧ φ i = 0
/-- Where a run comes from. -/
theorem Move.runs_back {p} (h : Move C E T st st' j p) {m : ℕ} {z'} (hz : p.runs[m]? = some z') :
    (∃ z, (st.party j).runs[m]? = some z ∧ z'.req = z.req ∧ z'.view = z.view ∧ (z'.live = true → z.live = true)) ∨
    (∃ r v x, (st.party j).runs[m]? = some ⟨r, v, true⟩ ∧ Allowed C E T st r v x ∧ z'.req = r ∧
      z'.view = v ++ [x] ∧ p = replyAt (st.party j) m r (E r (v ++ [x]).head?) v x) ∨
    ∃ r, MayStart st j r ∧ p = startAt (st.party j) r ∧ m = (st.party j).runs.length ∧ z' = ⟨r, [], true⟩ := by
  cases h with
  | start r _ ms =>
    simp only [startAt, List.getElem?_append] at hz
    split_ifs at hz with l
    · exact .inl ⟨z', hz, rfl, rfl, id⟩
    · obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 hz
      exact .inr (.inr ⟨r, ms, rfl, by simp at k; omega, by simp⟩)
  | act n r v x h a =>
    obtain ⟨b, e⟩ := replyAt_runs (st.party j) n r (E r (v ++ [x]).head?) v x
    rw [e] at hz
    rcases getElem?_set_cases hz with ⟨-, e⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨z', e, rfl, rfl, id⟩, .inr (.inl ⟨r, v, x, h, a, rfl, rfl, rfl⟩)]
  | closeRun n x h =>
    rcases getElem?_set_cases hz with ⟨-, e⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨z', e, rfl, rfl, id⟩, .inl ⟨_, h, rfl, rfl, by simp⟩]
  | restart =>
    obtain ⟨z, e, rfl⟩ : ∃ z, (st.party j).runs[m]? = some z ∧ { z with live := false } = z' := by simpa [restartAt] using hz
    exact .inl ⟨z, e, rfl, rfl, by simp⟩
  | _ => exact .inl ⟨z', hz, rfl, rfl, id⟩
theorem Move.req_back {p} (h : Move C E T st st' j p) {m : ℕ} {z'} (hz : p.runs[m]? = some z') :
    (∃ z, (st.party j).runs[m]? = some z ∧ Extends z z') ∨
    ∃ r, MayStart st j r ∧ p = startAt (st.party j) r ∧ m = (st.party j).runs.length ∧ z' = ⟨r, [], true⟩ := by
  rcases h.runs_back hz with ⟨z, e, -⟩ | ⟨r, v, x, e, -⟩ | k
  · obtain ⟨y, hy, k⟩ := h.runs e; rw [hz] at hy; cases hy; exact .inl ⟨z, e, k⟩
  · obtain ⟨y, hy, k⟩ := h.runs e; rw [hz] at hy; cases hy; exact .inl ⟨_, e, k⟩
  · exact .inr k
theorem name_of_lt {r : Request Γ} {a : ℕ} (h : a < r.attempts.length) : r.attempts[a]? = some (r.name a) := by
  simp [Request.name, h]
theorem name_eq {r : Request Γ} {a : ℕ} {x} (h : r.attempts[a]? = some x) : r.name a = x := by
  simp [Request.name, List.getD_eq_getElem?_getD, h]
theorem close_hold {p : Local Γ} {as k y a} (e : p.hold k y = .bound a) (n : a ∉ as) : (p.close as).hold k y = .bound a := by
  simp only [Local.close]; grind
theorem mem_nextOf {r : Request Γ} {φ a} : a ∈ nextOf r φ ↔ ∃ i, r.attempts[i]? = some a ∧ φ i = 0 := by
  simp only [nextOf, List.mem_map, mem_unmarked, List.mem_singleton, forall_eq]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, e ▸ name_of_lt h.1, h.2⟩, fun ⟨i, e, h⟩ => ⟨i, ⟨(List.getElem?_eq_some_iff.1 e).1, h⟩, name_eq e⟩⟩
/-- A kept part stays bound to its attempt until the party closes the attempt or spends the part. -/
theorem Move.bound {p y a} (h : Move C E T st st' j p) (I : Items st j) (e : (st.party j).hold .kept y = .bound a) :
    p.hold .kept y = .bound a ∨ p = restartAt (st.party j) ∨ ((st.party j).ready a = true ∧ p.ready a = false) ∨
    ∃ (n : ℕ) (x : Run Γ), (st.party j).runs[n]? = some x ∧ a ∈ x.req.attempts ∧
      ∀ x', p.runs[n]? = some x' → x'.live = false ∨ 3 ≤ x'.view.length := by
  have dead {n : ℕ} {x z : Run Γ} {l : List (Run Γ)} (k : (l.set n { x with live := false })[n]? = some z) :
      z.live = false ∨ 3 ≤ z.view.length := by
    rcases getElem?_set_cases k with ⟨k, -⟩ | ⟨-, rfl⟩
    exacts [(k rfl).elim, .inl rfl]
  cases h with
  | join b r _ m => have := (m.2.2.2 .kept).2 y; have := m.2.2.1; exact .inl (by simp only [joinAt]; grind)
  | verdict b r pass _ m => have := (I.held (k := .kept) (x := y) (by simp [e])).1; exact .inl (by simp only [Local.verdict]; grind)
  | start => exact .inl (by simpa [startAt] using e)
  | act n r v x h =>
    by_cases ha : a ∈ r.attempts
    swap
    · left
      rcases replyAt_cases (st.party j) n r (E r (v ++ [x]).head?) v x with
        ⟨_, k, ⟨_, _, φ, -, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ <;> rw [k]
      · refine close_hold ?_ fun k => ha (List.mem_filter.1 k).1
        have : a ∉ nextOf r φ := fun k => let ⟨_, k, _⟩ := mem_nextOf.1 k; ha (List.mem_of_getElem? k)
        simp only [spendKept, setRun]; grind
      · simpa [spendGate, setRun] using e
      · simpa [Local.closeRun] using close_hold (p := setRun _ n _) e ha
      · exact e
    rcases replyAt_cases (st.party j) n r (E r (v ++ [x]).head?) v x with
        ⟨_, k, ⟨_, _, φ, -, l, rfl⟩ | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ <;> rw [k]
    · refine .inr (.inr (.inr ⟨n, _, h, ha, fun z hz => ?_⟩))
      rcases getElem?_set_cases hz with ⟨k, -⟩ | ⟨-, rfl⟩
      exacts [(k rfl).elim, .inr (by rw [l]; rfl)]
    · exact .inl (by simpa [spendGate, setRun] using e)
    · exact .inr (.inr (.inr ⟨n, _, h, ha, fun z hz => dead hz⟩))
    · exact .inl e
  | closeRun n x h =>
    by_cases ha : a ∈ x.req.attempts
    · exact .inr (.inr (.inr ⟨n, _, h, ha, fun z hz => dead hz⟩))
    · exact .inl (by simpa [Local.closeRun] using close_hold e ha)
  | closeAttempt b h =>
    by_cases ha : a = b
    · exact .inr (.inr (.inl ⟨ha ▸ h, by simp [Local.close, ha]⟩))
    · exact .inl (close_hold e (by simpa using ha))
  | drop k x h => exact .inl (by rw [dropAt_hold]; grind)
  | restart => exact .inr (.inl rfl)
  | _ => exact .inl e
theorem Move.ready {p a} (h : Move C E T st st' j p) (e : p.ready a = true) :
    ((st.party j).ready a = true ∧ ∀ r, p = startAt (st.party j) r → a ∉ r.attempts) ∨
    ∃ r, reqOf st a.1 = some r ∧ (st.party j).joined a.1 = some true ∧ Passed st' a.1 ∧ a.2 < r.attempts.length ∧
      p = (st.party j).verdict a.1 r true := by
  by_cases o : (st.party j).ready a = true
  · exact .inl ⟨o, fun r k m => by simp [k, startAt, m] at e⟩
  cases h with
  | verdict b r pass hr m ps =>
    obtain ⟨rfl, rfl, l⟩ : pass = true ∧ a.1 = b ∧ a.2 < r.attempts.length := by simp only [Local.verdict] at e; grind
    exact .inr ⟨r, hr, m, (ps rfl).2, l, rfl⟩
  | act n r v x =>
    rcases replyAt_cases (st.party j) n r (E r (v ++ [x]).head?) v x with
      ⟨_, k, ⟨_, _, φ, -, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ <;> rw [k] at e <;>
      simp [Local.close, Local.closeRun, spendKept, spendGate, setRun, o] at e
  | _ => simp [startAt, joinAt, auditAt, Local.close, Local.closeRun, dropAt, restartAt, o] at e
/-- A run spends a kept part in the act in which it sends Fetch and Shift on the nonce. -/
theorem Move.spentK {p a} {m : ℕ} {x'} (h : Move C E T st st' j p) (hx : p.runs[m]? = some x') (s : SpentK x' a) :
    ∃ x, (st.party j).runs[m]? = some x ∧ (SpentK x a ∨ (x.live = true ∧ x.view.length < 3 ∧ a ∈ x.req.attempts ∧
      p.joined = (st.party j).joined ∧ ∀ y, (st.party j).hold .kept y = .bound a → p.hold .kept y = .gone)) := by
  obtain ⟨i, w, s, φ, hi, pre, z⟩ := s
  rcases h.runs_back hx with ⟨x, e, a, b, -⟩ | ⟨r, v, x, e, -, a, b, rfl⟩ | ⟨r, -, -, -, rfl⟩
  · exact ⟨x, e, .inl ⟨i, w, s, φ, a ▸ hi, b ▸ pre, z⟩⟩
  · refine ⟨_, e, ?_⟩
    rw [a] at hi; rw [b, List.prefix_concat_iff] at pre
    rcases pre with pre | pre
    · refine .inr ⟨rfl, by have := congrArg List.length pre; simp at this ⊢; omega, List.mem_of_getElem? hi,
        replyAt_joined .., fun y hy => ?_⟩
      have s : r.step (E r (v ++ [x]).head?) (v ++ [x]) = .shift true :=
        step_shift_true.2 ⟨w, s, φ, pre.symm, i, (List.getElem?_eq_some_iff.1 hi).1, z⟩
      have nx := mem_nextOf.2 ⟨i, hi, z⟩
      rw [replyAt_hold, s, ← pre]
      have gone {p : Local Γ} {as} (k : p.hold .kept y = .gone) : (p.close as).hold .kept y = .gone := by
        simp [Local.close, k]
      exact gone (p := spendKept (setRun ..) (nextOf r φ)) (if_pos ⟨rfl, _, nx, hy⟩)
    · exact .inl ⟨i, w, s, φ, hi, pre, z⟩
  · simp at pre
/-- The runs of party `j`, and the kept parts of their attempts. -/
structure Runs (st : State Γ τ) (j : Fin Γ.N) : Prop where
  static : ∀ {n : ℕ} {x}, (st.party j).runs[n]? = some x → Static st j x.req
  ready : ∀ {a}, (st.party j).ready a = true → (Passed st a.1 ∧ IsAttempt st a ∧ (st.party j).joined a.1 = some false) ∧
    (∀ y, PartOf st .kept a y → (st.party j).hold .kept y = .bound a) ∧
    ∀ (n : ℕ) x, (st.party j).runs[n]? = some x → a ∉ x.req.attempts
  once : ∀ {n n' : ℕ} {x x' a}, (st.party j).runs[n]? = some x → (st.party j).runs[n']? = some x' → a ∈ x.req.attempts →
    a ∈ x'.req.attempts → n = n'
  live : ∀ {n : ℕ} {x a y}, (st.party j).runs[n]? = some x → x.live = true → x.view.length < 3 → a ∈ x.req.attempts →
    PartOf st .kept a y → (st.party j).hold .kept y = .bound a
  spent : ∀ {n : ℕ} {x a y}, (st.party j).runs[n]? = some x → SpentK x a → PartOf st .kept a y →
    (st.party j).hold .kept y = .gone
  ahead : ∀ {n : ℕ} {x a y b}, (st.party j).runs[n]? = some x → SpentK x a → PartOf st .kept a y →
    (st.party j).joined b ≠ none → ¬ Going st b → ¬ Names st b .kept y
theorem Items.part (I : Items st j) {k a y} (d : (st.party j).joined a.1 = some false) (ps : Passed st a.1)
    (pa : PartOf st k a y) : (st.party j).joined y.1 = some false ∧ Passed st y.1 := by
  by_cases e : y.1 = a.1
  · exact e ▸ ⟨d, ps⟩
  · exact let ⟨x, z, _⟩ := I.carried (by simp [d]) pa.names e; ⟨x, z⟩
theorem Keeps.attempt_back (g : Keeps st st') {k a y} (i : IsAttempt st a) : PartOf st' k a y → PartOf st k a y :=
  let ⟨_, h, _⟩ := i; g.partOf_back h
theorem Runs.step (R : Runs st j) (B : Batches C st) (I : Items st j) (h : Next C cap E T st st') : Runs st' j := by
  have g := h.keeps
  have mv := h.move j
  have sp {n : ℕ} {x a} (hx : (st.party j).runs[n]? = some x) (s : SpentK x a) : a ∈ x.req.attempts :=
    let ⟨_, _, _, _, k, _⟩ := s; List.mem_of_getElem? k
  refine ⟨fun {n x} hx => ?_, fun {a} e => ?_, fun {n n' x x' a} hx hx' ha ha' => ?_,
    fun {n x a y} hx l s ha pa => ?_, fun {n x a y} hx s pa => ?_, fun {n x a y b} hx s pa hb ng nb => ?_⟩
  · rcases mv.req_back hx with ⟨z, hz, e, -⟩ | ⟨r, m, -, -, rfl⟩
    · exact e ▸ (R.static hz).mono g
    · obtain ⟨a, b, c, d, e, f, rd, fr, sr, ad, ap⟩ := m
      exact Static.mono ⟨a, b, c, d, e, f, sr, ad, ap, fun a ha => (R.ready (rd a ha)).1,
        fun y hy => I.held (by simp [fr y hy])⟩ g
  · rcases mv.ready e with ⟨o, ns⟩ | ⟨r, hr, m, ps, l, k⟩
    · obtain ⟨⟨ps, ia, d⟩, bd, nr⟩ := R.ready o
      refine ⟨⟨g.passed ps, g.isAttempt ia, g.done d⟩, fun y pa => ?_, fun n x hx => ?_⟩
      · rcases mv.bound I (bd y (g.attempt_back ia pa)) with k | k | ⟨-, k⟩ | ⟨n, x, hx, k, -⟩
        exacts [k, by simp [k, restartAt] at e, by simp [k] at e, (nr n x hx k).elim]
      · rcases mv.req_back hx with ⟨z, hz, k, -⟩ | ⟨r, m, k, -, rfl⟩
        exacts [k ▸ nr n z hz, ns r k]
    · have f := I.fits' (by simp [m]) hr
      refine ⟨⟨ps, ⟨r, g.req hr, l⟩, by simp [k, Local.verdict]⟩, fun y ⟨r', hr', pa⟩ => ?_, fun n x hx ha => ?_⟩
      · rw [g.req hr] at hr'; cases hr'
        have mem := List.mem_of_getElem? pa
        have ix : (partsOf r .kept).idxOf y = a.2 := by
          obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 pa; exact (f.nodup .kept).idxOf_getElem ..
        have := f.new .kept y mem; have := I.waits m ⟨r, hr, mem⟩
        rw [k]; simp only [Local.verdict]; grind
      · rw [k] at hx
        have := ((R.static hx).attempt a ha).2.2; simp [m] at this
  · rcases mv.req_back hx with ⟨z, hz, k, -⟩ | ⟨r, m, e, l, rfl⟩ <;>
      rcases mv.req_back hx' with ⟨z', hz', k', -⟩ | ⟨r', m', e', l', rfl⟩
    · exact R.once hz hz' (k ▸ ha) (k' ▸ ha')
    · exact ((R.ready (MayStart.ready m' a ha')).2.2 n z hz (k ▸ ha)).elim
    · exact ((R.ready (MayStart.ready m a ha)).2.2 n' z' hz' (k' ▸ ha')).elim
    · exact l.trans l'.symm
  · rcases mv.req_back hx with ⟨z, hz, k, pre, lv⟩ | ⟨r, m, e, -, rfl⟩
    · rw [k] at ha
      have bd := R.live hz (lv l) (pre.length_le.trans_lt s) ha (g.attempt_back ((R.static hz).attempt a ha).2.1 pa)
      rcases mv.bound I bd with k | k | ⟨k, -⟩ | ⟨n', x', hx', ha', k⟩
      · exact k
      · rw [k] at hx; simp only [restartAt, List.getElem?_map, hz, Option.map_some, Option.some.injEq] at hx
        simp [← hx] at l
      · exact ((R.ready k).2.2 n z hz ha).elim
      · obtain rfl := R.once hz hx' ha ha'
        have := k x hx; simp [l] at this; omega
    · have rd := R.ready (MayStart.ready m a ha)
      simpa [e, startAt] using rd.2.1 y (g.attempt_back rd.1.2.1 pa)
  · obtain ⟨z, hz, k | ⟨l, s, ha, -, k⟩⟩ := mv.spentK hx s
    · obtain ⟨ps, ia, d⟩ := (R.static hz).attempt a (sp hz k)
      have pa := g.attempt_back ia pa
      exact mv.gone I (R.spent hz k pa) (I.part d ps pa).1
    · exact k y (R.live hz l s ha (g.attempt_back ((R.static hz).attempt a ha).2.1 pa))
  · have ng : ¬ Going st b := fun k => ng (g.going k)
    obtain ⟨z, hz, k⟩ := mv.spentK hx s
    obtain ⟨ps, ia, d⟩ := (R.static hz).attempt a (k.elim (sp hz) fun k => k.2.2.1)
    have pa := g.attempt_back ia pa
    have yb : y.1 ≠ b := fun e => ng (e ▸ B.passed (I.part d ps pa).2)
    rcases k with k | ⟨l, s, ha, jn, -⟩
    · rcases mv.joined_cases hb with o | ⟨r, hr, m, -⟩
      · exact R.ahead hz k pa o ng (I.names_back g o nb)
      · have := MayJoin.free m ((names_of (g.req hr)).1 nb) yb; simp [R.spent hz k pa] at this
    · rw [jn] at hb
      have := I.pending hb ng (I.names_back g hb nb) yb; simp [R.live hz l s ha pa] at this
theorem Reach.runs (h : Reach C cap E T st) (j : Fin Γ.N) : Runs st j := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step r n _ ih => exact ih.step r.batches (r.items j) n
end ExactSeeds.Robust.Proof
