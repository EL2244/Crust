import ExactSeeds.Robust.Witness.IdealSteps
/-! # Tools that drive runs on one attempt and one gate

One batch of all holders makes some attempts and one gate. Honest parties then start requests on one attempt and this gate, and take
replies. The lemmas follow the memory of each party through these steps, under any of the changed rules. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
namespace Drive
variable {Γ : Profile} {K : Knobs} {C : Finset (Fin Γ.N)} {k : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ}
  {st st' st'' : State Γ Unit} {i : Fin Γ.N} {O P : Finset (Fin Γ.N)} {m : Bytes} {a : ℕ} {r : Request Γ} {v : List Reply} {x : Reply}

/-- A batch of all holders, with `k` attempts on new parts and one gate. -/
def stock (Γ : Profile) (k : ℕ) : BatchReq Γ.N := ⟨univ, none, k, k, 1, (List.range k).map fun i => ((0, i), (0, i))⟩
/-- The request among `O` on the message `m`, the attempt `a` of this batch and its gate. -/
def one (O : Finset (Fin Γ.N)) (m : Bytes) (a : ℕ) : Request Γ := ⟨m, O, [(0, a)], [(0, 0)], 0, 0⟩
variable (K C k E) in
/-- The steps reach the state, the batch has gone on, and no error was named at Fetch. -/
structure Good (st : State Γ Unit) : Prop where
  walk : K.Walk C k E st
  prep : ∀ i, st.preparers (0, i) = some univ
  owner : ∀ i < k, st.owner (0, i) = some (0, i)
  clean : ∀ a s, (st.errors a s).getD 0 = 0
/-- What later steps keep. -/
structure Grow (st st' : State Γ Unit) : Prop where
  seen : ∀ x ∈ st.seen, x ∈ st'.seen
  sent : ∀ j r v, HasSent st j r v → HasSent st' j r v
  errors : ∀ a s, st.errors a s = some 0 → st'.errors a s = some 0
  settled : ∀ a m, st.settled a = some m → st'.settled a = some m
theorem Grow.rfl : Grow st st := ⟨fun _ => id, fun _ _ _ => id, fun _ _ => id, fun _ _ => id⟩
theorem Grow.trans (h : Grow st st') (h' : Grow st' st'') : Grow st st'' :=
  ⟨fun x e => h'.1 x (h.1 x e), fun j r v e => h'.2 j r v (h.2 j r v e), fun a s e => h'.3 a s (h.3 a s e),
    fun a m e => h'.4 a m (h.4 a m e)⟩
theorem Grow.allSent (h : Grow st st') (s : Sent C st r v) : Sent C st' r v := fun j o c => h.sent j r v (s j o c)
theorem Grow.row (h : Grow st st') {w n} (s : Row st r v a w n) : Row st' r v a w n := by
  unfold Row at s ⊢
  split at s
  · exact s
  · exact ⟨h.errors _ _ s.1, h.seen _ s.2⟩
  · exact h.seen _ s
  · exact h.seen _ s
  · exact h.seen _ s
  · exact s
theorem Grow.mayPass (h : Grow st st') {c w} (s : MayPass C st r v c a w) : MayPass C st' r v c a w := by
  refine ⟨h.allSent s.1, ?_⟩
  have := s.2
  cases c
  · exact fun n l => h.row (this n l)
  · exact ⟨fun n l => h.row (this.1 n l), this.2.imp fun _ => h.seen _⟩
  · exact ⟨h.row this.1, fun e => h.row (this.2 e)⟩
  · exact h.row this
theorem Grow.allowed (h : Grow st st') (s : K.Allowed C E st r v x) : K.Allowed C E st' r v x :=
  fun c a g e e' => ⟨h.allSent (s c a g e e').1, h.mayPass (s c a g e e').2⟩

/-- The parties of `P` act in turn. -/
theorem sweep {I : State Γ Unit → Prop} {A : Fin Γ.N → State Γ Unit → Prop} (P : Finset (Fin Γ.N))
    (step : ∀ s, ∀ j ∈ P, I s → s.party j = st.party j →
      ∃ s', I s' ∧ A j s' ∧ ∀ i ≠ j, s'.party i = s.party i ∧ (A i s → A i s')) (h : I st) :
    ∃ s, I s ∧ (∀ j ∈ P, A j s) ∧ ∀ j ∉ P, s.party j = st.party j := by
  induction P using Finset.induction_on with
  | empty => exact ⟨st, h, by simp, fun _ _ => rfl⟩
  | insert j P n ih =>
    obtain ⟨s, a, b, c⟩ := ih fun s i hi => step s i (mem_insert_of_mem hi)
    obtain ⟨s', a', b', c'⟩ := step s j (mem_insert_self ..) a (c j n)
    refine ⟨s', a', fun i hi => ?_, fun i hi => ?_⟩
    · by_cases e : i = j
      · exact e ▸ b'
      · exact (c' i e).2 (b i ((mem_insert.1 hi).resolve_left e))
    · rw [mem_insert, not_or] at hi; rw [(c' i hi.1).1, c i hi.2]

/-- The party approves `m` alone, has no run, and holds the attempts and the gate of the batch. -/
structure Stocked (k : ℕ) (m : Bytes) (p : Local Γ) : Prop where
  approves : p.approves = [m]
  runs : p.runs = []
  ready : ∀ a < k, p.ready (0, a) = true
  gate : p.hold .gate (0, 0) = .free
  refused : p.refused = []
  audits : p.audits = []
theorem parts_stock {c : Item} (h : c ≠ .gate) : partsOf (stock Γ k) c = (List.range k).map (0, ·) := by
  cases c <;> simp [partsOf, stock] at h ⊢ <;> exact fun _ _ => rfl
theorem mayJoin_stock (N : 2 * Γ.f + 1 ≤ Γ.N) (h : (st.party i).joined 0 = none) : MayJoin st i 0 (stock Γ k) := by
  refine ⟨mem_univ _, by simpa [stock] using N, h, fun c => ?_⟩
  by_cases e : c = .gate
  · simp [e, partsOf]
  rw [parts_stock e]
  refine ⟨List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2, fun x hx => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  cases c <;> simp_all [newOf, stock]
/-- Each honest party `j` approves `ap j`, joins the batch and becomes ready. -/
theorem prepared (K : Knobs) (C : Finset (Fin Γ.N)) (k : ℕ) (E) (N : 2 * Γ.f + 1 ≤ Γ.N) (ap : Fin Γ.N → Bytes) :
    ∃ st, Good K C k E st ∧ st.settled = (fun _ => none) ∧ ∀ j ∉ C, Stocked k (ap j) (st.party j) := by
  let B : Batch Γ.N := ⟨stock Γ k, false, false, false⟩
  obtain ⟨s, ⟨h, e⟩, a, -⟩ := sweep (st := { State.start () with batches := [B] })
    (I := fun s => K.Walk C k E s ∧ s.batches = [B] ∧ s.count = 0 ∧ (∀ a c, s.errors a c = none) ∧ s.settled = fun _ => none)
    (A := fun j s => s.party j = joinAt ⟨[ap j], fun _ _ => .gone, fun _ => false, fun _ => none, [], [], []⟩ 0 (stock Γ k)) Cᶜ
    (fun s j hj ⟨h, e⟩ q => ⟨_, ⟨(h.step (.approve j (ap j))).step (.join j 0 B (by simp [put, e.1]) (mem_compl.1 hj)
      (mayJoin_stock N (by simp [put, q, State.start]))), e⟩, by simp [put, q, State.start, B],
      fun i n => by simp [put, n]⟩) ⟨.step .start (.name _), rfl, rfl, fun _ _ => rfl, rfl⟩
  have h := h.step (.go 0 B ⟨by simp [e.1], rfl, by simpa [B, stock] using N, fun j _ c => by simp [a j (mem_compl.2 c), joinAt],
    by simp [B, stock, e.2.1]⟩)
  obtain ⟨s, ⟨h, ⟨b, e⟩, o, z, t⟩, a, -⟩ := sweep (A := fun j s => Stocked k (ap j) (s.party j))
    (I := fun s => K.Walk C k E s ∧ (∃ b, s.batches = [⟨stock Γ k, true, false, b⟩]) ∧ (∀ i < k, s.owner (0, i) = some (0, i)) ∧
      (∀ a c, s.errors a c = none) ∧ s.settled = fun _ => none) Cᶜ
    (fun s j hj ⟨h, ⟨b, e⟩, o⟩ q => by
      have q := q.trans (a j hj)
      refine ⟨_, ⟨h.step (.verdict j 0 ⟨stock Γ k, true, false, b⟩ true (by rw [e]; rfl) (mem_compl.1 hj) (by simp [q, joinAt])
        (by simp)), ⟨_, by simp only [e]; rfl⟩, o⟩, ?_, fun i n => by simp [put, n]⟩
      simp only [put, update_self, q]
      exact ⟨rfl, rfl, fun a l => if_pos ⟨rfl, rfl, by simpa [stock] using l⟩, by simp [Local.verdict, newOf, partsOf, stock], rfl, rfl⟩)
    ⟨h, ⟨_, by simp only [e.1]; rfl⟩, fun i l => by
      have : (0, i) ∈ partsOf B.req .kept := by simpa [B, parts_stock] using l
      refine (if_pos this).trans (congrArg (fun n => some (0, n)) ?_)
      rw [parts_stock (by simp)]
      have := List.Nodup.idxOf_getElem (xs := (List.range k).map fun n => ((0, n) : Name))
        (List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2) i (by simpa using l)
      rwa [List.getElem_map, List.getElem_range] at this, e.2.2⟩
  exact ⟨s, ⟨h, fun i => by simp [State.preparers, e, stock], o, by simp [z]⟩, t, fun j c => a j (mem_compl.2 c)⟩

/-- How a run holds the gate: locked to it, marked as spent, or free again. -/
inductive Lock | held | spent | free
def Lock.hold : Lock → ℕ → Hold | .held, n => .locked n | .spent, _ => .gone | .free, _ => .free
def Lock.closed : Lock → Lock | .held => .free | s => s
/-- The state of the gate after a step. -/
def Lock.after (K : Knobs) (s : Lock) : Step → Lock
  | .reveal .first _ 0 | .reveal .early _ 0 => if K.late then s else .spent
  | .low _ 0 => if K.late then .spent else s
  | .release _ | .stop => s.closed
  | _ => s
def goesOn : Step → Bool | .release _ | .stop => false | _ => true
/-- The memory `p` follows `p₀` by one more run. -/
structure Ran (p₀ : Local Γ) (r : Request Γ) (v : List Reply) (live : Bool) (s : Lock) (more : List (Refusal Γ))
    (p : Local Γ) : Prop where
  runs : p.runs = p₀.runs ++ [⟨r, v, live⟩]
  approves : p.approves = p₀.approves
  ready : ∀ a ∉ r.attempts, p.ready a = p₀.ready a
  gate : p.hold .gate (0, 0) = s.hold p₀.runs.length
  refused : p.refused = more ++ p₀.refused
  audits : p.audits = p₀.audits
/-- The attempts that a reply closes for an audit. -/
def refusals (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ) (r : Request Γ) (v : List Reply) (x : Reply) : List (Refusal Γ) :=
  ((List.range r.attempts.length).filter (r.Refuses (E r (v ++ [x]).head?) v x)).map (⟨r, v ++ [x], ·⟩)
variable {p₀ p : Local Γ} {s : Lock} {more : List (Refusal Γ)}
theorem Ran.close (R : Ran p₀ r v true s more p) {n} (e : n = p₀.runs.length) :
    Ran p₀ r v false s.closed more (p.closeRun n ⟨r, v, true⟩) := by
  subst e
  refine ⟨by simp [Local.closeRun, Local.close, R.runs], R.approves, fun a h => ?_, ?_, R.refused, R.audits⟩
  · simp [Local.closeRun, Local.close, h, R.ready a h]
  · cases s <;> simp [Local.closeRun, Local.close, R.gate, Lock.hold, Lock.closed]
theorem Ran.act (R : Ran p₀ (one O m a) v true s more p) (u : List Reply) (t : Step) :
    Ran p₀ (one O m a) u (goesOn t) (s.after K t) more (K.act p p₀.runs.length ⟨one O m a, u, true⟩ t) := by
  have base : Ran p₀ (one O m a) u true s more { p with runs := p.runs.set p₀.runs.length ⟨one O m a, u, true⟩ } :=
    ⟨by simp [R.runs], R.approves, R.ready, R.gate, R.refused, R.audits⟩
  have mark (c b g) (h : c = .first ∨ c = .early) : Ran p₀ (one O m a) u true (if g = 0 then .spent else s) more
      (p.act p₀.runs.length ⟨one O m a, u, true⟩ (.reveal c b g)) := by
    rcases h with rfl | rfl <;> refine ⟨base.runs, R.approves, R.ready, ?_, R.refused, R.audits⟩ <;>
      rcases g with _ | g <;> simp [Local.act, one, Lock.hold, R.gate]
  cases t with
  | shift side =>
    simp only [Knobs.act, Local.act]
    split <;> try contradiction
    · refine ⟨base.runs, R.approves, fun b h => ?_, ?_, R.refused, R.audits⟩
      · simp only [Local.close, List.mem_filter, h, false_and, if_false]; exact R.ready b h
      · cases s <;> simp [Local.close, R.gate, Lock.hold, Lock.after]
    · exact base
  | reveal c b g =>
    have m₁ := mark .first b g (.inl rfl); have m₂ := mark .early b g (.inr rfl)
    cases h : K.late <;> cases c <;> rcases g with _ | g <;> simp only [Knobs.act, Lock.after, h] <;>
      first | exact base | exact m₁ | exact m₂
  | low b g =>
    have m₁ := mark .first b g (.inl rfl)
    cases h : K.late <;> rcases g with _ | g <;> simp only [Knobs.act, Lock.after, h] <;> first | exact base | exact m₁
  | release b => exact base.close rfl
  | stop => exact base.close rfl
  | _ => exact base
theorem Ran.sent {s'} (R : Ran p₀ r v s' s more (st.party i)) {u} (h : u <+: v) : HasSent st i r u :=
  ⟨⟨r, v, s'⟩, by simp [R.runs], rfl, h⟩
end Drive
end ExactSeeds.Robust.Witness
