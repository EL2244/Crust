import ExactSeeds.Robust.Proof.StepPlainHost
/-! The invariant after a step outside runs, from what the step changes in memory, in the table and in the ideal engine. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {y : X.Party} {st st' : X.St} {L : X.BoxLog} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}

variable (X) in
/-- The ideal engine keeps its state or takes a step. -/
def Moves (st st' : X.St) : Prop := st' = st ∨ Next X.C X.cap (hintOf X.H X.pk) X.topOf st st'
theorem Moves.keeps (h : Moves X st st') : Keeps st st' := h.elim (fun e => e ▸ keeps_refl st) (·.keeps)
/-- A step that keeps the values of batches that went on keeps the true values of Top. -/
theorem Moves.reach (h : Moves X st st') (o : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st) (f : Filled st)
    (values : ∀ n, Going st n.1 → Stays st.values st'.values n) : Reach X.C X.cap (hintOf X.H X.pk) X.topOf st' := by
  rcases h with rfl | n
  · exact o
  · refine o.step n fun a e => ?_
    obtain ⟨q, e⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨j, r, -, k, -, l, -⟩ := o.settles.source e
    exact congrArg (fun v => tops (X.A.app (modq v))) (nonce_same o f values k l)
theorem filled_same (f : Filled st) (k : Keeps st st') (v : st'.values = st.values) (g : ∀ b, Going st' b → Going st b) :
    Filled st' where
  parts n r a b := by
    obtain ⟨B, e, d⟩ := g _ a
    have := k.req (reqOf_eq e)
    rw [b] at this; cases this
    rw [v]; exact f.parts n _ ⟨B, e, d⟩ (reqOf_eq e)
  hot n P j a := v ▸ f.hot n P j (g _ a)

/-- What a step outside runs does to tasks and refused attempts. -/
structure Quiet (m m' : X.Mem) (st st' : X.St) : Prop where
  runs : ∀ i, Shrinks (m.tasks false i) (m'.tasks false i) (st.party i).runs (st'.party i).runs
  audits : ∀ i (n : ℕ) u, (m'.tasks true i)[n]? = some (some u) → (m.tasks true i)[n]? = some (some u)
  ended : ∀ j, ∀ z ∈ m'.ended j, z ∈ m.ended j
theorem Quiet.same (t : m'.tasks = m.tasks) (e : m'.ended = m.ended) (r : ∀ i, (st'.party i).runs = (st.party i).runs) : Quiet m m' st st' :=
  ⟨fun i => by rw [t, r]; exact .refl _ _, fun _ _ _ => t ▸ id, fun _ _ => e ▸ id⟩

theorem inv_step (h : Inv μ none ((m, y), L, T) ((m, x), (st, W), T)) (next : Moves X st st')
    (values : ∀ n, Going st n.1 → Stays st.values st'.values n) (errors : st'.errors = st.errors) (filled : Filled st')
    (quiet : Quiet m m' st st') (later : Later m T m' T') (books : Books m' st')
    (masks : ∀ b (n : X.G.Tag), m.digest b = some n.1 →
      m.streams.mask n = m'.streams.mask n ∧ ∀ i, m.streams.blind (n, i) = m'.streams.blind (n, i))
    (words : ∀ b, m.passed b → (m.streams.word = m'.streams.word ∧ m.streams.tally = m'.streams.tally) ∧
      ∀ c w, Shares.Wire.batch c w = none ∨ Shares.Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (safe : X.Safe m' T' (X.vals μ m' st')) (a b) :
    Inv μ none ((m', ({ st' with errors := a, seen := b }, y.1.2), y.2), L, T') ((m', x), (st', W), T') := by
  have o := h.order
  have t := h.tied
  have c : Mute (pub ((m, y), L, T) ((m, x), (st, W), T))
      (pub ((m', ({ st' with errors := a, seen := b }, y.1.2), y.2), L, T') ((m', x), (st', W), T')) :=
    ⟨later, next.keeps, next.reach o.reach t.filled values, books, rfl, rfl⟩
  exact ⟨rfl, rfl, o.calm c quiet.runs quiet.audits quiet.ended,
    t.move o c ⟨values, errors, masks, words⟩ rfl (fun j _ _ _ => (quiet.runs j).hasSent) rfl filled safe⟩

/-- A step that keeps the table, the digests, the known streams and the values. -/
theorem inv_mild (h : Inv μ none ((m, y), L, T) ((m, x), (st, W), T)) (next : Moves X st st') (values : st'.values = st.values)
    (errors : st'.errors = st.errors) (quiet : Quiet m m' st st') (later : Later m T m' T) (books : Books m' st')
    (digest : m'.digest = m.digest) (known : m'.known = m.known)
    (named : ∀ b, m.passed b → ∀ c w, Shares.Wire.batch c w = none ∨ Shares.Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (safe : X.Safe m' T (X.vals μ m' st')) (a b) :
    Inv μ none ((m', ({ st' with errors := a, seen := b }, y.1.2), y.2), L, T) ((m', x), (st', W), T) := by
  have e : m'.streams = m.streams := by rw [Mem.streams, known]; rfl
  exact inv_step h next (fun n _ => values ▸ .refl _ n) errors
    (filled_same h.tied.filled next.keeps values fun b k => (h.order.going b).1 (digest ▸ (books.going b).2 k)) quiet later books
    (fun _ _ _ => e ▸ ⟨rfl, fun _ => rfl⟩) (fun b k => ⟨e ▸ ⟨rfl, rfl⟩, named b k⟩) safe a b

/-- A step that leaves the ideal engine, the tasks and the refused attempts alone. -/
theorem inv_aside (h : Inv μ none ((m, y), L, T) ((m, x), (st, W), T)) (later : Later m T m' T') (books : Books m' st)
    (tasks : m'.tasks = m.tasks) (ended : m'.ended = m.ended)
    (masks : ∀ b (n : X.G.Tag), m.digest b = some n.1 →
      m.streams.mask n = m'.streams.mask n ∧ ∀ i, m.streams.blind (n, i) = m'.streams.blind (n, i))
    (words : ∀ b, m.passed b → (m.streams.word = m'.streams.word ∧ m.streams.tally = m'.streams.tally) ∧
      ∀ c w, Shares.Wire.batch c w = none ∨ Shares.Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (safe : X.Safe m' T' (X.vals μ m' y.1.1)) : Inv μ none ((m', y), L, T') ((m', x), (st, W), T') := by
  obtain ⟨⟨st₀, tl⟩, d⟩ := y
  obtain ⟨a, b, rfl⟩ : ∃ a b, st₀ = { st with errors := a, seen := b } := ⟨_, _, h.tied.same⟩
  exact inv_step h (.inl rfl) (fun _ _ => .refl _ _) rfl h.tied.filled (.same tasks ended fun _ => rfl) later books masks words safe a b
end ExactSeeds.Robust.Proof.Outer
