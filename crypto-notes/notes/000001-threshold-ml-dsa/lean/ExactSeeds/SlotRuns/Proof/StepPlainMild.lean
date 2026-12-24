import ExactSeeds.SlotRuns.Proof.StepPlainTied
import ExactSeeds.SlotRuns.Proof.StepPlainHost
/-! The invariant after a step outside runs, from what the step changes in memory, in the table and in the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (hintOf Has Keeps Reach Next Going Passed reqOf)
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st₀ st st' : X.St} {L : BoxLog X.G} {T T' : X.Tb} {x : X.G.Log}
  {W : VaultLog X.G}

variable (X) in
/-- The ideal engine keeps its state or takes a step. -/
def Moves (st st' : X.St) : Prop := st' = st ∨ Next X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st st'
theorem Moves.keeps (h : Moves X st st') : Keeps st st' := h.elim (fun e => e ▸ keeps_refl st) (·.keeps)
theorem agree_refl (h : Held X.ρ) (y : Name) : Agree h h y := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem filled_same (f : Filled st) (k : Keeps st st') (v : st'.values = st.values) (g : ∀ b, Going st' b → Going st b) :
    Filled st' where
  parts y r a b := by
    obtain ⟨B, e, d⟩ := g _ a
    have := k.req (ExactSeeds.Proof.reqOf_eq e)
    rw [b] at this; cases this
    rw [v]; exact f.parts y _ ⟨B, e, d⟩ (ExactSeeds.Proof.reqOf_eq e)
  hot y P j a := v ▸ f.hot y P j (g _ a)

theorem inv_step (h : Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T)) (next : Moves X st st')
    (values : ∀ y, Going st y.1 → Agree st.values st'.values y) (errors : st'.errors = st.errors) (filled : Filled st')
    (tokens : ∀ i, ∀ t ∈ (st'.party i).tokens, t ∈ (st.party i).tokens)
    (runs : ∀ i, Shuts (m.runs i) (m'.runs i) (st.party i).runs (st'.party i).runs)
    (table : ∀ z y, T z = some y → T' z = some y) (digest : ∀ b g, m.digest b = some g → m'.digest b = some g)
    (tidy : X.Tidy m' T')
    (masks : ∀ b (y : X.G.Tag), m.digest b = some y.1 → m.streams.mask y = m'.streams.mask y ∧ m.streams.blind y = m'.streams.blind y)
    (pads : ∀ b, m.passed b → (m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict ∧ m.streams.cover = m'.streams.cover) ∧
      ∀ c w, Wire.batch c w = none ∨ Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (reqs : m'.reqs = st'.batches.map (·.req)) (going : ∀ b, m'.digest b ≠ none ↔ Going st' b)
    (passed : ∀ b, m'.passed b ↔ Passed st' b) (known : m'.known = none → (∀ g, m'.offers g = none) ∧ ∀ b, ¬ Going st' b)
    (safe : X.Safe m' T' (X.vals μ m' st')) (a b) :
    Inv μ none ((m', { st' with errors := a, seen := b }), L, T') ((m', x), (st', W), T') := by
  have o := h.order
  have t := h.tied
  have c : Calm (pub ((m, st₀), L, T) ((m, x), (st, W), T))
      (pub ((m', { st' with errors := a, seen := b }), L, T') ((m', x), (st', W), T')) :=
    ⟨rfl, rfl, table, digest, fun c e => by
      obtain ⟨B, e, -⟩ := (o.going c).1 e
      obtain ⟨B', e', k, -⟩ := next.keeps.batch e
      have : m.reqs = st.batches.map (·.req) := o.reqs
      show m'.reqs[c]? = m.reqs[c]?
      rw [reqs, this, List.getElem?_map, List.getElem?_map, e', show st.batches[c]? = some B from e]
      exact congrArg some k, tidy, next.keeps, runs, tokens⟩
  have reach : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st' := by
    rcases next with rfl | n
    · exact o.reach
    · refine o.reach.step n fun y e => ?_
      obtain ⟨q, e⟩ := Option.ne_none_iff_exists'.1 e
      obtain ⟨j, r, -, k, -, l, -⟩ := (o.reach.settles X.fits.profile).source e
      exact congrArg (fun v => tops (X.A.app (modq v))) (nonce_same o.reach t.filled values k l)
  exact ⟨rfl, rfl, c.order o reach reqs going passed known,
    c.tied ⟨values, errors, masks, pads⟩ t o (fun _ _ => id) (fun _ _ => id) rfl filled safe⟩

variable (X) in
/-- A step of the ideal engine that lets no batch go on and draws no value. -/
structure Mild (st st' : X.St) : Prop where
  next : Moves X st st'
  values : st'.values = st.values
  errors : st'.errors = st.errors
  tokens : ∀ i, ∀ t ∈ (st'.party i).tokens, t ∈ (st.party i).tokens
  going : ∀ b, Going st' b ↔ Going st b
theorem Mild.refl (st : X.St) : Mild X st st := ⟨.inl rfl, rfl, rfl, fun _ _ => id, fun _ => .rfl⟩
/-- A step that keeps the table, the digests and the known streams. -/
theorem inv_mild (h : Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T)) (M : Mild X st st')
    (runs : ∀ i, Shuts (m.runs i) (m'.runs i) (st.party i).runs (st'.party i).runs) (digest : m'.digest = m.digest)
    (known : m'.known = m.known) (offers : ∀ g y, m'.offers g = some y → m.offers g = some y)
    (named : ∀ b, m.passed b → ∀ c w, Wire.batch c w = none ∨ Wire.batch c w = some b → ∀ l, m.named l c w = m'.named l c w)
    (reqs : m'.reqs = st'.batches.map (·.req)) (passed : ∀ b, m'.passed b ↔ Passed st' b)
    (safe : X.Safe m' T (X.vals μ m' st')) (a b) :
    Inv μ none ((m', { st' with errors := a, seen := b }), L, T) ((m', x), (st', W), T) := by
  have o := h.order
  have e : m'.streams = m.streams := by rw [Mem.streams, known]; rfl
  refine inv_step h M.next (fun y _ => M.values ▸ agree_refl _ y) M.errors
    (filled_same h.tied.filled M.next.keeps M.values fun b => (M.going b).1) M.tokens runs (fun _ _ => id)
    (fun _ _ k => digest ▸ k) ⟨o.tidy.calls, digest ▸ o.tidy.batches, fun b g y k l => ?_⟩ (fun _ _ _ => e ▸ ⟨rfl, rfl⟩)
    (fun b k => ⟨e ▸ ⟨rfl, rfl, rfl⟩, named b k⟩) reqs (fun b => ?_) passed (fun k => ?_) safe a b
  · exact o.tidy.offers b g y (digest ▸ k) (offers g y l)
  · rw [digest, M.going]; exact o.going b
  · obtain ⟨k, l⟩ := o.known (known ▸ k)
    exact ⟨fun g => Option.eq_none_iff_forall_ne_some.2 fun y q => by
        have : m.offers g = none := k g
        simp [offers g y q] at this,
      fun b q => l b ((M.going b).1 q)⟩

/-- The claim on one ask, with both games unfolded. -/
def Good (μ : X.G.Streams) (z : X.In) (s : X.LeftSt) (r : (In.Ans X z × X.Mem × X.St) × BoxLog X.G × X.Tb)
    (r' : (In.Ans X z × X.Mem × X.G.Log) × (X.St × VaultLog X.G) × X.Tb) : Prop :=
  X.Breaks μ z s (r.1.1, r.1.2, r.2) ∨ (r.1.1 = r'.1.1 ∧ Inv μ none (r.1.2, r.2) (r'.1.2, r'.2))
theorem stepAt_of {z : X.In} (h : ∀ m st₀ L T x st W, Inv μ none ((m, st₀), L, T) ((m, x), (st, W), T) →
    Coupled (Good μ z ((m, st₀), L, T)) 1 0 (lawWith (leftHost X) (X.leftFront μ z (m, st₀)) (L, T))
      (lawWith (rightHost X μ) (X.rightFront z (m, x)) ((st, W), T))) : StepAt X μ z := by
  rintro ⟨⟨m, st₀⟩, L, T⟩ ⟨⟨m', x⟩, ⟨st, W⟩, T'⟩ i
  obtain rfl : m' = m := i.mem
  obtain rfl : T' = T := i.table
  exact Coupled.map (h _ _ _ _ _ _ _ i)
/-- Both games end the ask with one answer. -/
theorem good_pure {z : X.In} {s : X.LeftSt} {r : In.Ans X z} {st₁ : X.St}
    (h : ¬ X.Break s.1.1 s.2.2 (X.drew z r) m' T' (X.vals μ m' st₁) → Inv μ none ((m', st₁), L, T') ((m', x), (st', W), T')) :
    Coupled (Good μ z s) 1 0 (PMF.pure ((r, m', st₁), L, T')) (PMF.pure ((r, m', x), (st', W), T')) :=
  Coupled.pure ((Classical.em _).imp id fun n => ⟨rfl, h n⟩)
theorem safe_of {d V} (h : ¬ X.Break m T d m' T' V) : X.Safe m' T' V := not_not.1 fun n => h (.inr (.inr n))

/-! ## Lists of batches -/

theorem set_iff {α : Type} {l : List α} {b : ℕ} {B B' : α} (h : l[b]? = some B) (P : α → Prop) (c : ℕ) :
    (∃ D, (l.set b B')[c]? = some D ∧ P D) ↔ if c = b then P B' else ∃ D, l[c]? = some D ∧ P D := by
  split_ifs with e
  · subst e; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1]; simp
  · rw [List.getElem?_set_ne (Ne.symm e)]
theorem set_same {α : Type} {l : List α} {b : ℕ} {B B' : α} (h : l[b]? = some B) (P : α → Prop) (e : P B' ↔ P B) (c : ℕ) :
    (∃ D, (l.set b B')[c]? = some D ∧ P D) ↔ ∃ D, l[c]? = some D ∧ P D := by
  rw [set_iff h]; split_ifs with k
  · subst k; simp [h, e]
  · rfl
theorem map_set_same {α β : Type} {l : List α} {b : ℕ} {B B' : α} (h : l[b]? = some B) (f : α → β) (e : f B' = f B) :
    (l.set b B').map f = l.map f := List.ext_getElem? fun c => by
  by_cases k : b = c
  · subst k; rw [List.getElem?_map, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, List.getElem?_map, h]
    exact congrArg some e
  · rw [List.getElem?_map, List.getElem?_set_ne k, List.getElem?_map]
theorem append_iff {α : Type} {l : List α} {B : α} (P : α → Prop) (e : ¬ P B) (c : ℕ) :
    (∃ D, (l ++ [B])[c]? = some D ∧ P D) ↔ ∃ D, l[c]? = some D ∧ P D := by
  rw [List.getElem?_append]; split_ifs with k
  · rfl
  · refine ⟨fun ⟨D, a, b⟩ => ?_, fun ⟨D, a, _⟩ => (k (List.getElem?_eq_some_iff.1 a).1).elim⟩
    obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? a)
    exact (e b).elim
end ExactSeeds.SlotRuns.Proof.Outer
