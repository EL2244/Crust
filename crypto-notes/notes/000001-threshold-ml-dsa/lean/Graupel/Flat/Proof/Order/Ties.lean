import Graupel.Flat.Proof.Order.Rules
/-! # Flat Graupel: what the record says of an honest party's runs and batches -/
noncomputable section
namespace Graupel.Flat.Order
open Classical Finset Function Common
variable {E : Evaluator} (V : Scene E) (s : Record E) (i : Party)

def Scene.tid (t : Task) : Digest := V.F.hash (.task (sharing V.F V.T V.N V.table) t)
/-- The record shows the lot or the phases that the run reads. n is the number of the run. -/
def TieRun (n : ℕ) : Run E → Prop
  | .idle | .bound _ => True
  | .coinCommitted t _ tid _ c => s.lot n = .sealed i t c ∧ tid = V.tid t ∧ n < s.next
  | .coinOpened t _ tid _ L => s.lot n = .shown i t L ∧ tid = V.tid t ∧ n < s.next
  | .opened rid I μ view kept => (∃ v, s.Has V.F (.request v I μ) view) ∧
      ∀ a x, kept a = some x → x.1.1.name = (rid, a) ∧ s.phase i (rid, a) = .opened x.1.1 view μ x.2
  | .told rid I μ view live => ∀ a x, live a = some x → x.1.1.name = (rid, a) ∧
      ∃ first v, s.phase i (rid, a) = .told x.1.1 first view μ x.2.1 x.2.2 ∧ s.Has V.F (.request v I μ) first
/-- The record shows the phases of the attempts that the batch keeps. -/
def TieBatch (rid : Digest) : Option (Batch E) → Prop
  | none => ∀ a, s.phase i (rid, a) = .new
  | some (.sent _ kept) => ∀ a x, kept a = some x → x.1.name = (rid, a) ∧ s.phase i (rid, a) = .fixed x.1
  | some (.ready t view kept) => ∃ W, s.Has V.F (.sums rid t W) view ∧
      ∀ a x, kept a = some x → x.1.1.name = (rid, a) ∧ s.phase i (rid, a) = .fixed x.1.1 ∧ W a = x.2
  | some .dropped => True
/-- The run reads its lot. -/
def Draws : Run E → Prop | .coinCommitted .. | .coinOpened .. => True | _ => False
/-- The run reads the phase of the attempt. -/
def Holds : Run E → Name → Prop
  | .opened rid _ _ _ kept, τ => τ.1 = rid ∧ (kept τ.2).isSome
  | .told rid _ _ _ live, τ => τ.1 = rid ∧ (live τ.2).isSome
  | _, _ => False
/-- No signing run has taken the attempt. -/
def Early : Phase E → Prop | .new | .fixed _ => True | _ => False
def Starts : Input → Prop | .start _ | .sign .. => True | _ => False
variable {V s i} {s' : Record E} {n : ℕ} {ρ : Run E} {rid : Digest} {τ : Name}
theorem TieRun.keep (h : TieRun V s i n ρ) (g : Grows s s') (next : s.next ≤ s'.next) (lot : Draws ρ → s'.lot n = s.lot n)
    (phase : ∀ τ, Holds ρ τ → s'.phase i τ = s.phase i τ) : TieRun V s' i n ρ := by
  cases ρ with
  | idle | bound => trivial
  | coinCommitted | coinOpened => exact ⟨(lot trivial).trans h.1, h.2.1, h.2.2.trans_le next⟩
  | opened rid I μ view kept =>
    exact ⟨h.1.imp fun _ => g.has, fun a x e => ⟨(h.2 a x e).1, (phase (rid, a) ⟨rfl, by simp [e]⟩).trans (h.2 a x e).2⟩⟩
  | told rid I μ view live =>
    refine fun a x e => ⟨(h a x e).1, ?_⟩
    obtain ⟨first, v, u, w⟩ := (h a x e).2
    exact ⟨first, v, (phase (rid, a) ⟨rfl, by simp [e]⟩).trans u, g.has w⟩
theorem TieRun.lt (h : TieRun V s i n ρ) (u : Draws ρ) : n < s.next := by
  cases ρ with
  | coinCommitted | coinOpened => exact h.2.2
  | _ => exact u.elim
theorem TieRun.late (h : TieRun V s i n ρ) (u : Holds ρ τ) : ¬ Early (s.phase i τ) := by
  obtain ⟨rid', a⟩ := τ
  cases ρ with
  | opened rid I μ view kept =>
    obtain ⟨rfl, u⟩ := u; obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 u
    rw [(h.2 a x e).2]; exact id
  | told rid I μ view live =>
    obtain ⟨rfl, u⟩ := u; obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 u
    obtain ⟨_, _, w, -⟩ := (h a x e).2
    rw [w]; exact id
  | _ => exact u.elim
theorem TieRun.number {m : ℕ} (h : TieRun V s i n ρ) (u : Draws ρ → m = n) : TieRun V s i m ρ := by
  cases ρ with
  | coinCommitted | coinOpened => exact u trivial ▸ h
  | _ => exact h
theorem TieBatch.keep {b : Option (Batch E)} (h : TieBatch V s i rid b) (g : Grows s s')
    (phase : ∀ a, Early (s.phase i (rid, a)) → s'.phase i (rid, a) = s.phase i (rid, a)) : TieBatch V s' i rid b := by
  rcases b with _ | ⟨t, kept⟩ | ⟨t, view, kept⟩ | _
  · exact fun a => (phase a (by rw [h a]; trivial)).trans (h a)
  · exact fun a x e => ⟨(h a x e).1, (phase a (by rw [(h a x e).2]; trivial)).trans (h a x e).2⟩
  · obtain ⟨W, u, v⟩ := h
    exact ⟨W, g.has u, fun a x e => ⟨(v a x e).1, (phase a (by rw [(v a x e).2.1]; trivial)).trans (v a x e).2.1, (v a x e).2.2⟩⟩
  · trivial

variable (V) (st : State E) (r n : ℕ) (x : Input) (s)
/-- What holds before a step of run r with the number n. -/
structure Pre : Prop where
  T : st.secrets.T = V.T
  table : st.secrets.table = V.table
  handle : st.secrets.handle = sharing V.F V.T V.N V.table
  honest : st.secrets.id ∉ V.C
  run : TieRun V s st.secrets.id n (st.run r)
  batch : ∀ rid, TieBatch V s st.secrets.id rid (st.batch rid)
  start : ∀ t, x = .start t → s.next ≤ n ∧ n + t.extra < 2 ^ 64
  room : ∀ o, x = .coinOpeners o → #s.named + 56 ≤ 2 ^ 60
/-- What holds after it. -/
structure Post (y : Output × State E) (s' : Record E) : Prop where
  secrets : y.2.secrets = st.secrets
  others : ∀ r' ≠ r, y.2.run r' = st.run r'
  idle : st.run r = .idle → y.2.run r = .idle ∨ Starts x
  grows : Grows s s'
  next : s'.next = s.next ∨ ∃ t, x = .start t ∧ s'.next = n + t.extra + 1
  lot : ∀ m, s'.lot m = s.lot m ∨ m = n ∧ (Draws (st.run r) ∨ s.next ≤ n)
  phase : ∀ k τ, s'.phase k τ = s.phase k τ ∨
    k = st.secrets.id ∧ (Holds (st.run r) τ ∨ Early (s.phase st.secrets.id τ))
  draws : Draws (y.2.run r) → Draws (st.run r) ∨ s.next ≤ n
  holds : ∀ τ, Holds (y.2.run r) τ → Holds (st.run r) τ ∨ Early (s.phase st.secrets.id τ)
  run : TieRun V s' st.secrets.id n (y.2.run r)
  batch : ∀ rid, TieBatch V s' st.secrets.id rid (y.2.batch rid)
  named : ∀ τ ∈ s'.named, τ ∈ s.named ∨ ∃ v, y.1 = .bodies τ.1 v ∧ (v τ.2).isSome
variable {V s st r n x} {o : Output} {m : Option ℕ} {D : Name → Prop} (h : Pre V s st r n x)
include h
theorem Pre.same : Post V s st r n x (o, st) s :=
  ⟨rfl, fun _ _ => rfl, .inl, .refl s, .inl rfl, fun _ => .inl rfl, fun _ _ => .inl rfl, .inl, fun _ => .inl, h.run, h.batch,
    fun _ => .inl⟩
/-- A step that changes the phases of attempts of one batch. -/
theorem Pre.shift {B : Digest → Option (Batch E)} (u : Shift st.secrets.id m D s s')
    (lot : ∀ k, m = some k → k = n ∧ Draws (st.run r))
    (named : m.isSome → ∀ τ, D τ → ∃ v, o = .bodies τ.1 v ∧ (v τ.2).isSome)
    (mine : ∀ τ, D τ → τ.1 = rid ∧ (Holds (st.run r) τ ∨ Early (s.phase st.secrets.id τ)))
    (idle : st.run r = .idle → ρ = .idle ∨ Starts x) (draws : Draws ρ → Draws (st.run r)) (holds : ∀ τ, Holds ρ τ → D τ)
    (run : TieRun V s' st.secrets.id n ρ) (rest : ∀ d ≠ rid, B d = st.batch d) (batch : TieBatch V s' st.secrets.id rid (B rid)) :
    Post V s st r n x (o, { st.put r ρ with batch := B }) s' := by
  have e : (st.put r ρ).run r = ρ := update_self ..
  refine ⟨rfl, fun r' ne => update_of_ne ne .., fun v => e.symm ▸ idle v, u.1, .inl u.next, fun k => ?_, fun k τ => ?_,
    fun v => .inl (draws (e ▸ v)), fun τ v => (mine τ (holds τ (e ▸ v))).2, e.symm ▸ run, fun d => ?_,
    fun τ v => (u.named τ v).imp_right fun w => named w.1 τ w.2⟩
  · by_cases c : m = some k
    · exact .inr ⟨(lot k c).1, .inl (lot k c).2⟩
    · exact .inl (u.lot k c)
  · by_cases c : k = st.secrets.id ∧ D τ
    · exact .inr ⟨c.1, (mine τ c.2).2⟩
    · exact .inl (u.phase k τ c)
  · by_cases c : d = rid
    · exact c ▸ batch
    · have v := (h.batch d).keep u.1 fun a _ => u.phase _ _ fun w => c (mine _ w.2).1
      rwa [← rest d c] at v
theorem Pre.store {b : Batch E} (u : Shift st.secrets.id m D s s') (lot : ∀ k, m = some k → k = n ∧ Draws (st.run r))
    (named : m.isSome → ∀ τ, D τ → ∃ v, o = .bodies τ.1 v ∧ (v τ.2).isSome)
    (mine : ∀ τ, D τ → τ.1 = rid ∧ (Holds (st.run r) τ ∨ Early (s.phase st.secrets.id τ)))
    (idle : st.run r = .idle → ρ = .idle ∨ Starts x) (draws : Draws ρ → Draws (st.run r)) (holds : ∀ τ, Holds ρ τ → D τ)
    (run : TieRun V s' st.secrets.id n ρ) (batch : TieBatch V s' st.secrets.id rid (some b)) :
    Post V s st r n x (o, (st.put r ρ).store rid b) s' :=
  h.shift u lot named mine idle draws holds run (fun _ ne => update_of_ne ne ..) (by rwa [update_self])
/-- A step that changes only phases that its run reads. -/
theorem Pre.put (u : Shift st.secrets.id none D s s') (mine : ∀ τ, D τ → τ.1 = rid ∧ Holds (st.run r) τ)
    (idle : st.run r = .idle → ρ = .idle) (draws : ¬ Draws ρ) (holds : ∀ τ, Holds ρ τ → D τ)
    (run : TieRun V s' st.secrets.id n ρ) : Post V s st r n x (o, st.put r ρ) s' :=
  h.shift (B := st.batch) u nofun nofun (fun τ v => (mine τ v).imp_right .inl) (fun v => .inl (idle v)) (fun v => (draws v).elim)
    holds run (fun _ _ => rfl) ((h.batch rid).keep u.1 fun _ v => u.phase _ _ fun w => h.run.late (mine _ w.2).2 v)
theorem Pre.stop (u : Still s s') : Post V s st r n x (o, st.put r .idle) s' :=
  h.put (D := fun _ => False) (rid := 0) u.shift nofun (fun _ => rfl) id (fun _ => id) trivial
theorem Pre.drop : Post V s st r n x (o, (st.put r .idle).store rid .dropped) s :=
  h.store (m := none) (D := fun _ => False) (Still.refl s).shift nofun nofun nofun (fun _ => .inl rfl) False.elim (fun _ => id)
    trivial trivial
end Graupel.Flat.Order
