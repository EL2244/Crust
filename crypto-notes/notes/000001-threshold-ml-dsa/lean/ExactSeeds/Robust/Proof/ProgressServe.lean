import ExactSeeds.Robust.Proof.ProgressRounds
import ExactSeeds.Robust.Proof.ProgressBatch
import ExactSeeds.Robust.Proof.ProgressSure
/-! Progress: each job leaves a report that stands, and reports that stand are fair. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {m m' : Y.X.Mem} {w w' : Desk Y} {y : Y.G.Report}

theorem Stands.later {r : Request Y.Γ} {b n : ℕ} {bl : Y.G.Blame} {z : Fate} (h : Stands r (b, 0) bl w z) (l : Later n w w') (lt : b < n)
    (p : w.st.values.parts (b, 0) = ((b, 0), (b, 0))) : Stands r (b, 0) bl w' z := by
  have nonce : w'.st.values.nonce (b, 0) = w.st.values.nonce (b, 0) := by
    obtain ⟨e₁, e₂, e₃⟩ := l.values (b, 0) lt
    simp only [Held.nonce, e₃, p, e₁, e₂]
  have given {σ} (h : Given r (b, 0) w σ) : Given r (b, 0) w' σ := let ⟨w1, σ', e, h, k⟩ := h; ⟨w1, σ', nonce ▸ e, l.given h, k⟩
  have spoilt (h : Spoilt w) : Spoilt w' := let ⟨q, h, k⟩ := h; ⟨q, l.given h, k⟩
  cases z
  exacts [⟨h.1, given h.2⟩, ⟨h.1, given h.2.1, h.2.2.imp_right spoilt⟩, l.passed h, h, spoilt h]
theorem Filed.later (h : Filed m w y) (l : Later m.reqs.length w w') (k : m.reqs.length ≤ m'.reqs.length) : Filed m' w' y := by
  obtain ⟨b, lt, e, p⟩ := h.attempts
  have name : y.req.name 0 = (b, 0) := by rw [Request.name, e]; rfl
  exact ⟨h.blame, l.started h.started, ⟨b, lt.trans_le k, e, (l.values _ lt).2.2.trans p⟩, name ▸ (name ▸ h.fate).later l lt p⟩

/-- Offers add to both lists of the trace alike. -/
theorem Runs.asked {α : Type} {P : Chair Y α} {a : α} (h : Runs P w a w') :
    ∃ k, w'.L.asked = w.L.asked ++ k ∧ w'.L.drawn.length = w.L.drawn.length + k.length := by
  induction P generalizing w with
  | ret => exact ⟨[], by rw [h.2]; simp⟩
  | draw _ _ ih => exact let ⟨x, h⟩ := h; ih x h
  | ask q _ ih =>
    obtain ⟨y, w₁, s, h⟩ := h
    obtain ⟨k, e, e'⟩ := ih y h
    rcases q with ((_ | _) | q) | _
    · exact s.elim
    · exact s.2 ▸ ⟨k, e, e'⟩
    · rw [e, e', s.2.1]
      unfold Trace.note
      split
      any_goals exact ⟨k, rfl, rfl⟩
      exact ⟨_, List.append_assoc .., by simp; omega⟩
    · exact (show w₁ = w from s) ▸ ⟨k, e, e'⟩
/-- The job has added two batches and two offers. -/
structure Added (x : Y.G.Job Y.ρ) (m m' : Y.X.Mem) (w w' : Desk Y) : Prop where
  asked : w'.L.asked = w.L.asked ++ [(m.reqs.length, x.msg), (m.reqs.length + 1, x.msg)]
  reqs : m'.reqs = m.reqs ++ [⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩, ⟨x.O, none, 0, 0, 1, []⟩]
  digest : ∀ b, (w.m.digest b ≠ none ∨ b = m.reqs.length) → w'.m.digest b ≠ none
theorem serve_spec {x : Y.G.Job Y.ρ} (p : Proper x) (R : Rest m w) (cap : w.st.count < Y.cap)
    (run : Runs (serve Y.H Y.E Y.X.pk m x) (w.planned (planOf Y.known Y.key x)) (y, m') w') :
    Rest m' w' ∧ w'.st.count ≤ w.st.count + 1 ∧ Later m.reqs.length w w' ∧ Added x m m' w w' ∧ Filed m' w' y ∧
      y.req.O = x.O ∧ y.req.msg = x.msg ∧ y.req.attempts = [(m.reqs.length, 0)] := by
  let J := turnOf m.reqs.length x p
  unfold serve at run
  obtain ⟨_, w₁, r₁, run1⟩ := runs_bind.1 run
  obtain ⟨m₁, w₂, r₂, run2⟩ := runs_bind.1 run1
  obtain ⟨m₂, w₃, r₃, run3⟩ := runs_bind.1 run2
  obtain ⟨ready, count, later, parts, asked, reqs, digest⟩ := ready p R cap r₁ r₂ r₃
  obtain ⟨k, grow, grow'⟩ := run3.asked
  obtain ⟨o, w₄, r₄, run4⟩ := runs_bind.1 run3
  obtain ⟨g, _, r₅, run5⟩ := runs_bind.1 run4
  obtain ⟨e₅, rfl⟩ := runs_hashes.1 r₅
  obtain ⟨A, a₄, started⟩ := start_at (J := J) ready r₄ e₅
  obtain ⟨⟨z, m₃, v⟩, w₆, r₆, run6⟩ := runs_bind.1 run5
  have au : (m₂.first J.r [J.lay] g).au = false := rfl
  obtain ⟨a₆, q₆, R₆, some₆, none₆⟩ := rounds_spec (J := J) A (by rw [au]; exact Nat.lt_add_right _ (Nat.lt_succ_self _)) r₆
  obtain ⟨_, w₇, r₇, run7⟩ := runs_bind.1 run6
  obtain ⟨R₇, a₇, shut⟩ := close_all (v := v) r₇ R₆
  have a := a₄.trans (a₆.trans a₇)
  have len : m₃.reqs = m₂.reqs := q₆.trans (keeps_open false J.r.O).1.1
  have finish {z : Fate} {bl : Y.G.Blame} (a : Apart univ w₃ w') (R' : Rest m' w')
      (len : m'.reqs = m₂.reqs) (st : J.r ∈ w'.L.started) (b : bl.named ∪ bl.late ⊆ Y.X.C) (s : Stands J.r (J.b, 0) bl w' z) :
      Rest m' w' ∧ w'.st.count ≤ w.st.count + 1 ∧ Later m.reqs.length w w' ∧ Added x m m' w w' ∧ Filed m' w' ⟨J.r, z, bl⟩ ∧
        J.r.O = x.O ∧ J.r.msg = x.msg ∧ J.r.attempts = [(m.reqs.length, 0)] := by
    obtain rfl : k = [] := List.length_eq_zero_iff.1 (by rw [a.drawn] at grow'; omega)
    refine ⟨R', a.count ▸ count, later.trans (a.later _) le_rfl, ⟨by rw [grow, asked, List.append_nil], len.trans reqs, fun c e => ?_⟩,
      ⟨b, st, ⟨m.reqs.length, by rw [len, reqs]; simp, rfl, a.values ▸ parts⟩, s⟩, rfl, rfl, rfl⟩
    rw [a.level.2.2.2.2.2.1, ready.base.digest]
    rcases e with e | rfl
    exacts [digest c (R.base.digest ▸ e), (ready.named.2.2.2.1 _ List.mem_cons_self).2]
  have st₇ : J.r ∈ w₇.L.started := (a₆.trans a₇).started started
  rcases z with _ | z
  · have S := shut J (by simpa only [au, Bool.false_eq_true, if_false] using none₆ rfl)
    obtain ⟨o', w₈, r₈, run8⟩ := runs_bind.1 run7
    obtain ⟨g', _, r₉, run9⟩ := runs_bind.1 run8
    obtain ⟨e₉, rfl⟩ := runs_hashes.1 r₉
    obtain ⟨A', a₈⟩ := audit_at S r₈ e₉
    obtain ⟨⟨z, m₄, v'⟩, w₉, r₉, run10⟩ := runs_bind.1 run9
    have au' : (auditing Y.X.t (J.shut v) [] g').au = true := rfl
    obtain ⟨a₉, q₉, R₉, some₉, none₉⟩ := rounds_spec (J := J) A' (by rw [au']; exact Nat.lt_add_right _ (Nat.lt_succ_self _)) r₉
    obtain ⟨e, rfl⟩ := runs_pure.1 run10
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have a' := a.trans (a₈.trans a₉)
    have len' := q₉.trans ((keeps_open true J.r.O).1.1.trans len)
    have st₉ := (a₈.trans a₉).started st₇
    rcases z with _ | z
    · exact finish a' R₉ len' st₉ (by simp) ((if_pos au').mp (none₉ rfl))
    · exact finish a' R₉ len' st₉ (some₉ z rfl).1 (some₉ z rfl).2
  · obtain ⟨e, rfl⟩ := runs_pure.1 run7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact finish a R₇ len st₇ (some₆ z rfl).1 ((some₆ z rfl).2.later (a₇.later (J.b + 1)) (Nat.lt_succ_self _)
      ((a₄.trans a₆).values ▸ parts))

variable {next : List Y.G.Report → Y.G.Job Y.ρ}
/-- The attempt of report number `i` is that of batch `2 i`, whose first offer came after the message. -/
def Placed (i : ℕ) (y : Y.G.Report) (m : Y.X.Mem) (w : Desk Y) : Prop := y.req.attempts = [(2 * i, 0)] ∧ w.m.digest (2 * i) ≠ none ∧
  (∃ q, m.reqs[2 * i]? = some q ∧ q.kept = 1 ∧ q.fresh = 1) ∧ w.L.asked.lookup (2 * i) = some y.req.msg
/-- Each report is on its job and stands. -/
structure Stood (next : List Y.G.Report → Y.G.Job Y.ρ) (l : List Y.G.Report) (m : Y.X.Mem) (w : Desk Y) : Prop where
  len : m.reqs.length = 2 * l.length
  asked : ∀ p ∈ w.L.asked, p.1 < m.reqs.length
  each : ∀ i (p : i < l.length), l[i].req.O = (next (l.take i)).O ∧ l[i].req.msg = (next (l.take i)).msg ∧ Filed m w l[i] ∧ Placed i l[i] m w
theorem serving_spec (p : ∀ l, Proper (next l)) {n s s'} (h : Serving next n s w s' w') (R : Rest s.2 w) (cap : w.st.count + n ≤ Y.cap)
    (g : Stood next s.1 s.2 w) : Rest s'.2 w' ∧ Stood next s'.1 s'.2 w' ∧ s'.1.length = s.1.length + n := by
  induction h with
  | done => exact ⟨R, g, rfl⟩
  | @more n s w y w₁ s' w' run _ ih =>
    obtain ⟨R₁, count, later, added, filed, e₁, e₂, e₃⟩ := serve_spec (y := y.1) (m' := y.2) (p _) R (by omega) run
    have len : y.2.reqs.length = s.2.reqs.length + 2 := by rw [added.reqs]; simp
    obtain ⟨R', g', e⟩ := ih R₁ (by omega) ⟨by simp [len, g.len]; omega, fun q hq => by
      rw [added.asked] at hq
      rcases List.mem_append.1 hq with hq | hq
      · have := g.asked q hq
        dsimp only
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [len], fun i hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi : i < s.1.length + 1) with lt | rfl
      · simp only [List.getElem_append_left lt, List.take_append_of_le_length lt.le]
        obtain ⟨a, b, c, d₁, d₂, ⟨q, d₃, d₄⟩, d₅⟩ := g.each i lt
        refine ⟨a, b, c.later later (by omega), d₁, added.digest _ (.inl d₂), ⟨q, ?_, d₄⟩, ?_⟩
        · rwa [added.reqs, List.getElem?_append_left (List.getElem?_eq_some_iff.1 d₃).1]
        · rw [added.asked, List.lookup_append, d₅]; rfl
      · simp only [List.getElem_concat_length, List.take_left']
        refine ⟨e₁, e₂, filed, ?_⟩
        rw [Placed, ← g.len]
        refine ⟨e₃, added.digest _ (.inr rfl), ⟨_, by rw [added.reqs]; simp; rfl, rfl, rfl⟩, ?_⟩
        rw [added.asked, List.lookup_append, List.lookup_eq_none_iff.2 fun q hq => by simpa using (g.asked q hq).ne', e₂]
        simp⟩
    exact ⟨R', g', by simp at e; omega⟩
/-- A report that stands is fair, if given pairs and audits are sure. -/
theorem Filed.fair (h : Filed m w y) (b : Base m w) (s : w.L.Sure w.st.given w.st.values) (k₁ : size Y.s.1 ≤ 4) (k₂ : size Y.s.2 ≤ 4) :
    y.Fair Y.H Y.a Y.s w.st.given w.st.values := by
  have clean (d : Spoilt w) : False := let ⟨q, hq, n⟩ := d; n ((s.1 q hq).accepts k₁ k₂)
  have given {σ} (d : Given y.req (y.req.name 0) w σ) : ∃ σ', stock Y.X y.req.msg (w.st.values.nonce (y.req.name 0)) = pure (some σ') ∧
      (y.req.msg, σ') ∈ w.st.given ∧ σ.ct = σ'.ct ∧ (Disjoint y.req.O Y.G.corrupt → σ = σ') := by
    obtain ⟨_, σ', e, d, k⟩ := d
    exact ⟨σ', e ▸ (e ▸ s.1 _ d : Stocked Y.X (_, assemble ..)).own, d, by rw [e, assemble], k⟩
  refine ⟨h.blame, ?_⟩
  have f := h.fate
  generalize y.fate = z at f
  cases z
  · exact ⟨f.1, given f.2⟩
  · exact ⟨⟨f.1, given f.2.1⟩, f.2.2.resolve_right clean⟩
  · obtain ⟨r, hr, a, t⟩ := s.2 _ f
    obtain ⟨n, -, e, -⟩ := h.attempts
    obtain rfl := (b.started r hr _ a).2 _ h.started (by rw [Request.name, e]; exact List.mem_cons_self)
    exact t
  · exact f
  · exact clean f
end ExactSeeds.Robust.Proof.Progress
