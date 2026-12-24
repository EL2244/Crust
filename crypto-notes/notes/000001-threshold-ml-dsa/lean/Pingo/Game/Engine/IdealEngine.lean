import Pingo.Game.Engine.IdealSteps
/-! Replies to rounds and to Verdict on both sides of the link from the ideal world. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
open Pingo.Engine.Proof (Both host eager set_ne set_self passed_set begun judge poolOf)
variable {φ : Fixed κ C} {s : Front κ} {u : World' κ C} {R : Relay κ C} {g : Config (scheme Γ)} {t : Table Γ} {i : Party Γ} {n : ℕ}
  {L : Layout Γ} {j : Place Γ} {p : Dig} {list : Place Γ → Salt} {v : (κ.setting C).View}

/-- The facts on a run whose engine is running. -/
structure Running (s : Front κ) (u : World' κ C) (R : Relay κ C) (g : Config (scheme Γ)) (i : Party Γ) (n : ℕ) (L : Layout Γ)
    (j : Place Γ) (p : Dig) (list : Place Γ → Salt) (v : (κ.setting C).View) : Prop where
  pool : (g.state i).desk.pool n = some ⟨L, j, .started p⟩
  began : ∃ c, g.log.Started i n c
  place : L.S j = i
  record : R.run i n = some ⟨L, list j, some p⟩
  nonce : s.nonce i n = list j
  name : ((L, list), p) ∈ u.1.names
  func : u.2.2.1.runs i (list j) = .live (κ.lay L) j ⟨p, []⟩
  sim : u.2.1.runs i (list j) = .live (κ.lay L) j v
  pid : v.pid = p

theorem Rel.running (h : Rel φ s u R g t) (e : (g.state i).desk.pool n = some ⟨L, j, .started p⟩) :
    ∃ list v, Running s u R g i n L j p list v := by
  have := h.run i n
  rw [e] at this
  obtain ⟨a, b, -, list, v, c1, c2, c3, c4, c5, c6⟩ := this
  exact ⟨list, v, e, a, b, c1, c2, c3, c4, c5, c6⟩

theorem Running.rest (k : Running s u R g i n L j p list v) (h : Rel φ s u R g t) : Rest s u R g i n (some (list j)) := by
  simpa only [k.record, Option.map_some] using h.rest i n

theorem Running.agree (k : Running s u R g i n L j p list v) (h : Base φ s u R g t) {y : (κ.setting C).View} (e : y.pid = p) :
    Agree (G := κ.setting C) (κ.lay L) (R.bits y.pid) (φ.known.bits y.pid) := e ▸ h.bits _ _ k.name

/-- After the engine's part of a reply. -/
def Replied (φ : Fixed κ C) (s : Front κ) (u : World' κ C) (R : Relay κ C) (g : Config (scheme Γ)) (t : Table Γ) (i : Party Γ) (n : ℕ)
    (L : Layout Γ) (j : Place Γ) (p : Dig) (ν : Salt) (r : (κ.setting C).Out × World' κ C)
    (r' : ((κ.setting C).Out × Relay κ C) × Config (scheme Γ) × Table Γ) : Prop :=
  r.1 = r'.1.1 ∧ r'.2 = (g, t) ∧ Base φ s r.2 r'.1.2 g t ∧ Rest s r.2 r'.1.2 g i n (some ν) ∧ r.2.1 = u.1 ∧ r.2.2.2.1 = u.2.2.1 ∧
    r'.1.2.run = R.run ∧ (κ.sent r.1 ≠ none → ∃ y, r.2.2.1.runs i ν = .live (κ.lay L) j y ∧ y.pid = p)

theorem reply_engine (h : Rel φ s u R g t) (k : Running s u R g i n L j p list v) (e : κ.Msg) :
    Coupled (Replied φ s u R g t i n L j p (list j)) 1 0 (leftHost φ.ρ (.reply i (list j) e) u)
      (lawWith (gameHost Γ) (Relay.simulate φ.S L p 0 (.reply i (list j) e) R) (g, t)) := by
  have rest := k.rest h
  have mv : ∀ {u' : World' κ C} {R' : Relay κ C} y, u'.1 = u.1 → u'.2.2.1 = u.2.2.1 → u'.2.1.runs = u.2.1.runs.set i (list j) y →
      R'.run = R.run → Rest s u' R' g i n (some (list j)) := fun y a b c d =>
    rest.move d rfl rfl (a ▸ subset_rfl) (fun _ => b ▸ id) fun i' ν' k => ⟨by rw [b], by rw [c, set_ne _ _ k]⟩
  rw [simulate_reply (h.core.runs ▸ k.sim)]
  simp only [watched, host, k.sim]
  split_ifs with a b
  · rw [advance_eq, if_pos b, lawWith_map, lawWith_call, PMF.bind_map, PMF.map_bind]
    refine cbind (link_coupled h.core (v.len + 1, v.now, e) (g, t)) ?_
    rintro ⟨y, tb⟩ _ ⟨e1, rfl⟩
    dsimp only at e1
    subst e1
    have c := h.core.link (v.len + 1, v.now, e) y
    simp only [comp]
    cases z : next (G := κ.setting C) (κ.lay L) v e y with
    | none =>
      rw [PMF.pure_map]
      exact .pure ⟨rfl, rfl, c.sim rfl (by simp only [h.core.runs]) h.core.masked h.core.log, mv _ rfl rfl rfl rfl, rfl, rfl, rfl,
        fun z => absurd rfl z⟩
    | some v' =>
      have e' : v'.pid = p := (next_pid z).trans k.pid
      simp only
      rw [PMF.map_comp, h.core.table, h.core.log, h.core.masked, ← send_bits (t := φ.known) (B := R.bits) (k.agree h.core e')]
      exact cmap_same _ fun o _ => ⟨rfl, rfl, c.sim rfl (by simp only [h.core.runs]) rfl rfl, mv _ rfl rfl rfl rfl, rfl, rfl, rfl,
        fun _ => ⟨v', set_self (G := κ.setting C) u.2.1.runs .., e'⟩⟩
  · rw [advance_eq, if_neg b]
    simp only [lawWith, pure, PMF.pure_bind, PMF.pure_map]
    exact .pure ⟨rfl, rfl, h.core.sim rfl (by simp only [h.core.runs]) h.core.masked h.core.log, mv _ rfl rfl rfl rfl, rfl, rfl, rfl,
      fun z => absurd rfl z⟩
  · rw [PMF.pure_map]
    exact .pure ⟨rfl, rfl, h.core.sim (σ := u.2.1) rfl h.core.runs h.core.masked h.core.log,
      rest.move rfl rfl rfl subset_rfl (fun _ => id) fun _ _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, fun z => absurd rfl z⟩

theorem reply_step (h : Rel φ s u R g t) (hi : i ∉ C) (k : Running s u R g i n L j p list v) (e : κ.Msg) :
    Coupled (Stepped φ s i n (.inr (.reply e))) 1 0 (lawWith (leftHost φ.ρ) (s.step C φ.T i n (.inr (.reply e))) u)
      (lawWith (gameHost Γ) (Relay.move φ.S (.step i n (.inr (.reply e))) R) (g, t)) := by
  simp only [Front.step, h.core.state, k.pool, Relay.move, k.record, asks, lawWith_seq, lawWith_call]
  rw [k.nonce]
  refine cbind (reply_engine h k e) ?_
  rintro ⟨o, u'⟩ ⟨⟨_, R'⟩, _⟩ ⟨rfl, rfl, c, rest, e1, e2, e3, live⟩
  dsimp only at c rest e1 e2 e3 live ⊢
  split_ifs with a
  · refine roots_step c rest hi k.pool k.began k.place ?_ (fun z => absurd rfl z) rfl
    rw [h.core.unpassed k.name k.place k.func]; rfl
  · obtain ⟨y, l1, l2⟩ := live a
    refine .pure (.inl ⟨rfl, ?_⟩)
    have fin := finish (s' := { s with log := s.log.add (.step i n (.inr (.reply e)) (none, κ.sent o) []) }) (x := g.state i)
      (r := R'.run i n) c rest (by rw [← h.core.state, update_eq_self]) (fun _ _ _ => rfl) (h.core.alike.left i n _ _) (.inl rfl)
      c.tables (fun _ _ => rfl) (by rw [e3, k.record]; rintro _ ⟨⟩; rfl) (by
        rw [k.pool]
        exact ⟨k.began, k.place, fun _ k => (by cases k), list, y, by rw [e3, k.record], k.nonce, e1 ▸ k.name, e2 ▸ k.func, l1, l2⟩)
    rwa [note_self, update_eq_self] at fin

theorem judge_eq {G : Setting} {f : G.Func} {i ν L j p P} (a : f.runs i ν = .live L j ⟨p, []⟩) (b : f.pools p = some P) (d) :
    judge f i ν d = if ∃ y, d = some y ∧ P.Allows y then passing f i ν p (P.masked (f.bits p), d.getD p) P (d.getD p)
      else { f with runs := f.runs.set i ν .stopped } := by
  cases d <;> simp [judge, a, b, passing]

theorem side_none {d ν} : lawWith (gameHost Γ) (Relay.side L p d (.judge i ν none) R) (g, t) = .pure (((), R), g, t) := rfl
theorem side_fail {d ν y} (k : ¬ ((∀ l, L.S l ∉ C → L.S l ∈ R.started p) ∧ (R.named p = none ∨ R.named p = some y))) :
    lawWith (gameHost Γ) (Relay.side L p d (.judge i ν (some y)) R) (g, t) = .pure (((), R), g, t) := by
  simp only [Relay.side, if_neg k]; rfl
theorem side_pass {d ν y} (k : (∀ l, L.S l ∉ C → L.S l ∈ R.started p) ∧ (R.named p = none ∨ R.named p = some y))
    (st : ∀ l, ¬ g.log.Corrupt (L.S l) → g.shared.started p L (L.S l)) (un : g.shared.passed p L i = none) :
    lawWith (gameHost Γ) (Relay.side L p d (.judge i ν (some y)) R) (g, t) = .pure (((), { R with named := update R.named p (some y) }),
      { g with shared := { g.shared with
        passed := fun q M l => if q = p ∧ M = L ∧ l = i then some y else g.shared.passed q M l } }, t) := by
  simp only [Relay.side, if_pos k, lawWith_map, makes, lawWith_call]
  rw [game_ideal, if_pos (by rintro _ ⟨⟩), PMF.pure_map]
  simp only [Ideal.answer, true_and, if_pos (And.intro st un)]

theorem verdict_step (h : Rel φ s u R g t) (hi : i ∉ C) (k : Running s u R g i n L j p list v) (y : κ.K) :
    Coupled (Stepped φ s i n (.inr (.verdict y))) 1 0 (lawWith (leftHost φ.ρ) (s.step C φ.T i n (.inr (.verdict y))) u)
      (lawWith (gameHost Γ) (Relay.move φ.S (.step i n (.inr (.verdict y))) R) (g, t)) := by
  have rest := k.rest h
  have un : (g.shared.passed p L i).map (g.shared.coins p L, ·) = none := by rw [h.core.unpassed k.name k.place k.func]; rfl
  have np : ∀ q o, u.2.2.1.runs i (list j) ≠ .passed q o := fun _ _ z => by rw [k.func] at z; cases z
  have dr : (i, list j) ∈ u.1.drawn := h.core.drawn _ _ (by rw [k.func]; exact fun k => by cases k)
  obtain ⟨P, hP, a1, a2, a3, a4⟩ := h.core.pool _ _ k.name
  simp only [Front.step, h.core.state, k.pool, Relay.move, k.record, asks, lawWith_seq, lawWith_call]
  rw [k.nonce]
  simp only [simulate_verdict (h.core.runs ▸ k.sim), watched, host, k.sim]
  by_cases lt : v.len < last (G := κ.setting C) (κ.lay L)
  · simp only [if_pos lt, PMF.pure_map, PMF.pure_bind, k.func, Run.output, Option.map_none]
    have := roots_step (y := .verdict y) (h.core.sim (σ := u.2.1) (σ' := fitted φ.S R) rfl h.core.runs h.core.masked h.core.log)
      (rest.move rfl rfl rfl subset_rfl (fun _ => id) fun _ _ _ => ⟨rfl, rfl⟩) hi k.pool k.began k.place un (fun z => absurd rfl z) rfl
    exact this
  have same : R.sim.log.Passes (κ.table C φ.S R.bits) (κ.lay L) j v y ↔ u.2.1.log.Passes u.2.1.table (κ.lay L) j v y := by
    rw [h.core.table, h.core.log]; exact passes_bits (t := φ.known) (B := R.bits) (k.agree h.core k.pid) _ _
  have allows : ∀ d, P.Allows d ↔ (∀ l, L.S l ∉ C → L.S l ∈ R.started p) ∧ (R.named p = none ∨ R.named p = some d) := fun d => by
    rw [Pool.Allows, a1, a3, a4]; rfl
  have fail : Coupled (Stepped φ s i n (.inr (.verdict y))) 1 0
      (lawWith (leftHost φ.ρ) (s.old C φ.T i n (.inr .roots) none) (u.1, { u.2.1 with runs := u.2.1.runs.set i (list j) .stopped },
        { u.2.2.1 with runs := u.2.2.1.runs.set i (list j) .stopped }, u.2.2.2))
      (lawWith (gameHost Γ) ((·, Relay.note { R with sim := { fitted φ.S R with runs := R.sim.runs.set i (list j) .stopped } } i n none) <$>
        Relay.hand i n (.inr .roots)) (g, t)) :=
    roots_step ((h.core.set (r := .stopped) (w := u.1) rfl subset_rfl dr np).sim
      (σ := { u.2.1 with runs := u.2.1.runs.set i (list j) .stopped })
      (σ' := { fitted φ.S R with runs := R.sim.runs.set i (list j) .stopped }) rfl (by simp only [h.core.runs]) h.core.masked
      h.core.log) (rest.move rfl rfl rfl subset_rfl (set_passed np) fun i' ν' k =>
        ⟨set_ne (G := κ.setting C) u.2.2.1.runs _ k, set_ne (G := κ.setting C) u.2.1.runs _ k⟩) hi k.pool k.began k.place un
      (fun z => absurd rfl z) rfl
  simp only [if_neg lt, PMF.pure_map, PMF.pure_bind, PMF.bind_map, judge_eq k.func hP]
  by_cases ps : u.2.1.log.Passes u.2.1.table (κ.lay L) j v y
  · rw [if_pos (same.2 ps)]
    simp only [if_pos ps, Option.some.injEq, exists_eq_left', Option.getD_some]
    by_cases al : P.Allows v.now
    · have st : ∀ l, ¬ g.log.Corrupt (L.S l) → g.shared.started p L (L.S l) := fun l z =>
        h.core.started _ _ _ k.name (((allows _).1 al).1 l fun c => z ((h.core.bad _).2 c))
      rw [side_pass ((allows _).1 al) st (h.core.unpassed k.name k.place k.func), PMF.pure_bind]
      simp only [if_pos al, comp]
      rw [show (passing u.2.2.1 i (list j) p (P.masked (u.2.2.1.bits p), v.now) P v.now).runs i (list j) =
        .passed p (P.masked (u.2.2.1.bits p), v.now) from set_self (G := κ.setting C) u.2.2.1.runs ..]
      refine roots_step ((h.core.pass (d := v.now) (o := (P.masked (u.2.2.1.bits p), v.now)) k.name k.place k.func hP).sim
        (σ := { u.2.1 with runs := u.2.1.runs.set i (list j) .stopped })
        (σ' := { fitted φ.S R with runs := R.sim.runs.set i (list j) .stopped }) rfl
        (by simp only [h.core.runs]) h.core.masked h.core.log) (rest.move rfl rfl rfl subset_rfl (set_passed np) fun i' ν' k =>
        ⟨set_ne (G := κ.setting C) u.2.2.1.runs _ k, set_ne (G := κ.setting C) u.2.1.runs _ k⟩) hi k.pool k.began k.place ?_
        (fun _ => ⟨_, _, _, set_self (G := κ.setting C) u.2.2.1.runs ..⟩) rfl
      simp only [and_self, if_true, Option.map_some, Run.output, h.core.func_bits, masked_eq a1 a2 h.core.fair, curry_uncurry]
      rfl
    · rw [side_fail (mt (allows _).2 al), PMF.pure_bind]
      simp only [if_neg al, comp, set_self, Run.output, Option.map_none]
      exact fail
  · rw [if_neg (mt same.1 ps), side_none, PMF.pure_bind]
    simp only [if_neg ps, reduceCtorEq, false_and, exists_false, if_false, comp, set_self, Run.output, Option.map_none]
    exact fail
end Pingo.Game.Engine
