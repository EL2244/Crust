import Ml87.Glaze.Centred.Game.Proof.Pool.SimScoreRun
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimScore` at the constants of ML-DSA-87.
/-! # The step Score keeps the relation of the last hop -/
noncomputable section
namespace Glaze.Game.Hybrid.Scoring
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32} {b : ℕ}
  (Qa Qs Qr run : ℕ) (seeds : Party Γ.ρ → B32)

theorem same (h : Rel C k s t) (hi : i ∉ C) : Rel C k ((s.log, update s.1.2 i (s.ledger i, s.vault i)), s.2)
    ((t.log, update t.st i (((t.st i).1.1, s.ledger i, (t.st i).1.2.2), (t.st i).2), t.stand),
      { t.cfg with state := update t.cfg.state i ((t.cfg.state i).1, (t.cfg.state i).2.1, (t.cfg.state i).2.2) }, t.table) :=
  h.own hi (h.parties.key i hi).2 (h.parties.approved i hi) (h.parties.pools i hi) (h.seats.ledger i hi) (h.seats.entered i)
    (h.seats.vault i hi)
theorem both_logged (h : Rel C k s t) (y y₁) : Rel C k ((s.log.add (.step i run (.inr (.score id b seeds)) y []), s.1.2), s.2)
    ((t.log.add (.step i run (.inr (.score id b seeds)) y []), t.1.2),
      { t.cfg with log := t.cfg.log.add (.step i run (.inr (.score id b seeds)) y₁ []) }, t.table) :=
  (h.logged₁ i run (.score id b seeds) y₁ h.logs.joins h.logs.answers).logged i run (.score id b seeds) y
/-- What the simulator keeps of the answer of the party over the check. -/
def cache (i : Party Γ.ρ) (id : B32) (b : ℕ) (g : Stand Γ) : Said Γ → Stand Γ
  | .scores o => { g with scores := update g.scores (id, b, i) (some o) }
  | _ => g
theorem left_value (go : Runs C Qa Qs Qr s.log i run (.inr (.score id b seeds))) :
    left C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) s =
      (lawWith (opL C Qa Qr k i fun _ => none) (control k i run (.inr (.score id b seeds)) (s.ledger i)) (s.vault i, s.2)).map fun r =>
        (some (.inner r.1.1, []), (s.log.add (.step i run (.inr (.score id b seeds)) (.inner r.1.1) []), update s.1.2 i (r.1.2, r.2.1)),
          r.2.2) := by
  rw [left_step _ _ _ _ _ go]
  simp only [Hybrid.stepping, lawWith_map, lawWith_within, PMF.map_comp]
  rfl
theorem right_value (h : Rel C k s t) (go : Runs C Qa Qs Qr s.log i run (.inr (.score id b seeds))) :
    right C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) t =
      (lawWith (opG k i) (control k i run (.inr (.score id b seeds)) (t.cfg.state i).2.1)
        ((t.cfg.state i).2.2, t.cfg.shared, t.table)).bind fun y =>
      (lawWith (opR C Qa Qs i run (t.st i).1.2.2.pair (fun _ => none) (.inr (.score id b seeds)))
        (control k i run (.inr (.score id b seeds)) (s.ledger i)) (((t.st i).2, cache i id b t.stand y.1.1),
          ⟨t.cfg.log.add (.step i run (.inr (.score id b seeds)) y.1.1 []), update t.cfg.state i ((t.cfg.state i).1, y.1.2, y.2.1),
            y.2.2.1⟩, y.2.2.2)).map fun r =>
        (some (.inner r.1.1, []), (t.log.add (.step i run (.inr (.score id b seeds)) (.inner r.1.1) []),
          update t.st i (((t.st i).1.1, r.1.2, (t.st i).1.2.2), r.2.1.1), r.2.1.2), r.2.2) := by
  have own : (t.st i).1.2.1 = s.ledger i := by rw [h.parties.stand i go.1]
  rw [right_inner (sent := fun _ => none) (y := .inr (.score id b seeds)) (f := fun r => .inner r.1) _ _ _ _ _ (h.log ▸ go)
    (fun _ _ e => by cases e) rfl, own, ahead, lawWith_map, Game.stepping, lawWith_map, move, lawWith_call,
    check_step (x := .inr (.score id b seeds)) Qa Qs ⟨fun e => go.1 ((h.logs.corrupt i).1.1 e), trivial, fun e => nomatch e⟩,
    PMF.map_comp, PMF.map_comp, PMF.bind_map]
  refine congrArg₂ PMF.bind (by rw [show (t.2.1.state i).1 = k from (h.parties.key i go.1).1]) (funext fun y => ?_)
  obtain ⟨⟨y, l⟩, w⟩ := y
  cases y <;> rfl
theorem idle (h : Rel C k s t) (go : Runs C Qa Qs Qr s.log i run (.inr (.score id b seeds)))
    (no : ∀ p ∈ (s.ledger i).pools id, ∀ v ct, p.stage b ≠ .bound v ct) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) s)
      (right C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) t) := by
  have no₁ : ∀ p ∈ (t.cfg.state i).2.1.pools id, ∀ v ct, p.stage b ≠ .bound v ct := fun p₁ hp₁ v ct e => by
    have := h.parties.pools i go.1 id
    rw [Option.mem_def.1 hp₁] at this
    generalize hp : (s.ledger i).pools id = o at this
    cases this with | @some p _ r =>
    have st := r.2.2.2 b
    have := no p hp
    rw [e] at st
    generalize p.stage b = x at st this
    cases x
    case bound => exact this _ _ rfl
    case used => exact st _ _ rfl
    case scored => obtain ⟨_, e, -⟩ := st; cases e
    case proved => obtain ⟨-, _, -, e⟩ := st; cases e
    all_goals cases st
  rw [left_value Qa Qs Qr run seeds go, right_value Qa Qs Qr run seeds h go, control_idle k seeds i run no,
    control_idle k seeds i run no₁]
  simp only [lawWith_pure, PMF.pure_bind, PMF.pure_map]
  exact Coupled.pure (.inr ⟨rfl, both_logged run seeds (same h go.1) _ _⟩)
/-- What both sides hold when a block of party `i` is past Commit. -/
structure Live (C : Finset (Party Γ.ρ)) (s : Left Γ) (t : Right Γ) (i : Party Γ.ρ) (id : B32) (b : ℕ) (p : Seat Γ) (c : Coins Γ)
    (L : Party Γ.ρ → Line) (q : Pool Γ) (e : Fin p.order.K → Entry × MeasureTheory.Measure (Vec 257))
    (d : Fin p.order.K → (ℤ × MeasureTheory.Measure (Vec 257)) × Pair) : Prop where
  seat : s.up.seats i id = some p
  seven : p.step = 7
  ready : Ready C s id p c L
  pool : t.cfg.shared id = some q
  set : q.set = p.set
  order : q.order = p.order
  joined : ∀ l, l = i ∨ l ∈ p.set ∩ C → l ∈ q.joined
  taken : i ∈ c.taken
  some : (p.set \ C).Nonempty
  lt : ∀ n : Fin p.order.K, p.order.number b n < p.size
  listed : ∀ n : Fin p.order.K, (s.vault i).listed (id, p.order.number b n) = .some (e n)
  drawn : ∀ n : Fin p.order.K, (s.vault i).drawn (id, p.order.number b n) = .some (d n)
theorem live (h : Rel C k s t) (hi : i ∉ C) {g} (hg : (s.ledger i).pools id = some g) (hb : g.stage b ≠ .fresh) :
    ∃ p c L q e d, Live C s t i id b p c L q e d ∧ g.set = p.set ∧ g.order = p.order ∧ g.tag ≠ none ∧ b < g.order.blocks := by
  obtain ⟨p, hp, -, set, size, tag, live⟩ := h.seats.ledger i hi id g hg
  obtain ⟨some, lt⟩ := live b hb
  have seven : p.step = 7 := let ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 some; (tag x hx).1
  obtain ⟨c, L, r⟩ := h.seats.readyOf hp seven
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [Option.mem_def.1 hp] using (h.pools.absent id).1 e i
  obtain ⟨c', hc', qs, qb, -, joined, -⟩ := h.pools.present id q hq
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  obtain ⟨-, iS, -, c, hc, -, -, taken, -⟩ := h.seats.honest i id p hp
  obtain rfl : c' = c := Option.mem_unique hc' hc
  obtain ⟨listed, drawn⟩ := h.seats.vault i hi id g hg
  have lt' : b < p.order.blocks := size ▸ lt
  rw [size] at listed drawn
  choose e he using fun n : Fin p.order.K => Option.ne_none_iff_exists'.1 (listed _ (Order.number_lt _ lt' n.2))
  choose d hd using fun n : Fin p.order.K => Option.ne_none_iff_exists'.1 (drawn b hb n)
  refine ⟨p, c', L, q, e, d, ⟨hp, seven, r, hq, qs.trans r.set, qb.trans r.order, fun l hl => (joined l).2 (hl.imp ?_ fun hl => ?_),
    taken, ⟨i, mem_sdiff.2 ⟨iS, hi⟩⟩, fun n => Order.number_lt _ lt' n.2, he, hd⟩, set, size, some, lt⟩
  · rintro rfl; rw [Option.mem_def.1 hp]; nofun
  · rw [r.set, r.list]; exact ⟨hl, nofun⟩
section
variable {p c L q e d} (a : Live C s t i id b p c L q e d)
include a
theorem serves_left (hi : i ∉ C) : Serves p.set p.order id b (opL C Qa Qr k i fun _ => none) (fun a => (s.vault i, fill s.2 a))
    (fun n u => u i - (if (p.set \ C).min = i then (c.named (p.order.number b n) c.last).1 +
      ∑ l ∈ p.set ∩ C, ((c.named (p.order.number b n) l).1 - u l) else 0) + (p.known (p.order.number b n)).1)
    fun n ch => scored (Γ.row p.order.row) (Γ.Δ.rest (s.vault i).key p.set i) (e n).1.κ (d n).1.2 ch where
  read p T u := left_reads C Qa Qr k i p T _ _ _ u
  score n ch z := by
    rw [left_score Qa Qr k _ ch z _ hi a.seat a.seven a.ready.coins a.taken ((a.lt n).trans_eq a.ready.size.symm) (a.listed n) (a.drawn n),
      a.ready.set, a.ready.order]
theorem serves_party : Serves p.set p.order id b (opG k i)
    (fun a => ({ s.vault i with pair := s.key.pair i }, place t.cfg.shared id q (moved C s.up id q.set) a))
    (fun n u => u i + moved C s.up id p.set (p.order.number b n) i)
    fun n ch => scored (Γ.row p.order.row) (Γ.Δ.rest (s.vault i).key p.set i) (e n).1.κ (d n).1.2 ch where
  read p T u := party_reads k i p T _ _
  score n ch z := by
    rw [party_score (v := { s.vault i with pair := s.key.pair i }) k _ ch z (a.joined i (.inl rfl)) ((a.lt n).trans_eq (congrArg Order.size a.order).symm)
      (a.listed n) (a.drawn n) (moved_sum C s.up id (by rw [a.set]; exact a.some) _), a.set, a.order]
end
theorem bound (h : Rel C k s t) (go : Runs C Qa Qs Qr s.log i run (.inr (.score id b seeds))) {g v ct}
    (hg : (s.ledger i).pools id = some g) (hb : g.stage b = .bound v ct) :
    Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1 ∧ Rel C k r.2 r'.2) 1 0 (left C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) s)
      (right C Qa Qs Qr k (.step i run (.inr (.score id b seeds))) t) := by
  have hi := go.1
  obtain ⟨g₁, hg₁, set₁, order₁, -, st⟩ := h.parties.held₁ hi hg
  have hb₁ : g₁.stage b = .bound v ct := by have := st b; rwa [hb] at this
  obtain ⟨p, c, L, q, e, d, a, set, order, tag, lt⟩ := live h hi hg (b := b) (by rw [hb]; nofun)
  have main := coupled_scoring (k := k) (v := v) (seeds := seeds) (serves_left (k := k) Qa Qr a hi) (serves_party (k := k) a)
    (fun n u => share_eq h a.seat a.ready (a.lt n) u) (t.table, s.coin.real)
  rw [fill_self h, place_self h a.pool, ← (h.parties.key i hi).2] at main
  rw [left_value Qa Qs Qr run seeds go, right_value Qa Qs Qr run seeds h go, control_bound k seeds i run hg hb,
    control_bound k seeds i run hg₁ hb₁, set₁, order₁, set, order, lawWith_map, lawWith_map, PMF.map_comp, PMF.bind_map]
  refine Coupled.bind' main ?_
  rintro ⟨x, _⟩ ⟨y, _⟩ ⟨z, rfl, rfl, le, out⟩
  have R := cells h a.pool (by rw [a.ready.list]; nofun) (fun n => (a.lt n).trans_eq a.ready.sized.symm) le
  simp only [Function.comp]
  rw [lawWith_map, replay_scoring out (fun p z fix => ?_) fun y' hy n ch u hu => ?_, PMF.pure_map, PMF.pure_map]
  · refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    rcases out with ⟨-, rfl, rfl⟩ | ⟨mu, x, y, -, rfl, rfl, ps⟩
    · exact both_logged run seeds (same R hi) _ _
    refine both_logged run seeds (cached (R.staged hi hg hg₁ tag lt
      (x := .scored ct (padWith none fun n => (x n).1) (padWith 0 fun n => (x n).2))
      (x₁ := .scored ct (padWith none fun n => (y n).1) (padWith 0 fun n => (y n).2)) ⟨_, by rw [funext fun n => (ps n).1], fun n hn => ?_⟩
      (R.parties.key i hi).2 rfl (fun _ h => h) (by rw [order]; exact fun n => (a.drawn n).trans_ne nofun)) _) _ _
    have nK := lt_of_padWith_ne _ _ hn
    obtain ⟨u, hu, w⟩ := (ps ⟨n, nK⟩).2.2.2 (padWith_lt _ _ nK ▸ hn :)
    rw [order]
    exact ⟨nK, _, ⟨_, update_self .., u + moved C s.up id q.set (p.order.number b n), by simp [hu], fun l _ => by simp only [a.set]⟩,
      (padWith_lt _ _ nK).trans (w.trans (congrArg (· + _) (padWith_lt 0 (fun n => (x n).2) nK).symm))⟩
  · rw [relay_reads, fix (place ..).2 (.refl _), PMF.pure_map]
  · cases hy
    refine (relay_score Qa Qs _ ch run _ _ n seeds _ (u := u + moved C s.up id q.set (p.order.number b n))
      (q := { q with shares := fun n => (z.2 (id, n)).map (· + moved C s.up id q.set n) }) ?_ (by simp [hu])
      ((a.lt n).trans_eq (congrArg Order.size a.order).symm) fun l hl => ⟨a.joined l (.inr hl), ?_⟩).trans ?_
    · exact update_self ..
    · exact List.mem_cons_of_mem _ ((h.logs.corrupt l).1.2 (mem_inter.1 hl).2)
    simp only [cache, closing, Option.elim_some, update_self, a.set, padWith_fin]
    rfl
end Scoring

theorem onScore : OnScore := fun Γ C Qa Qs Qr k x _ _ hx s t h => by
  rcases x with _ | ⟨i, run, _ | x⟩ | _ | _ <;> try cases hx
  cases x <;> try cases hx
  rename_i id b seeds
  by_cases go : Runs C Qa Qs Qr s.log i run (.inr (.score id b seeds))
  · by_cases no : ∀ p ∈ (s.ledger i).pools id, ∀ v ct, p.stage b ≠ .bound v ct
    · exact Scoring.idle Qa Qs Qr run seeds h go no
    · simp only [not_forall, not_not] at no
      obtain ⟨g, hg, v, ct, hb⟩ := no
      exact Scoring.bound Qa Qs Qr run seeds h go hg hb
  · rw [left_refused _ _ _ _ _ go, right_refused _ _ _ _ _ (h.log ▸ go)]
    exact Common.Coupled.pure (.inr ⟨rfl, h⟩)

end Glaze.Game.Hybrid
