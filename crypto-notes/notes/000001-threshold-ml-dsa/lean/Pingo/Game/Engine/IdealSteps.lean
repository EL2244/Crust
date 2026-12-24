import Pingo.Game.Engine.IdealMoves
/-! The steps of honest parties on both sides of the link from the ideal world. -/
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

/-- The results of a step agree and are related, or the record holds a fault. -/
def Stepped (φ : Fixed κ C) (s : Front κ) (i : Party Γ) (n : ℕ) (x : Command (types Γ) ⊕ Inbound κ)
    (r : (Says κ × Front κ) × World' κ C)
    (r' : (Option (Says κ × List (Note (types Γ))) × Relay κ C) × Config (scheme Γ) × Table Γ) : Prop :=
  (r'.1.1 = some (r.1.1, []) ∧ Rel φ { r.1.2 with log := s.log.add (.step i n x r.1.1 []) } r.2 r'.1.2 r'.2.1 r'.2.2) ∨ r.2.1.bad

theorem ran_finish {ν} (h : Base φ s u R g t) (h' : Rest s u R g i n ν) {x : Command (types Γ) ⊕ Inbound κ} {Z r r'}
    (k : Ran s u g i n (x.map id (·.plain)) Z r r') {y : Option (Seen Γ)} (hr : ∀ a ∈ y, some a.ν = ν)
    (hz : ∀ a, Z a → (∀ m, m ≠ n → a.2.desk.pool m = (g.state i).desk.pool m) ∧
      Follows u i (∃ c, g.log.Started i n c) (s.nonce i n) y (a.2.desk.pool n)) :
    Stepped φ s i n x r ((r'.1, R.note i n y), r'.2) := by
  obtain ⟨o, a, b, b', z, tab, rfl, rfl⟩ := k
  exact .inl ⟨rfl, finish h h' rfl (fun _ _ _ => rfl) (h.alike.both i n x _ o) (.inr ⟨_, _, rfl⟩) tab (hz _ z).1 hr
    ((hz _ z).2.frame (fun ⟨c, d⟩ => ⟨c, began_add d _⟩) subset_rfl (fun _ => id) fun _ _ => ⟨rfl, rfl⟩)⟩

theorem plain_run (h : Rel φ s u R g t) {y : Command (types Γ) ⊕ In Γ}
    (ok : ¬ g.log.Corrupt i ∧ (y.isLeft → ∀ c, ¬ g.log.Started i n c)) (hy : ¬ Special (g.state i) i n y) :
    Coupled (Ran s u g i n y (After (g.state i) n y)) 1 0 (lawWith (leftHost φ.ρ) (s.old C φ.T i n y none) u)
      (lawWith (gameHost Γ) (Relay.hand (κ := κ) i n y) (g, t)) := by
  refine old_as h.core ok (step_within hy) (fun q hq => ?_) rfl rfl
  have := h.run i n
  obtain ⟨⟨L, j, z⟩, e, k⟩ := Option.bind_eq_some_iff.1 hq
  rw [e] at this
  exact this.2.2.1 q k

theorem track_after {y : Command (types Γ) ⊕ In Γ} {x : State Γ} {began nonce r a} (h : Follows u i began nonce r (x.desk.pool n))
    (k : After x n y a) : Follows u i began nonce (if ∃ z, y = .inr z ∧ z.block = none then none else r) (a.2.desk.pool n) := by
  cases e : x.desk.pool n with
  | none => rw [e] at h; rw [k.empty e, h, ite_self]; rfl
  | some z =>
    obtain ⟨L, j, z⟩ := z
    rw [e] at h
    obtain ⟨z', e', k⟩ := k.stage L j z e
    rw [e']
    by_cases c : held z = none
    · rw [if_pos c] at k
      split_ifs at k ⊢ <;> subst k
      · exact ⟨h.1, h.2.1, fun _ k => (by cases k), rfl⟩
      · exact h
    · rw [if_neg c] at k
      have : r = none := by cases z <;> first | exact h.2.2.2 | exact absurd rfl c
      rw [this, ite_self]
      rcases k with rfl | k
      · exact ⟨h.1, h.2.1, fun _ k => (by cases k), rfl⟩
      · refine ⟨h.1, h.2.1, k ▸ h.2.2.1, ?_⟩
        cases z' <;> first | rfl | exact absurd k.symm c

theorem own_of_ite {c : Prop} [Decidable c] {r : Option (Seen Γ)} : ∀ a ∈ (if c then none else r), some a.ν = r.map (·.ν) := by
  intro a ha
  split_ifs at ha
  · cases ha
  · rw [ha]; rfl

/-- The last case of a message. -/
theorem last_step (h : Rel φ s u R g t) (hi : i ∉ C) (y : Inbound κ) (hy : ¬ Special (g.state i) i n (.inr y.plain)) :
    Coupled (Stepped φ s i n (.inr y)) 1 0 (lawWith (leftHost φ.ρ) (s.old C φ.T i n (.inr y.plain) none) u)
      (lawWith (gameHost Γ) ((·, if y.plain.block = none then R.note i n none else R) <$> Relay.hand i n (.inr y.plain)) (g, t)) := by
  rw [lawWith_map, ← PMF.map_id (lawWith (leftHost φ.ρ) _ u)]
  refine cmap (plain_run h ⟨fun k => hi ((h.core.bad i).1 k), fun k => by cases k⟩ hy) fun r r' k => ?_
  have := ran_finish (x := .inr y) h.core (h.rest i n) k own_of_ite fun a z => ⟨z.others, track_after (h.run i n) z⟩
  simp only [Sum.map_inr, Sum.inr.injEq, exists_eq_left'] at this
  split_ifs at this ⊢
  · exact this
  · rwa [note_self] at this

/-- The step Roots ends the engine's part of a run. -/
theorem roots_step {ν} (h : Base φ s u R g t) (h' : Rest s u R g i n ν) (hi : i ∉ C) {L j pid}
    (e : (g.state i).desk.pool n = some ⟨L, j, .started pid⟩) (began : ∃ c, g.log.Started i n c) (hj : L.S j = i) {out}
    (ho : (g.shared.passed pid L i).map (g.shared.coins pid L, ·) = out) (hp : out ≠ none → u.2.2.1.runs.Passed pid)
    {y : Inbound κ} (hy : y.plain = .roots) :
    Coupled (Stepped φ s i n (.inr y)) 1 0 (lawWith (leftHost φ.ρ) (s.old C φ.T i n (.inr .roots) out) u)
      (lawWith (gameHost Γ) ((·, R.note i n none) <$> Relay.hand i n (.inr .roots)) (g, t)) := by
  rw [lawWith_map, ← PMF.map_id (lawWith (leftHost φ.ρ) _ u)]
  refine cmap (old_roots h hi e ho) fun r r' k => ?_
  rw [← hy] at k
  refine ran_finish (x := .inr y) h h' k (fun _ k => by cases k) fun a ⟨z1, z, z2, z3⟩ => ⟨z1, ?_⟩
  rw [z2]
  rcases z3 with rfl | ⟨z3, z4⟩
  · exact ⟨began, hj, fun _ k => (by cases k), rfl⟩
  · refine ⟨began, hj, fun q k => ?_, ?_⟩
    · cases z4.symm.trans k; exact hp z3
    · cases z <;> first | rfl | cases z4

theorem hand_step {y : Command (types Γ) ⊕ In Γ} (ok : ¬ g.log.Corrupt i ∧ (y.isLeft → ∀ c, ¬ g.log.Started i n c)) :
    lawWith (gameHost Γ) (Relay.hand (κ := κ) i n y) (g, t) =
      (lawWith (partyHost g.log.Corrupt i) ((g.state i).step i n y) (g.shared, t)).map fun r =>
        (some ((r.1.1, none), []), ⟨g.log.add (.step i n y r.1.1 []), update g.state i r.1.2, r.2.1⟩, r.2.2) := by
  simp only [Relay.hand, makes, lawWith_map, lawWith_call, game_step ok, PMF.map_comp]; rfl

theorem moved_self (x : State Γ) (n L j z) : (moved x n L j z).desk.pool n = some ⟨L, j, z⟩ := by simp [moved, Desk.after]
theorem moved_ne (x : State Γ) {n m} (L j z) (ne : m ≠ n) : (moved x n L j z).desk.pool m = x.desk.pool m := by
  simp [moved, Desk.after, update_of_ne ne]
theorem set_passed {G : Setting} {r : G.Runs} {i ν y} (np : ∀ p o, r i ν ≠ .passed p o) (q) (h : r.Passed q) : (r.set i ν y).Passed q :=
  let ⟨c, ν', o, k⟩ := h
  let ⟨o', k'⟩ := stays_passed (y := y) np ⟨o, k⟩
  ⟨c, ν', o', k'⟩

theorem command_step (h : Rel φ s u R g t) (hi : i ∉ C) (c : Command (types Γ)) (new : ∀ c, ¬ g.log.Started i n c) :
    Coupled (Stepped φ s i n (.inl c)) 1 0 (lawWith (leftHost φ.ρ) (s.step C φ.T i n (.inl c)) u)
      (lawWith (gameHost Γ) (Relay.move φ.S (.step i n (.inl c)) R) (g, t)) := by
  have ok : ¬ g.log.Corrupt i ∧ ((.inl c : Command (types Γ) ⊕ In Γ).isLeft → ∀ c, ¬ g.log.Started i n c) :=
    ⟨fun k => hi ((h.core.bad i).1 k), fun _ => new⟩
  by_cases sp : Special (g.state i) i n (.inl c)
  · obtain ⟨L, rfl⟩ : ∃ L, c = .other (some L) := by
      rcases c with _ | _ | _ | _ | _ | L <;> first | exact sp.elim | exact ⟨L, rfl⟩
    have op : Opens i L := sp
    simp only [Front.step, dif_pos op, Relay.move, lawWith_map, asks, lawWith_call, lawWith_seq, hand_step ok, step_name op,
      lawWith_sample, PMF.map_comp, PMF.bind_map, watched, host]
    rw [if_pos ⟨hi, by simp [h.core.known]⟩, PMF.map_comp, show unif (κ.setting C).Nonce = unif Salt from unif_any _ _]
    refine cbind_same _ fun ν _ => .pure ?_
    by_cases rep : (i, ν) ∈ u.1.drawn
    · exact .inr (.inr rep)
    have un : u.2.2.1.runs i ν = .unused := by by_contra k; exact rep (h.core.drawn _ _ k)
    have np : ∀ p o, u.2.2.1.runs i ν ≠ .passed p o := fun _ _ k => by rw [un] at k; cases k
    have core := h.core.set (r := .drawn) (w := u.1.note (.draw i) (some ν)) rfl (Set.subset_insert _ _) (Set.mem_insert ..) np
    have rest : Rest s u R g i n (some ν) := ⟨fun i' n' _ => h.run i' n', fun i' a b _ _ => h.apart i' a b, fun m _ y hy e => by
      have := h.run i m
      rw [hy] at this
      exact this.used (by rw [Option.some.inj e, un])⟩
    refine .inl ⟨rfl, ?_⟩
    simp only [comp, if_pos un, Option.getD_some]
    refine finish (x := moved (g.state i) n L op.1.choose (.named ν)) (r := some ⟨L, ν, none⟩) core (rest.move rfl rfl rfl subset_rfl (set_passed np) fun i' ν' k => ⟨set_ne (G := κ.setting C) u.2.2.1.runs _ k, rfl⟩)
      (by simp only [Front.put, h.core.state]) (fun i' n' k => ?_) (by exact h.core.alike.both i n (.inl _) _ _) (.inr ⟨_, _, rfl⟩)
      (by exact h.core.tables) (fun m => moved_ne _ _ _ _) (fun _ k => by cases k; rfl) ?_
    · by_cases a : i' = i
      · subst a; simp [update_of_ne fun b => k ⟨rfl, b⟩]
      · simp [update_of_ne a]
    · rw [moved_self]
      exact ⟨⟨_, _, _, List.mem_cons_self⟩, op.1.choose_spec, fun _ k => (by cases k), rfl, by simp,
        set_self (G := κ.setting C) u.2.2.1.runs ..⟩
  · have e : s.step C φ.T i n (.inl c) = s.old C φ.T i n (.inl c) none := by
      rcases c with _ | _ | _ | _ | _ | L <;> first | rfl | exact dif_neg sp
    rw [e, Relay.move, lawWith_seq, ← PMF.bind_pure (lawWith (leftHost φ.ρ) _ u)]
    refine cbind (plain_run h ok sp) fun r r' k => .pure ?_
    have := ran_finish (x := .inl c) h.core (h.rest i n) k own_of_ite fun a z => ⟨z.others, track_after (h.run i n) z⟩
    obtain ⟨o, a, b, b', z, -, rfl, rfl⟩ := k
    obtain rfl : o = none := z.command rfl
    simp only [Sum.map_inl, reduceCtorEq, false_and, exists_false, if_false, note_self] at this
    convert this using 2
    split
    · next k => cases k
    · rfl

theorem party_coins {β : Type} {bad} {L : Layout Γ} {list} {z : Ideal Γ} (f : Dig → β) :
    lawWith (partyHost bad i) (do let pid ← H (.pool L list); ask (.start pid L); pure (f pid)) (z, t) =
      (ro (laws Γ) (poolAt (L, list)) t).map fun r => (f r.1, (z.answer bad (some i) (.start r.1 L)).2, r.2) := by
  refine (lawWith_call_seq (h := partyHost bad i) (.inl (poolAt (L, list))) _ _).trans ?_
  rw [party_oracle, PMF.bind_map]
  refine congrArg _ (funext fun r => (lawWith_call_seq (h := partyHost bad i) (.inr (.start r.1 L)) _ _).trans ?_)
  rw [party_ask, PMF.pure_bind]; rfl

theorem game_name {x} {p : Dig} (e : t (poolAt x) = some p) : lawWith (gameHost Γ) (Relay.name x) (g, t) = .pure (p, g, t) :=
  (lawWith_call (h := gameHost Γ) (.oracle (poolAt x)) _).trans (by rw [game_oracle, ro_some _ e, PMF.pure_map]; rfl)
theorem game_peek {p L} (e : ∃ c, g.shared.started p L c) :
    lawWith (gameHost Γ) (makes (.ideal none (.peek p L))) (g, t) = .pure (some (some (g.shared.coins p L)), g, t) := by
  rw [makes, lawWith_call, game_ideal, if_pos (by rintro _ ⟨⟩)]
  simp only [Ideal.answer, if_pos e]

theorem known_read (h : Base φ s u R g t) : ∀ c ∈ C, ∀ A x, c ∈ A →
    gameHost Γ (.ideal (some c) (.read A x)) (g, t) = .pure (some (φ.T A x), g, t) := fun c hc A x hA => by
  rw [game_ideal, if_pos (by rintro _ ⟨⟩; exact (h.bad c).2 hc)]
  simp only [Ideal.answer, Option.mem_def, Option.some.injEq, exists_eq_left', if_pos hA, h.tapes,
    mixT_known (disjoint_left.not.2 fun k => k hA hc)]

theorem coins_step (h : Rel φ s u R g t) (hi : i ∉ C) {L j ν} (e : (g.state i).desk.pool n = some ⟨L, j, .named ν⟩)
    (list : Place Γ → Salt) :
    Coupled (Stepped φ s i n (.inr (.old (.coins list)))) 1 0
      (lawWith (leftHost φ.ρ) (s.step C φ.T i n (.inr (.old (.coins list)))) u)
      (lawWith (gameHost Γ) (Relay.move φ.S (.step i n (.inr (.old (.coins list)))) R) (g, t)) := by
  have ok : ¬ g.log.Corrupt i ∧ ((.inr (.coins list) : Command (types Γ) ⊕ In Γ).isLeft → ∀ c, ¬ g.log.Started i n c) :=
    ⟨fun k => hi ((h.core.bad i).1 k), fun k => by cases k⟩
  have tr := h.run i n
  rw [e] at tr
  obtain ⟨began, hj, -, hr, hn, hd⟩ := tr
  have np : ∀ p o, u.2.2.1.runs i ν ≠ .passed p o := fun _ _ k => by rw [hd] at k; cases k
  have rest : Rest s u R g i n (some ν) := by simpa only [hr, Option.map_some] using h.rest i n
  have dr : (i, ν) ∈ u.1.drawn := h.core.drawn _ _ (by rw [hd]; exact fun k => by cases k)
  simp only [Front.step, h.core.state, e, Relay.move, hr, lawWith_map, asks, lawWith_call, lawWith_seq, hand_step ok, step_coins e,
    watched, host, hd, if_true, opens_eq hj]
  by_cases a : list j = ν
  · subst a
    simp only [if_true, party_coins, PMF.bind_map, PMF.map_bind, PMF.pure_bind, poolOf_eager, PMF.map_comp]
    refine cbind (name_coupled h.core (L, list)) ?_
    rintro ⟨p, tb⟩ ⟨p', t'⟩ ⟨e1, e2, e3⟩
    change Dig at p p'
    dsimp only at e1 e2 e3
    subst e1 e2 e3
    simp only [comp]
    by_cases clash : ∃ y, y ≠ (L, list) ∧ (y, p) ∈ u.1.names
    · refine coupled_left _ fun r hr _ => .inr ?_
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact .inr clash
    have new : ∀ y, (y, p) ∈ u.1.names → y = (L, list) := fun y k => by by_contra c; exact clash ⟨y, c, k⟩
    have c1 := h.core.name (L, list) p
    obtain ⟨b, hb, ag⟩ := law_known (κ := κ) (L := L) (h := gameHost Γ) (T := φ.T)
      (u := (⟨g.log.add (.step i n (.inr (.coins list)) (some .done) []), update g.state i (moved (g.state i) n L j (.started p)),
        (g.shared.answer g.log.Corrupt (some i) (.start p L)).2⟩, update t (poolAt (L, list)) (some p)))
      (fun c hc A x hA => by
        rw [game_ideal, if_pos (by rintro _ ⟨⟩; exact (corrupt_add ..).2 ((h.core.bad c).2 hc))]
        simp only [Ideal.answer, Option.mem_def, Option.some.injEq, exists_eq_left', if_pos hA, h.core.tapes,
          mixT_known (disjoint_left.not.2 fun k => k hA hc)]) p
    have c2 := c1.begin (j := j) new hd hi (w := u.1.note (.start i (list j) (L, list)) (some (p, .stop))) rfl rfl ag
    have mk := masked_eq (c1.after new).1 (c1.after new).2.1 h.core.fair
    rw [lawWith_seq, game_name (p := p) (by exact update_self ..), PMF.pure_bind, lawWith_seq, hb, PMF.pure_bind, lawWith_seq,
      game_peek (by exact ⟨i, Or.inr ⟨rfl, rfl, rfl, ok.1⟩⟩), PMF.pure_bind, lawWith_seq,
      simulate_start ((opens_eq hj ..).trans (if_pos rfl)), PMF.bind_map]
    simp only [Option.join_some, Option.getD_some]
    rw [h.core.table, h.core.func_bits, h.core.log, ← send_bits (t := φ.known) (B := update R.bits p b) (by simp only [update_self]; exact ag)]
    erw [mk]
    refine cbind_same _ fun o _ => .pure (.inl ⟨rfl, ?_⟩)
    have fin := finish (s' := { s.put i (moved (g.state i) n L j (.started p)) with
        log := s.log.add (.step i n (.inr (.old (.coins list))) (some .done, κ.sent o.1) []) })
      (x := moved (g.state i) n L j (.started p)) (r := some ⟨L, list j, some p⟩)
      (w := g.log.add (.step i n (.inr (.coins list)) (some .done) []))
      (c2.sim (σ := opened u.2.1 i (list j) (κ.lay L) j p (uncurry (g.shared.coins p L)) o.2)
        (σ' := opened (fitted φ.S { R with bits := update R.bits p b }) i (list j) (κ.lay L) j p (uncurry (g.shared.coins p L)) o.2)
        rfl (by simp only [opened, h.core.runs]) (by simp only [opened, h.core.masked]) rfl)
      (rest.move rfl rfl rfl (Set.subset_insert _ _) (set_passed np) fun i' ν' k =>
        ⟨set_ne (G := κ.setting C) u.2.2.1.runs _ k, set_ne (G := κ.setting C) u.2.1.runs _ k⟩)
      rfl (fun _ _ _ => rfl) (h.core.alike.both i n (.inr (.old _)) _ _) (.inr ⟨_, _, rfl⟩) c1.tables
      (fun m => moved_ne _ _ _ _) (fun _ k => by cases k; rfl) (by
        rw [moved_self]
        obtain ⟨c, d⟩ := began
        exact ⟨⟨c, began_add d _⟩, hj, fun _ k => (by cases k), list, ⟨p, []⟩, rfl, hn, Set.mem_insert ..,
          set_self (G := κ.setting C) u.2.2.1.runs .., set_self (G := κ.setting C) u.2.1.runs .., rfl⟩)
    exact fin
  · simp only [if_neg a, lawWith, pure, PMF.pure_map, PMF.pure_bind]
    refine .pure (.inl ⟨rfl, ?_⟩)
    refine finish (h.core.set (r := .stopped) (w := u.1) rfl subset_rfl dr np)
      (rest.move rfl rfl rfl subset_rfl (set_passed np) fun i' ν' k => ⟨set_ne (G := κ.setting C) u.2.2.1.runs _ k, rfl⟩)
      (by simp only [Option.elim, Front.put, h.core.state]) (fun _ _ _ => by rfl) (by exact h.core.alike.both i n (.inr (.old _)) _ _)
      (.inr ⟨_, _, rfl⟩) (by exact h.core.tables) (fun m => moved_ne _ _ _ _) (fun _ k => by cases k) ?_
    rw [moved_self]
    obtain ⟨c, d⟩ := began
    exact ⟨⟨c, began_add d _⟩, hj, fun _ k => (by cases k), rfl⟩
end Pingo.Game.Engine
