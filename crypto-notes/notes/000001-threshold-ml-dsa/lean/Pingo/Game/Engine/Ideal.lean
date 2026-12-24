import Pingo.Game.Engine.IdealEngine
/-! From the ideal world of Theorem C to the protocol with ideal coins. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
open Pingo.Engine.Proof (Both host eager ideal_eq_eager)
variable {φ : Fixed κ C} {s : Front κ} {u : World' κ C} {R : Relay κ C} {g : Config (scheme Γ)} {t : Table Γ} {i : Party Γ} {n : ℕ}

theorem left_last {T} {y : Inbound κ} (h1 : ∀ l L j ν, y = .old (.coins l) → (s.state i).desk.pool n ≠ some ⟨L, j, .named ν⟩)
    (h2 : ∀ L j p, (s.state i).desk.pool n = some ⟨L, j, .started p⟩ → ∃ x, y = .old x) :
    s.step C T i n (.inr y) = s.old C T i n (.inr y.plain) none := by
  simp only [Front.step]
  split
  · next e => exact absurd e (h1 _ _ _ _ rfl)
  · next e => obtain ⟨x, k⟩ := h2 _ _ _ e; cases k
  · next e => obtain ⟨x, k⟩ := h2 _ _ _ e; cases k
  · rfl

theorem right_last {S} {y : Inbound κ} (h1 : ∀ l L ν, y = .old (.coins l) → R.run i n ≠ some ⟨L, ν, none⟩)
    (h2 : ∀ L ν p, R.run i n = some ⟨L, ν, some p⟩ → ∃ x, y = .old x) : Relay.move S (.step i n (.inr y)) R =
      (·, if y.plain.block = none then R.note i n none else R) <$> Relay.hand i n (.inr y.plain) := by
  simp only [Relay.move]
  split
  · next e => exact absurd e (h1 _ _ _ rfl)
  · next e => obtain ⟨x, k⟩ := h2 _ _ _ e; cases k
  · next e => obtain ⟨x, k⟩ := h2 _ _ _ e; cases k
  · rfl

theorem Rel.record (h : Rel φ s u R g t) {L ν q} (e : R.run i n = some ⟨L, ν, q⟩) :
    ∃ j, (g.state i).desk.pool n = some ⟨L, j, q.elim (.named ν) .started⟩ := by
  have := h.run i n
  rw [e] at this
  rcases k : (g.state i).desk.pool n with _ | ⟨L', j, z⟩ <;> rw [k] at this
  · cases this
  · obtain ⟨-, -, -, d⟩ := this
    cases z with
    | named ν' => cases d.1; exact ⟨j, rfl⟩
    | started p => obtain ⟨_, _, d, -⟩ := d; cases d; exact ⟨j, rfl⟩
    | _ => cases d

theorem message_step (h : Rel φ s u R g t) (hi : i ∉ C) (y : Inbound κ) :
    Coupled (Stepped φ s i n (.inr y)) 1 0 (lawWith (leftHost φ.ρ) (s.step C φ.T i n (.inr y)) u)
      (lawWith (gameHost Γ) (Relay.move φ.S (.step i n (.inr y)) R) (g, t)) := by
  by_cases a : ∃ l L j ν, y = .old (.coins l) ∧ (g.state i).desk.pool n = some ⟨L, j, .named ν⟩
  · obtain ⟨l, L, j, ν, rfl, e⟩ := a
    exact coins_step h hi e l
  by_cases b : ∃ L j p, (g.state i).desk.pool n = some ⟨L, j, .started p⟩ ∧ ¬ ∃ x, y = .old x
  · obtain ⟨L, j, p, e, b⟩ := b
    obtain ⟨list, v, k⟩ := h.running e
    cases y with
    | old x => exact absurd ⟨x, rfl⟩ b
    | reply m => exact reply_step h hi k m
    | verdict m => exact verdict_step h hi k m
  have b' : ∀ L j p, (g.state i).desk.pool n = some ⟨L, j, .started p⟩ → ∃ x, y = .old x := fun L j p e => by
    by_contra c; exact b ⟨L, j, p, e, c⟩
  rw [left_last (fun l L j ν c e => a ⟨l, L, j, ν, c, h.core.state ▸ e⟩) fun L j p e => b' L j p (h.core.state ▸ e),
    right_last (fun l L ν c e => let ⟨j, k⟩ := h.record e; a ⟨l, L, j, ν, c, k⟩) fun L ν p e => let ⟨j, k⟩ := h.record e; b' L j p k]
  by_cases sp : Special (g.state i) i n (.inr y.plain)
  · cases e : y.plain with
    | coins l =>
      rw [e] at sp
      obtain ⟨L, j, ν, k⟩ := sp
      refine absurd ⟨l, L, j, ν, ?_, k⟩ a
      cases y <;> cases e; rfl
    | roots =>
      rw [e] at sp
      obtain ⟨L, j, p, c⟩ := sp
      obtain ⟨list, v, k⟩ := h.running c
      exact roots_step h.core (k.rest h) hi c k.began k.place (by rw [h.core.unpassed k.name k.place k.func]; rfl)
        (fun z => absurd rfl z) e
    | _ => rw [e] at sp; exact sp.elim
  · exact last_step h hi y sp

theorem Rel.tables (h : Rel φ s u R g t) {u' R' s' t'} (c : Base φ s' u' R' g t') (e : s'.nonce = s.nonce) (e1 : u'.1 = u.1)
    (e2 : u'.2.2.1 = u.2.2.1) (e3 : u'.2.1 = u.2.1) (e4 : R'.run = R.run) : Rel φ s' u' R' g t' :=
  ⟨c, fun i n => by
    rw [e, e4]
    exact (h.run i n).frame id (e1 ▸ subset_rfl) (fun _ => e2 ▸ id) fun _ _ => ⟨by rw [e2], by rw [e3]⟩, e4 ▸ h.apart⟩

/-- Only honest parties have started runs. -/
def Starts (C : Finset (Party Γ)) (b : Config (scheme Γ) × Table Γ) : Prop :=
  (∀ i, b.1.log.Corrupt i ↔ i ∈ C) ∧ ∀ i n c, b.1.log.Started i n c → i ∉ C

theorem Starts.step (x : Move (scheme Γ)) (b) (h : Starts C b) : ∀ r ∈ (gameHost Γ x b).support, Starts C r.2 := by
  obtain ⟨g, t⟩ := b
  intro r hr
  cases x with
  | oracle z => rw [game_oracle] at hr; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact h
  | corrupt i => rw [game_corrupt] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | ideal c y => rw [game_ideal] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; split_ifs <;> exact h
  | step i n y =>
    by_cases ok : ¬ g.log.Corrupt i ∧ (y.isLeft → ∀ c, ¬ g.log.Started i n c)
    · rw [game_step ok] at hr
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨fun c => (corrupt_add ..).trans (h.1 c), fun i' n' c ⟨o, l, k⟩ => ?_⟩
      rcases List.mem_cons.1 k with k | k
      · cases k; exact fun z => ok.1 ((h.1 _).2 z)
      · exact h.2 _ _ _ ⟨o, l, k⟩
    · rw [game_refused ok] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h

theorem with_right {α β : Type} {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') {Q : β → Prop}
    (h : ∀ b ∈ p'.support, Q b) : Coupled (fun a b => Rel a b ∧ Q b) 1 0 p p' := fun F F' h1 hF => by
  refine (c F (fun b => if Q b then F' b else 1) h1 fun a b r => ?_).trans (le_of_eq ?_)
  · split_ifs with k
    exacts [hF a b ⟨r, k⟩, h1 a]
  · rw [mean_congr _ fun b hb => if_pos (h b hb)]

/-- The relation of the link. -/
def Link (φ : Fixed κ C) (a : Front κ × World' κ C) (b : Relay κ C × Config (scheme Γ) × Table Γ) : Prop :=
  Rel φ a.1 a.2 b.1 b.2.1 b.2.2 ∧ Starts C b.2

theorem hand_refused {y : Command (types Γ) ⊕ In Γ} (no : ¬ (¬ g.log.Corrupt i ∧ (y.isLeft → ∀ c, ¬ g.log.Started i n c))) :
    lawWith (gameHost Γ) (Relay.hand (κ := κ) i n y) (g, t) = .pure (none, g, t) := by
  simp only [Relay.hand, makes, lawWith_map, lawWith_call, game_refused no, PMF.pure_map, Option.map_none]

theorem move_coupled (x : Move (whole κ)) (a b) (h : Link φ a b) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Link φ r.2 r'.2) ∨ r.2.2.1.bad) 1 0
      (under (leftHost φ.ρ) (Front.move C φ.T φ.S) x a) (under (gameHost Γ) (Relay.move φ.S) x b) := by
  obtain ⟨s, u⟩ := a
  obtain ⟨R, g, t⟩ := b
  obtain ⟨h, hc⟩ := h
  dsimp only at h hc
  unfold under
  cases x with
  | corrupt i =>
    simp only [Front.move, Relay.move, makes, lawWith_map, lawWith_call, game_corrupt, lawWith, pure, PMF.pure_map]
    exact .pure (.inl ⟨rfl, h, hc⟩)
  | ideal c y =>
    cases y with
    | page A p =>
      simp only [Front.move, Relay.move, lawWith, pure, PMF.pure_map]
      exact .pure (.inl ⟨rfl, h, hc⟩)
    | cell A y =>
      simp only [Front.move, Relay.move, makes, lawWith_map, lawWith_call, game_ideal, lawWith, pure, PMF.pure_map, h.core.bad]
      split_ifs with k
      · refine .pure (.inl ⟨congrArg some ?_, h, hc⟩)
        simp only [Read.answer, Ideal.answer]
        split_ifs with k'
        · obtain ⟨l, k1, k2⟩ := k'
          rw [h.core.tapes, mixT_known (disjoint_left.not.2 fun z => z k2 (k l k1))]
        · rfl
      · exact .pure (.inl ⟨rfl, h, hc⟩)
  | oracle z =>
    rcases z with z | z
    · by_cases k : ∃ x, z = poolAt x
      · obtain ⟨x, rfl⟩ := k
        have e : lawWith (leftHost φ.ρ) (s.oracle C (.inl (poolAt x))) u =
            (leftHost φ.ρ (.hash (.name x)) u).map fun r => ((r.1, s), r.2) :=
          (lawWith_map _ _ _).trans (congrArg _ (lawWith_call (h := leftHost φ.ρ) (.hash (.name x)) u))
        simp only [Front.move, e, Relay.move, makes, lawWith_map, lawWith_call, game_oracle, watched, host, PMF.map_comp]
        erw [PMF.map_comp]
        refine cmap (name_coupled h.core x) ?_
        rintro ⟨p, tb⟩ ⟨p', t'⟩ ⟨e1, e2, e3⟩
        dsimp only at e1 e2 e3
        subst e1 e2 e3
        exact .inl ⟨rfl, h.tables (h.core.name x p) rfl rfl rfl rfl rfl, hc⟩
      · have e : s.oracle C (.inl z) = (fun a => (a.1, { s with tab := a.2 })) <$> sample (ro (laws Γ) z s.tab) := by
          rw [Front.oracle]
          exact fun L l e => k ⟨(L, l), e⟩
        simp only [Front.move, e, Relay.move, makes, lawWith_map, lawWith_call, lawWith_sample, game_oracle, PMF.map_comp]
        refine cmap (h.core.tables.ro fun x e => k ⟨x, e⟩) fun r r' e => .inl ⟨e.1, h.tables ?_ rfl rfl rfl rfl rfl, hc⟩
        exact { h.core with tables := e.2 }
    · simp only [Front.move, Front.oracle, Relay.move, asks, lawWith_map, lawWith_call, watched, host, PMF.map_comp]
      refine cmap (link_coupled h.core z (g, t)) ?_
      rintro ⟨y, tb⟩ _ ⟨e, rfl⟩
      dsimp only at e
      subst e
      exact .inl ⟨rfl, h.tables (h.core.link z y) rfl rfl rfl rfl rfl, hc⟩
  | step i n x =>
    simp only [Front.move, h.core.alike.started]
    split_ifs with ok
    · have : Coupled (Stepped φ s i n x) 1 0 (lawWith (leftHost φ.ρ) (s.step C φ.T i n x) u)
          (lawWith (gameHost Γ) (Relay.move φ.S (.step i n x) R) (g, t)) := by
        cases x with
        | inl c => exact command_step h ok.1 c (ok.2 rfl)
        | inr y => exact message_step h ok.1 y
      rw [lawWith_map, PMF.map_comp]
      refine cmap (with_right this (lawWith_inv Starts.step _ hc)) fun r r' k => ?_
      exact k.1.imp (fun a => ⟨a.1.symm, a.2, k.2⟩) id
    · have no : ∀ y : Command (types Γ) ⊕ In Γ, y.isLeft = x.isLeft →
          lawWith (gameHost Γ) (Relay.hand (κ := κ) i n y) (g, t) = .pure (none, g, t) := fun y e =>
        hand_refused fun k => ok ⟨fun c => k.1 ((h.core.bad i).2 c), e ▸ k.2⟩
      cases x with
      | inl c =>
        simp only [Relay.move, lawWith_seq, no (.inl c) rfl, PMF.pure_bind, lawWith, pure, PMF.pure_map]
        refine .pure (.inl ⟨rfl, ?_, hc⟩)
        convert h using 1
      | inr y =>
        have hi : i ∈ C := by by_contra c; exact ok ⟨c, fun k => by cases k⟩
        have rn : R.run i n = none := by
          have := h.run i n
          rcases e : (g.state i).desk.pool n with _ | ⟨L, j, z⟩ <;> rw [e] at this
          · exact this
          · obtain ⟨c, k⟩ := this.1; exact absurd hi (hc.2 _ _ _ k)
        rw [right_last (fun _ _ _ _ e => by rw [rn] at e; cases e) fun _ _ _ e => by rw [rn] at e; cases e]
        simp only [lawWith_map, no (.inr y.plain) rfl, lawWith, pure, PMF.pure_map]
        refine .pure (.inl ⟨rfl, ?_, hc⟩)
        rwa [← rn, note_self, ite_self]

theorem bad_stays (c : (κ.setting C).Call) (u : World' κ C) (h : u.1.bad) : ∀ r ∈ (leftHost φ.ρ c u).support, r.2.1.bad := by
  intro r hr
  obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  simp only [Watch.note]
  split <;> first | exact h | exact .inl h

/-- The first state of the engine's world, once the streams are named. -/
def Fixed.first (φ : Fixed κ C) : World' κ C :=
  ({}, { (Both.first (G := κ.setting C) φ.b).1 with known := some φ.known },
    { (Both.first (G := κ.setting C) φ.b).2.1 with known := some (bitsAt κ φ.T) }, fun _ => none)

theorem link_first (a d) : Link φ ({ log := ⟨(dealt a d).1, C.toList.map .corrupt⟩, state := (dealt a d).2 }, φ.first)
    ({}, ⟨⟨(dealt a d).1, C.toList.map .corrupt⟩, (dealt a d).2,
      ⟨mixT (κ := κ) C φ.T φ.b, fairOf φ.ρ, fun _ _ _ => False, fun _ _ _ => none⟩⟩, fun _ => none) :=
  ⟨⟨⟨Alike.first _, corrupt_first _, rfl, ⟨fun _ _ => rfl, fun _ => rfl⟩, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ k => False.elim k, fun _ _ k => False.elim k, fun _ _ k => False.elim k, fun _ _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ _ k => False.elim k, fun _ _ _ k => absurd rfl k, fun _ _ k => absurd rfl k⟩, fun _ _ => rfl,
    fun _ _ _ _ k => by cases k⟩, corrupt_first _, fun i n c ⟨o, l, k⟩ => by simp at k⟩

/-- The chance of a win against `scheme`, for a deal, tapes, fair bits and pages. -/
def wins (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) (x : Public Γ.X × (Party Γ → State Γ)) (T : Tapes Γ)
    (y : Fair Γ) (S : κ.Pages) : ℝ≥0∞ :=
  mean (lawWith (under (gameHost Γ) (Relay.move (C := C) S)) (A (x.1, fun i => if i ∈ C then some { state := x.2 i } else none))
    ({}, ⟨⟨x.1, C.toList.map .corrupt⟩, x.2, ⟨T, y, fun _ _ _ => False, fun _ _ _ => none⟩⟩, fun _ => none)) fun r =>
    mean (lawWith (ro (laws Γ)) ((model (scheme Γ)).unapproved 4 r.1 r.2.2.1) r.2.2.2) fun y => ind y.1

theorem played_le (A : Adversary (whole κ) (Forgery (types Γ))) (a d) :
    mean (lawWith (leftHost φ.ρ) (played C A (dealt a d) φ.T φ.S) φ.first) (fun r => ind (r.1 ∧ ¬ r.2.1.bad)) ≤
      wins C A (dealt a d) (mixT (κ := κ) C φ.T φ.b) (fairOf φ.ρ) φ.S := by
  simp only [played, wins, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_sample, mean_lawWith_pure]
  refine cmean (run_left (Inv := Link φ) (Bad := fun a => a.2.1.bad) (fun x a h r hr => ?_) move_coupled _
    (link_first a d)) (fun _ => mean_ind_le_one _ _) ?_
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_inv (Inv := fun u : World' κ C => u.1.bad) bad_stays _ h y hy
  · rintro ⟨f, s, u⟩ ⟨_, R, g, t⟩ (⟨rfl, h, -⟩ | k)
    · simp only [Model.unapproved, Model.forged, Model.valid, mean_lawWith_seq, mean_lawWith_pure]
      refine cmean (run_within (Inv := Tables u.2) (verify_within g.log.pub _ _ _) (fun y hy _ _ k => k.ro hy) h.core.tables)
        (fun _ => ind_le_one _) fun r r' k => ind_mono fun z => ?_
      have := (h.core.alike.counts f).1 z.1.2
      exact ⟨⟨k.1 ▸ z.1.1, this.1⟩, this.2⟩
    · exact (mean_le _ fun _ _ => (ind_neg fun z => z.2 k).le).trans zero_le

theorem reorder {B P X D T : Type} (b : PMF B) (p : PMF P) (x : PMF X) (d : PMF D) (t : PMF T) (f : B → P → X → D → T → ℝ≥0∞) :
    (mean b fun b => mean p fun p => mean x fun x => mean d fun d => mean t fun t => f b p x d t) =
      mean x fun x => mean d fun d => mean b fun b => mean t fun t => mean p fun p => f b p x d t := by
  simp only [mean_comm p x, mean_comm p d, mean_comm p t]
  simp only [mean_comm b x, mean_comm b d]

/-- A run in the ideal world against a game `G` after the set-up of `scheme` and a draw of pages. -/
theorem fromIdeal_add {G : Public Γ.X × (Party Γ → State Γ) × Ideal Γ → κ.Pages → Prog (Ora Γ) Ora.Ans Prop} {play : Play κ C} {ε}
    (h : ∀ (φ : Fixed κ C) a d, mean (lawWith (leftHost φ.ρ) (play (dealt a d) φ.T φ.S) φ.first) (fun r => ind (r.1 ∧ ¬ r.2.1.bad)) ≤
      mean (lawWith (ro (laws Γ)) (G ((dealt a d).1, (dealt a d).2,
        ⟨mixT (κ := κ) C φ.T φ.b, fairOf φ.ρ, fun _ _ _ => False, fun _ _ _ => none⟩) φ.S) fun _ => none) (fun r => ind r.1) + ε) :
    (mean (((κ.setting C).ideal Γ.circuit.law).law (front C play)) fun r => ind (r.1 ∧ ¬ r.2.bad)) ≤
      ENNReal.ofReal ((rom Γ).Pr ((scheme Γ).setup >>= fun z => sample (unif κ.Pages) >>= G z)) + ε := by
  rw [show Γ.circuit.law = (κ.setting C).circ.law from rfl, ideal_eq_eager, Env.ofReal_pr, Env.law_true]
  simp only [mean_bind, mean_map, front, mean_lawWith_serve, under_watch, mean_lawWith_sample_seq, asks, mean_lawWith_call_seq,
    watched, host, mean_pure]
  simp only [rom, Env.random, mean_pure, bind_assoc, mean_lawWith_sample_seq, pure_bind]
  refine le_trans (mean_mono _ fun b _ => mean_mono _ fun ρ _ => mean_mono _ fun a _ => mean_mono _ fun d _ => mean_mono _ fun T _ =>
    mean_mono _ fun S _ => h ⟨T, S, b, ρ⟩ a d) (le_of_eq ?_)
  simp only [mean_add_const]
  refine congrArg (· + ε) ?_
  rw [reorder]
  refine mean_congr _ fun a _ => mean_congr _ fun d _ => ?_
  let W (T : Tapes Γ) (y : Fair Γ) := mean (unif κ.Pages) fun S => mean (lawWith (ro (laws Γ))
    (G ((dealt a d).1, (dealt a d).2, ⟨T, y, fun _ _ _ => False, fun _ _ _ => none⟩) S) fun _ => none) fun r => ind r.1
  refine Eq.trans (mean_congr _ fun b _ => mean_congr _ fun T _ => @mean_fair Γ κ C (_) (W (mixT (κ := κ) C T b))) ?_
  refine Eq.trans (@mean_mix_ideal Γ κ C (_) fun T => mean (unif (Fair Γ)) (W T)) ?_
  exact mean_congr _ fun T _ => mean_congr _ fun y _ => mean_congr _ fun S _ => rfl
theorem fromIdeal_of {G : Public Γ.X × (Party Γ → State Γ) × Ideal Γ → κ.Pages → Prog (Ora Γ) Ora.Ans Prop} {play : Play κ C}
    (h : ∀ (φ : Fixed κ C) a d, mean (lawWith (leftHost φ.ρ) (play (dealt a d) φ.T φ.S) φ.first) (fun r => ind (r.1 ∧ ¬ r.2.1.bad)) ≤
      mean (lawWith (ro (laws Γ)) (G ((dealt a d).1, (dealt a d).2,
        ⟨mixT (κ := κ) C φ.T φ.b, fairOf φ.ρ, fun _ _ _ => False, fun _ _ _ => none⟩) φ.S) fun _ => none) fun r => ind r.1) :
    (mean (((κ.setting C).ideal Γ.circuit.law).law (front C play)) fun r => ind (r.1 ∧ ¬ r.2.bad)) ≤
      ENNReal.ofReal ((rom Γ).Pr ((scheme Γ).setup >>= fun z => sample (unif κ.Pages) >>= G z)) :=
  (fromIdeal_add (ε := 0) fun φ a d => (h φ a d).trans le_self_add).trans_eq (add_zero _)

theorem fromIdeal (A : Adversary (whole κ) (Forgery (types Γ))) :
    (mean (((κ.setting C).ideal Γ.circuit.law).law (front C (played C A))) fun r => ind (r.1 ∧ ¬ r.2.bad)) ≤
      ENNReal.ofReal (forgery Γ C (relay C A)) := by
  simp only [forgery, Model.adv, Model.game, Model.play, relay, bind_assoc, serve_seq, serve_sample, bind_map_left]
  refine fromIdeal_of (G := fun z S => (Prod.fst <$> (A (z.1, fun i => (if i ∈ C then some (z.2.1 i) else none).map
    fun x => { state := x })).serve (Relay.move (C := C) S) {}).serve (model (scheme Γ)).answer
      ⟨⟨z.1, C.toList.map .corrupt⟩, z.2.1, z.2.2⟩ >>= fun r => (model (scheme Γ)).unapproved 4 r.1 r.2)
    fun φ a d => (played_le A a d).trans (le_of_eq ?_)
  simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_map]
  simp only [wins, dealt, gameHost, apply_ite (Option.map _), Option.map_some, Option.map_none]
end Pingo.Game.Engine
