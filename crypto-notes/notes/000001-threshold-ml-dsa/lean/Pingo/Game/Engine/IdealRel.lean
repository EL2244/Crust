import Pingo.Game.Engine.IdealHosts
import Pingo.Engine.Proof.Struct
/-! The relation between the two sides of the link from the ideal world. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}
open Pingo.Engine.Proof (Both host eager set_ne set_self)

/-- What is fixed along the run: tapes, pages, hidden bits and fair bits. -/
structure Fixed (κ : Arith Γ) (C : Finset (Party Γ)) where
  T : Tapes Γ
  S : κ.Pages
  b : Dig → Finset (Party Γ) → κ.bare.Bits
  ρ : Engine.Proof.Fairs (κ.setting C)

/-- The known streams. -/
abbrev Fixed.known (φ : Fixed κ C) : (κ.setting C).Table := κ.table C φ.S (bitsAt κ φ.T)

/-- The part of the relation that names no run. -/
structure Base (φ : Fixed κ C) (s : Front κ) (u : World' κ C) (R : Relay κ C) (g : Config (scheme Γ)) (t : Table Γ) : Prop where
  alike : Alike s.log g.log
  bad : ∀ i, g.log.Corrupt i ↔ i ∈ C
  state : s.state = g.state
  tables : Tables u.2 s.tab t
  chain : ∀ z : κ.Chain, u.2.2.2 (.chain z.1 z.2.1 z.2.2) = R.chain z
  tapes : g.shared.tapes = mixT (κ := κ) C φ.T φ.b
  fair : g.shared.fair = fairOf φ.ρ
  hid : u.2.2.1.hid = φ.b
  known : u.2.2.1.known = some (bitsAt κ φ.T)
  known' : u.2.1.known = some φ.known
  runs : R.sim.runs = u.2.1.runs
  masked : R.sim.masked = u.2.1.masked
  log : R.sim.log = u.2.1.log
  one : ∀ x y p, (x, p) ∈ u.1.names → (y, p) ∈ u.1.names → x = y
  bits : ∀ x p, (x, p) ∈ u.1.names → Agree (G := κ.setting C) (κ.lay x.1) (R.bits p) (bitsAt κ φ.T p)
  pool : ∀ x p, (x, p) ∈ u.1.names → ∃ P, u.2.2.1.pools p = some P ∧ P.lay = κ.lay x.1 ∧
    P.coins = (fun a => (Γ.circuit.coin (φ.ρ p a) : ℤ)) ∧ P.started = R.started p ∧ P.digest = R.named p
  empty : ∀ p, (¬ ∃ x, (x, p) ∈ u.1.names) → u.2.2.1.pools p = none ∧ R.started p = ∅ ∧ R.named p = none
  started : ∀ x p i, (x, p) ∈ u.1.names → i ∈ R.started p → g.shared.started p x.1 i
  passed : ∀ p L i, g.shared.passed p L i ≠ none → ∃ list, ((L, list), p) ∈ u.1.names ∧
    ∀ j, L.S j = i → ∃ o, u.2.2.1.runs i (list j) = .passed p o
  drawn : ∀ i ν, u.2.2.1.runs i ν ≠ .unused → (i, ν) ∈ u.1.drawn

/-- The record of one run against its stage. -/
def Follows (u : World' κ C) (i : Party Γ) (began : Prop) (nonce : Salt) (r : Option (Seen Γ)) : Option (Run Γ) → Prop
  | none => r = none
  | some ⟨L, j, z⟩ => began ∧ L.S j = i ∧ (∀ q ∈ held z, u.2.2.1.runs.Passed q) ∧ match z with
    | .named ν => r = some ⟨L, ν, none⟩ ∧ nonce = ν ∧ u.2.2.1.runs i ν = .drawn
    | .started p => ∃ list v, r = some ⟨L, list j, some p⟩ ∧ nonce = list j ∧ ((L, list), p) ∈ u.1.names ∧
        u.2.2.1.runs i (list j) = .live (κ.lay L) j ⟨p, []⟩ ∧ u.2.1.runs i (list j) = .live (κ.lay L) j v ∧ v.pid = p
    | _ => r = none

theorem Follows.frame {u u' : World' κ C} {i : Party Γ} {began began' : Prop} {nonce r z} (h : Follows u i began nonce r z)
    (h1 : began → began') (h2 : u.1.names ⊆ u'.1.names) (h3 : ∀ q, u.2.2.1.runs.Passed q → u'.2.2.1.runs.Passed q)
    (h4 : ∀ y ∈ r, u'.2.2.1.runs i y.ν = u.2.2.1.runs i y.ν ∧ u'.2.1.runs i y.ν = u.2.1.runs i y.ν) :
    Follows u' i began' nonce r z := by
  rcases z with _ | ⟨L, j, z⟩
  · exact h
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨h1 a, b, fun q hq => h3 q (c q hq), ?_⟩
  cases z with
  | named ν => exact ⟨d.1, d.2.1, (h4 _ d.1).1.trans d.2.2⟩
  | started p =>
    obtain ⟨list, v, d1, d2, d3, d4, d5, d6⟩ := d
    exact ⟨list, v, d1, d2, h2 d3, (h4 _ d1).1.trans d4, (h4 _ d1).2.trans d5, d6⟩
  | _ => exact d

theorem Follows.used {u : World' κ C} {i : Party Γ} {began : Prop} {nonce z} {y : Seen Γ} (h : Follows u i began nonce (some y) z) :
    u.2.2.1.runs i y.ν ≠ .unused := by
  rcases z with _ | ⟨L, j, z⟩
  · cases h
  obtain ⟨-, -, -, d⟩ := h
  cases z with
  | named ν => obtain ⟨e, -, d⟩ := d; cases e; rw [d]; exact fun k => by cases k
  | started p => obtain ⟨list, v, e, -, -, d, -⟩ := d; cases e; rw [d]; exact fun k => by cases k
  | _ => cases d

/-- The records of all runs but run `n` of party `i` fit, and none of them holds the bytes `ν`. -/
structure Rest (s : Front κ) (u : World' κ C) (R : Relay κ C) (g : Config (scheme Γ)) (i : Party Γ) (n : ℕ) (ν : Option Salt) :
    Prop where
  run : ∀ i' n', ¬ (i' = i ∧ n' = n) →
    Follows u i' (∃ c, g.log.Started i' n' c) (s.nonce i' n') (R.run i' n') ((g.state i').desk.pool n')
  apart : ∀ i' a b, ¬ (i' = i ∧ a = n) → ¬ (i' = i ∧ b = n) → ∀ y ∈ R.run i' a, ∀ y' ∈ R.run i' b, y.ν = y'.ν → a = b
  own : ∀ m, m ≠ n → ∀ y ∈ R.run i m, some y.ν ≠ ν

/-- The relation. -/
structure Rel (φ : Fixed κ C) (s : Front κ) (u : World' κ C) (R : Relay κ C) (g : Config (scheme Γ)) (t : Table Γ) : Prop where
  core : Base φ s u R g t
  run : ∀ i n, Follows u i (∃ c, g.log.Started i n c) (s.nonce i n) (R.run i n) ((g.state i).desk.pool n)
  apart : ∀ i a b, ∀ y ∈ R.run i a, ∀ y' ∈ R.run i b, y.ν = y'.ν → a = b

variable {φ : Fixed κ C} {s : Front κ} {u u' : World' κ C} {R R' : Relay κ C} {g : Config (scheme Γ)} {t : Table Γ}
  {i : Party Γ} {n : ℕ}

theorem Rel.rest (h : Rel φ s u R g t) (i : Party Γ) (n : ℕ) : Rest s u R g i n ((R.run i n).map (·.ν)) :=
  ⟨fun i' n' _ => h.run i' n', fun i' a b _ _ => h.apart i' a b, fun m ne y hy e => by
    obtain ⟨y', a, b⟩ := Option.map_eq_some_iff.1 e.symm
    exact ne (h.apart i m n y hy y' a b.symm)⟩

/-- The engine's world moves at the bytes `ν` of party `i` alone. -/
theorem Rest.move {ν : Salt} (h : Rest s u R g i n (some ν)) {g' : Config (scheme Γ)} (e : R'.run = R.run) (e1 : g'.log = g.log)
    (e2 : g'.state = g.state) (h2 : u.1.names ⊆ u'.1.names) (h3 : ∀ q, u.2.2.1.runs.Passed q → u'.2.2.1.runs.Passed q)
    (h4 : ∀ i' ν', ¬ (i' = i ∧ ν' = ν) → u'.2.2.1.runs i' ν' = u.2.2.1.runs i' ν' ∧ u'.2.1.runs i' ν' = u.2.1.runs i' ν') :
    Rest s u' R' g' i n (some ν) := by
  refine ⟨fun i' n' ne => ?_, e ▸ h.apart, e ▸ h.own⟩
  rw [e, e1, e2]
  refine (h.run i' n' ne).frame id h2 h3 fun y hy => h4 _ _ ?_
  rintro ⟨rfl, k⟩
  exact h.own n' (fun a => ne ⟨rfl, a⟩) y hy (congrArg some k)

theorem began_add {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} {w : Log S} {i n c} (h : w.Started i n c) (e : Event S) :
    (w.add e).Started i n c := let ⟨o, l, k⟩ := h; ⟨o, l, List.mem_cons_of_mem _ k⟩

theorem note_self (R : Relay κ C) (i n) : R.note i n (R.run i n) = R := by simp [Relay.note]
theorem note_run (R : Relay κ C) (i n r) : (R.note i n r).run i n = r := by simp [Relay.note]
theorem note_ne (R : Relay κ C) {i n i' n'} (r) (ne : ¬ (i' = i ∧ n' = n)) : (R.note i n r).run i' n' = R.run i' n' := by
  by_cases a : i' = i
  · subst a; simp [Relay.note, update_of_ne fun k => ne ⟨rfl, k⟩]
  · simp [Relay.note, update_of_ne a]

/-- The end of a step of run `n` of party `i`. -/
theorem finish {ν : Option Salt} (h : Base φ s u R g t) (h' : Rest s u R g i n ν) {s' : Front κ} {x : State Γ} {w : Log (scheme Γ)}
    {t' : Table Γ} {r : Option (Seen Γ)} (e1 : s'.state = update s.state i x)
    (e2 : ∀ i' n', ¬ (i' = i ∧ n' = n) → s'.nonce i' n' = s.nonce i' n') (a : Alike s'.log w)
    (grows : w = g.log ∨ ∃ y o, w = g.log.add (.step i n y o [])) (tab : Tables u.2 s'.tab t')
    (others : ∀ m, m ≠ n → x.desk.pool m = (g.state i).desk.pool m) (hr : ∀ y ∈ r, some y.ν = ν)
    (track : Follows u i (∃ c, w.Started i n c) (s'.nonce i n) r (x.desk.pool n)) :
    Rel φ s' u (R.note i n r) ⟨w, update g.state i x, g.shared⟩ t' := by
  have mono : ∀ i n c, g.log.Started i n c → w.Started i n c := fun i n c k => by
    rcases grows with rfl | ⟨y, o, rfl⟩
    exacts [k, began_add k _]
  refine ⟨⟨a, fun c => ?_, by rw [e1, h.state], tab, h.chain, h.tapes, h.fair, h.hid, h.known, h.known', h.runs, h.masked, h.log,
    h.one, h.bits, h.pool, h.empty, h.started, h.passed, h.drawn⟩, fun i' n' => ?_, fun i' a b y hy y' hy' e => ?_⟩
  · rcases grows with rfl | ⟨y, o, rfl⟩
    exacts [h.bad c, (corrupt_add ..).trans (h.bad c)]
  · by_cases k : i' = i ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := k
      simpa only [note_run, update_self] using track
    · rw [note_ne _ _ k, e2 _ _ k]
      have : (update g.state i x i').desk.pool n' = (g.state i').desk.pool n' := by
        by_cases c : i' = i
        · subst c; rw [update_self]; exact others _ fun a => k ⟨rfl, a⟩
        · rw [update_of_ne c]
      simp only [this]
      exact (h'.run i' n' k).frame (fun ⟨c, d⟩ => ⟨c, mono _ _ _ d⟩) subset_rfl (fun _ => id) fun _ _ => ⟨rfl, rfl⟩
  · by_cases k : i' = i ∧ a = n <;> by_cases k' : i' = i ∧ b = n
    · rw [k.2, k'.2]
    · obtain ⟨rfl, rfl⟩ := k
      rw [note_run] at hy; rw [note_ne _ _ k'] at hy'
      exact absurd ((congrArg some e.symm).trans (hr y hy)) (h'.own b (fun c => k' ⟨rfl, c⟩) y' hy')
    · obtain ⟨rfl, rfl⟩ := k'
      rw [note_run] at hy'; rw [note_ne _ _ k] at hy
      exact absurd ((congrArg some e).trans (hr y' hy')) (h'.own a (fun c => k ⟨rfl, c⟩) y hy)
    · rw [note_ne _ _ k] at hy; rw [note_ne _ _ k'] at hy'
      exact h'.apart i' a b k k' y hy y' hy' e

theorem Base.func_bits (h : Base φ s u R g t) (q : Dig) : u.2.2.1.bits q = bitsAt κ g.shared.tapes q := by
  rw [h.tapes, bitsAt_mix, Func.bits, h.known, h.hid]; rfl
theorem Base.table (h : Base φ s u R g t) : u.2.1.table = φ.known := by rw [Sim.table, h.known']; rfl

/-- The results of a step of `scheme` that both sides run. -/
def Ran (s : Front κ) (u : World' κ C) (g : Config (scheme Γ)) (i : Party Γ) (n : ℕ) (y : Command (types Γ) ⊕ In Γ)
    (Z : Option (Said Γ) × State Γ → Prop) (r : (Says κ × Front κ) × World' κ C)
    (r' : Option (Says κ × List (Note (types Γ))) × Config (scheme Γ) × Table Γ) : Prop :=
  ∃ o x a a', Z (o, x) ∧ Tables u.2 a a' ∧ r = (((o, none), { s.put i x with tab := a }), u) ∧
    r' = (some ((o, none), []), ⟨g.log.add (.step i n y o []), update g.state i x, g.shared⟩, a')

theorem old_as (h : Base φ s u R g t) {y : Command (types Γ) ⊕ In Γ} {out}
    (ok : ¬ g.log.Corrupt i ∧ (y.isLeft → ∀ c, ¬ g.log.Started i n c)) {p : Code Γ (Option (Said Γ) × State Γ)} {pid Z}
    (hp : Within (Quiet pid) Z p) (hq : ∀ q ∈ pid, u.2.2.1.runs.Passed q)
    (hl : lawWith (under (leftHost φ.ρ) (inner φ.T i out)) ((g.state i).step i n y) (s.tab, u) =
      lawWith (under (leftHost φ.ρ) (inner φ.T i out)) p (s.tab, u))
    (hr : lawWith (partyHost g.log.Corrupt i) ((g.state i).step i n y) (g.shared, t) =
      lawWith (partyHost g.log.Corrupt i) p (g.shared, t)) :
    Coupled (Ran s u g i n y Z) 1 0 (lawWith (leftHost φ.ρ) (s.old C φ.T i n y out) u)
      (lawWith (gameHost Γ) (Relay.hand (κ := κ) i n y) (g, t)) := by
  simp only [Front.old, Relay.hand, makes, lawWith_map, lawWith_serve, lawWith_call, game_step ok, PMF.map_comp, h.state, hl, hr]
  refine cmap (quiet_run hp (h.tapes.trans (by rw [h.hid])) h.func_bits hq h.tables) ?_
  rintro ⟨⟨o, x⟩, a, u'⟩ ⟨_, z, a'⟩ ⟨⟨⟩, hz, rfl, rfl, ht⟩
  exact ⟨o, x, a, a', hz, ht, rfl, rfl⟩

theorem old_roots (h : Base φ s u R g t) (hi : i ∉ C) {L j pid} (e : (g.state i).desk.pool n = some ⟨L, j, .started pid⟩) {out}
    (ho : (g.shared.passed pid L i).map (g.shared.coins pid L, ·) = out) :
    Coupled (Ran s u g i n (.inr .roots) fun a => (∀ m, m ≠ n → a.2.desk.pool m = (g.state i).desk.pool m) ∧
        ∃ z, a.2.desk.pool n = some ⟨L, j, z⟩ ∧ (z = .ended ∨ out ≠ none ∧ held z = some pid)) 1 0
      (lawWith (leftHost φ.ρ) (s.old C φ.T i n (.inr .roots) out) u)
      (lawWith (gameHost Γ) (Relay.hand (κ := κ) i n (.inr .roots)) (g, t)) := by
  refine old_as h ⟨fun k => hi ((h.bad i).1 k), fun k => by cases k⟩
    (p := out.elim (pure (none, moved (g.state i) n L j .ended)) (rooting (g.state i) n L j pid)) (pid := none) ?_
    (fun _ k => by cases k) ?_ ?_
  · cases out with
    | none => exact ⟨fun m ne => by simp [moved, Desk.after, update_of_ne ne], .ended, by simp [moved, Desk.after], .inl rfl⟩
    | some r => exact (rooting_within _ n L j pid r).mono (fun _ => id) fun a ⟨k, z, k1, k2⟩ =>
        ⟨k, z, k1, k2.imp id fun k => ⟨by simp, k⟩⟩
  · rw [step_roots e, ask, lawWith_call_seq]
    simp only [under, inner, lawWith, PMF.pure_map, PMF.pure_bind, pure]
  · rw [step_roots e, ask, lawWith_call_seq, party_ask, PMF.pure_bind]
    simp only [Ideal.answer, Option.bind_some, ho]
end Pingo.Game.Engine
