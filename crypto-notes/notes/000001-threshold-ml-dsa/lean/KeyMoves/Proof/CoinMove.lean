import KeyMoves.Proof.RowsDefs
import KeyMoves.Proof.CoinActs

/-! # A lucky coin is rare -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k k' : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t δ : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T} {α β Sig : Type} {σ : Shift T} {ψ : Place → ℕ → T.B}

/-- Moves by amounts that read a sign of the result keep `Pre`, and from each table few of them lead into `E`. -/
theorem orbit_fixed {Γ : Type} [Fintype Γ] [Nonempty Γ] {G : Tab T β} {I} (hI : Covers I G) (δ : Γ → Sig → Pos T → Val T) (sig : β → Sig) (Pre E : β → Prop)
    (hEP : ∀ b, E b → Pre b) (keep : ∀ t b s, tabVal t G = some b → Pre b → ∃ b', tabVal (t + δ s (sig b)) G = some b' ∧ Pre b' ∧ sig b' = sig b)
    {e : ℝ} (he : 0 ≤ e) (rare : ∀ t b, tabVal t G = some b → Pre b → share Γ (fun s => ∃ b', tabVal (t + δ s (sig b)) G = some b' ∧ E b') ≤ e) :
    eager I G (fun b _ => E b) ≤ e := by
  let m (s : Γ) : Mover Sig T := ⟨fun _ => ∅, fun o _ => δ s o, fun _ _ _ h => h.elim, fun _ _ _ _ => rfl⟩
  let φ (s : Γ) (u : I → Val T) := ((tabVal (ext I u) G).map fun b => (m s).within I (sig b) u).getD u
  have hφ {s u b} (e : tabVal (ext I u) G = some b) : φ s u = (m s).within I (sig b) u := by simp [φ, e]
  have val {s u b} (e : tabVal (ext I u) G = some b) : tabVal (ext I (φ s u)) G = tabVal (ext I u + δ s (sig b)) G := by
    rw [hφ e]; exact hI _ _ ((m s).ext_within I _ u)
  refine share_orbit (fun u => ∃ b, tabVal (ext I u) G = some b ∧ Pre b) _ φ (fun u ⟨b, e, w⟩ => ⟨b, e, hEP _ w⟩)
    (fun s u ⟨b, e, p⟩ => (keep _ b s e p).imp fun _ h => ⟨(val e).trans h.1, h.2.1⟩) ?_ he ?_
  · rintro s u u' ⟨b, e, p⟩ ⟨b', e', p'⟩ same
    obtain ⟨c, h1, -, h2⟩ := keep _ b s e p
    obtain ⟨c', h1', -, h2'⟩ := keep _ b' s e' p'
    obtain rfl : c = c' := by rw [← val e, same, val e', h1'] at h1; exact (Option.some.inj h1).symm
    rw [hφ e, hφ e', ← h2, ← h2'] at same
    exact (m s).within_injective I _ same
  · rintro u ⟨b, e, p⟩
    exact (share_mono fun s ⟨c, h1, w⟩ => ⟨c, (val e).symm.trans h1, w⟩).trans (rare _ b e p)

/-- A move that keeps the keys and meets the condition of each act keeps the course. -/
theorem course_moved {A : Environment T α} {b} (e : tabVal t (course D C A) = some b) (key : σ.key = 0)
    (h : ∀ s pre x, At D C b.2.1.2 t b.2.1.1 (b.2.2.map (·.2.1)) s pre x → Compat D C σ b.2.1.2 t δ s x) :
    ∃ b', tabVal (t + δ) (course D C A) = some b' ∧ b'.1 = b.1 ∧ statesOf b' = (statesOf b).map (·.shift σ) := by
  obtain ⟨xs, a, a₁, -, a₂⟩ := course_val e
  obtain ⟨c₁, c₂⟩ := real_shift (σ := σ) (δ := δ) (xs := xs) fun x ys hy => let ⟨_, H⟩ := at_states hy (a₁ ▸ a₂.symm); h _ _ _ H
  have same : keysAfter D C (t + δ) xs = b.2.1.2 := by rw [a₁, keysAfter_eq, keysAfter_eq]
  rw [key, add_zero] at c₁ c₂
  rw [a] at e
  refine ⟨_, follow real_keyed_hosts real_keyed_hosts e ?_, rfl, ?_⟩
  · rw [(keyed_real _ List.suffix_rfl).2, (keyed_real _ List.suffix_rfl).2, same, ← a₁, c₂]
  · rw [statesOf_history _ _ List.suffix_rfl, same, c₁, a₂, a₁]
theorem course_trace {A : Environment T α} {b} (e : tabVal t (course D C A) = some b) : Trace D C b.2.1.2 (statesOf b) := by
  obtain ⟨xs, -, a₁, -, a₂⟩ := course_val e
  rw [a₁, a₂]; exact (states_on ..).trace

theorem was_shift : Was (tr.map (·.shift σ)) p n r ↔ ∃ r', Was tr p n r' ∧ r = r'.shift σ p n := by
  simp only [Was, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, e⟩
    obtain ⟨r', a, b⟩ := Option.map_eq_some_iff.1 e
    exact ⟨r', ⟨s, hs, a⟩, b.symm⟩
  · rintro ⟨r', ⟨s, hs, a⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, Option.map_eq_some_iff.2 ⟨r', a, rfl⟩⟩
theorem Unopened.shift (h : Unopened D st tr p n r old new) : Unopened D (st.shift σ) (tr.map (·.shift σ)) p n (r.shift σ p n) old new where
  run := Option.map_eq_some_iff.2 ⟨r, h.run, rfl⟩
  step := h.step
  rows := h.rows
  all l a b := let ⟨r', q, m, w, c⟩ := h.all l a b; ⟨_, q, m, (was_shift (tr := st :: tr)).2 ⟨r', w, rfl⟩, c⟩
  first q m r' w := by obtain ⟨r₀, w₀, rfl⟩ := (was_shift (tr := st :: tr)).1 w; exact h.first q m r₀ w₀
  shut := h.shut
theorem dealtPart_shift (hH : Injective D.H) (h : Trace D C k tr) (h' : Trace D C k' (tr.map (·.shift { share := ψ }))) (rid l) :
    dealtPart (tr.map (·.shift { share := ψ })) rid l (·.mask) 0 = dealtPart tr rid l (·.mask) 0 ∧
    dealtPart (tr.map (·.shift { share := ψ })) rid l (·.row) [] = dealtPart tr rid l (·.row) [] := by
  by_cases e : ∃ r, Dealt tr rid l r
  · obtain ⟨r, p, n, w, c⟩ := e
    obtain ⟨a, -, b⟩ := h.dealtPart_eq hH ⟨p, n, w, c⟩
    obtain ⟨a', -, b'⟩ := h'.dealtPart_eq hH ⟨p, n, was_shift.2 ⟨r, w, rfl⟩, c⟩
    rw [a, b, a', b']
    exact ⟨by simp [Run.shift], List.ext_getElem (by simp [Run.shift]) fun i _ _ => by simp [Run.shift]⟩
  · have e' : ¬ ∃ r, Dealt (tr.map (·.shift { share := ψ })) rid l r := fun ⟨_, p, n, w, c⟩ => by
      obtain ⟨r, w₀, rfl⟩ := was_shift.1 w; exact e ⟨r, p, n, w₀, c⟩
    simp only [dealtPart, dif_neg e, dif_neg e', and_self]

/-- The move of the coin under one name. -/
def coinAt (rid : T.Name) (v : T.B) (x : T.Name) : T.B := if x = rid then v else 0
theorem Unopened.closed (hH : Injective D.H) (h : Trace D C k (st :: tr)) (o : Unopened D st tr p n r old new) (v) : Closed (coinAt r.rid v) st tr := by
  intro q m r' w h2 z
  have e : r'.rid = r.rid := by_contra fun c => z (if_neg c)
  have := (h.same_rid hH w (.head o.run) h2 (by have := o.step; omega) e).1
  exact ⟨e ▸ o.shut, ⟨old, new, by simpa only [Run.Rows, this] using o.rows⟩, o.first q m r' w e⟩
theorem coinOf_shift (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (o : Unopened D st tr p n r old new) (v)
    (h' : Trace D C k' ((st :: tr).map (·.shift { share := (signOf (st :: tr)).shareMove D C (coinAt r.rid v) }))) :
    coinOf D ((st :: tr).map (·.shift { share := (signOf (st :: tr)).shareMove D C (coinAt r.rid v) })) r old = coinOf D (st :: tr) r old + v := by
  have hH := hD.names
  have a : Was (st :: tr) p n r := .head o.run
  have h2 : 2 ≤ r.step := by have := o.step; omega
  have ao : old.Admissible D := o.rows.side.1 ▸ (h.fine a).sides false
  have sub := least_subset (old.f + 1) (r.sets.1 \ old.bad D)
  have card : #(least (old.f + 1) (r.sets.1 \ old.bad D)) = old.f + 1 := card_least <| by
    obtain ⟨-, -, th, -⟩ := (h.fine a).rows_task h2 o.rows
    have := le_card_sdiff (old.bad D) r.sets.1; have := ao.2; have := ao.1.le_threshold; omega
  have all : r.sets.1 ⊆ old.all := fun i hi => o.rows.side.1 ▸ (h.cast_line a h2 (l := ⟨false, i⟩) (mem_roles.2 hi)).2
  have hR := hD.rings old.setting.profile
  have one := hR.through_deg (ao.1.lines (sub.trans (sdiff_subset.trans all))).points (d := old.f) (by omega)
    (F := fun x => (D.ring old).offAt (C.plus old) x • v) ((hC.plus old ao).2.2 ▸ ((D.ring old).deg_offAt _).smul (.const 0 v)) 0
  rw [show (D.ring old).offAt (C.plus old) 0 = 1 from hR.offAt_zero (ao.1.lines (hC.plus old ao).2.1), one_smul] at one
  refine Eq.trans ?_ (congrArg (_ + ·) one)
  refine Eq.trans (Rings.through_congr _ (fun i hi => ?_) _) (Rings.through_add ..)
  obtain ⟨i₁, i₂⟩ := mem_sdiff.1 (sub hi)
  obtain ⟨r', q, m, w, c⟩ := o.all ⟨false, i⟩ (mem_roles.2 i₁) (by simpa only [Run.Good, o.rows.side.1] using i₂)
  rw [(h.dealtPart_eq hH ⟨q, m, w, c⟩).2.1, (h'.dealtPart_eq hH ⟨q, m, was_shift.2 ⟨r', w, rfl⟩, c⟩).2.1, Run.shift_high c.1]
  dsimp only
  rw [shareMove_eq hH h w (by omega), c.2.2, c.2.1, (h.same_rid hH w a (by omega) h2 c.2.1).1, o.rows.side.1, coinAt, if_pos rfl]
  rfl

theorem luckyCall_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) {A : Environment T (Option (Act T))} {I} (hI : Covers I (course D C A)) :
    eager I (course D C A) (fun b _ => LuckyCall D b.1 b.2.1.1 (b.2.2.map (·.2.1))) ≤ 128 ^ 2 * e₁ := by
  have hH := hD.names
  let name (y : Sign T × Option (Act T)) : T.Name := match y.2 with | some (.openCoin p n _) => (y.1.role D p n).1 | _ => D.H .none
  let δ (v : T.B) (y : Sign T × Option (Act T)) := y.1.coinDelta D C (coinAt (name y) v)
  have moved {t b p n hash r old new} (e : tabVal t (course D C A) = some b) (x : b.1 = some (.openCoin p n hash))
      (o : Unopened D b.2.1.1 (b.2.2.map (·.2.1)) p n r old new) (v) : ∃ b', tabVal (t + δ v (signOf (statesOf b), b.1)) (course D C A) = some b' ∧
        b'.1 = b.1 ∧ statesOf b' = (statesOf b).map (·.shift { share := (signOf (statesOf b)).shareMove D C (coinAt r.rid v) }) := by
    have : name (signOf (statesOf b), b.1) = r.rid := by
      simp only [name, x, role_eq (course_trace e) (.head o.run) (by have := o.step; omega)]
    simp only [δ, this]
    exact course_moved e rfl fun s pre x H => coin_compat hD hC (o.closed hH H.trace v) H
  refine orbit_fixed hI δ (fun b => (signOf (statesOf b), b.1))
    (fun b => ∃ p n hash r old new, b.1 = some (.openCoin p n hash) ∧ Unopened D b.2.1.1 (b.2.2.map (·.2.1)) p n r old new) _
    (fun b ⟨p, n, hash, r, old, new, x, o, _⟩ => ⟨p, n, hash, r, old, new, x, o⟩) ?_ (mul_nonneg (by positivity) (hD.rings (D.home 0).1.profile).errors.1) ?_
  · rintro t b v e ⟨p, n, hash, r, old, new, x, o⟩
    obtain ⟨b', e', a, c⟩ := moved e x o v
    obtain ⟨c₁, c₂⟩ := List.cons.inj c
    exact ⟨b', e', ⟨p, n, hash, _, old, new, a.trans x, by rw [c₁, c₂]; exact o.shift⟩, Prod.ext (by rw [c]; exact signOf_shift ..) a⟩
  · rintro t b e ⟨p, n, hash, r, old, new, x, o⟩
    have h := course_trace e
    have an : new.Admissible D := o.rows.side.2 ▸ (h.fine (.head o.run)).sides true
    refine le_trans (share_mono ?_) ((standOf b.2.1.1 (b.2.2.map (·.2.1)) r old new hash).lucky_rare hD an.1 (coinOf D (statesOf b) r old))
    rintro v ⟨b', e', p', n', hash', r', old', new', x', o', lucky⟩
    obtain ⟨b'', e'', a, c⟩ := moved e x o v
    cases e'.symm.trans e''
    cases x.symm.trans (a.symm.trans x')
    have h' := c ▸ course_trace e'
    obtain ⟨c₁, c₂⟩ := List.cons.inj c
    rw [c₁, c₂] at o' lucky
    cases o'.run.symm.trans o.shift.run
    obtain ⟨rfl, rfl⟩ := o'.rows.unique o.shift.rows
    have := coinOf_shift hD hC h o v h'
    convert lucky using 1
    · simp only [standOf]
      congr 1
      · funext i; exact (dealtPart_shift hH h h' ..).1.symm
      · funext j; exact (dealtPart_shift hH h h' ..).2.symm
      · funext j u; cases hash j u <;> simp only [State.under, share_bound]
    · exact this.symm

end KeyMoves
