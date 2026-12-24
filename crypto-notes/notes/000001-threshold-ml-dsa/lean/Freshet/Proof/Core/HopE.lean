import Freshet.Proof.Core.HopB
import Freshet.Proof.Core.Counts
/-! # The game that reads `H` at showing, against the reduction's game

The reduction's game runs the adversary against the reductions' host, itself run by the signer of `ShortLived`. Written as
one host on both states, it draws what the game on `W` draws, in the same order: the dummy message, the nonce, `H` at the
key, `H` at the slot's digest input and at its point (the private answers of the game on `W`), and `H` at the first 48
bytes of the latter. The two agree call by call until the game on `W` meets a bad state: a hidden point that `H` had
answered, two slots with one hidden point, or a load of challenges beyond the budget. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The reductions' host, run by the signer of `ShortLived`, as one host on both states. -/
def comp (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (u : Sim × ShortLived.State S) :
    Prg (x.Reply × (Sim × ShortLived.State S)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (simHost a o₀ none x u.1).serve (ShortLived.step S a) u.2

/-- The reductions' first state. -/
def Sim.start : Sim := ⟨fun _ => none, fun _ => none, none, fun _ => none, false⟩

/-- The reduction's output. -/
def outOf (r : (Bytes × Salt × Sig) × Sim) : Bytes × List Sig :=
  if r.2.stopped then ([], []) else (formatted r.1.2.1 r.1.1, [r.1.2.2])

/-- **The reduction's game as one host on both states.** -/
theorem odds_short_embed (o₀ : S.Off) (𝒜 : Adversary S) :
    oddsAt (ShortLived.game S (embed o₀ 𝒜)) (fun _ => none) =
      mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
        mean (lawWith (under roH (comp a o₀)) (𝒜 a) ((Sim.start, ⟨s, none, 0, fun _ => none⟩), fun _ => none))
          fun r => oddsAt (winsWith S call a (outOf (r.1, r.2.1.1)) r.2.1.2.t r.2.1.2.sessions) r.2.2 := by
  unfold ShortLived.game
  rw [oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  unfold embed embedWith
  rw [serve_seq, serve_serve_pair]
  simp only [serve_pure, LawfulMonad.bind_assoc, bind_map_left, pure_bind]
  rw [oddsAt_serve_eq]
  rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- A slot of the game on `W` and the reductions' slot that agree. -/
def SimSlotRel (k : ℕ) : Option WSlot → Option SimSlot → Prop
  | none, none => True
  | some e, some se => se.inShort = some k ∧ se.hidden = [e.inp, e.pt] ∧ e.v = some se.v ∧ se.bound = e.bound ∧
      se.answered = e.answered
  | _, _ => False
/-- A slot of the game on `W` and the session of `ShortLived` that agree: the challenge is read from `H` at the first 48
bytes of the slot's value. -/
def SessRel (T : Tb) : Option WSlot → Option ShortLived.Session → Prop
  | none, none => True
  | some e, some se => se.mu = e.muD ∧ se.y = e.y.1 ∧ se.g = e.g ∧
      ∃ v u, e.v = some v ∧ T (take 48 v) = some u ∧ se.c = sampleInBall u ∧
        (e.bound = none → e.u = none) ∧ (e.bound.isSome → e.u = some u)
  | _, _ => False

/-- The game on `W` and the reduction's game agree: the same written values, own answers, key and share, slots and
sessions that agree, and `H` below equal to `H` in the game on `W` except at hidden points, where it holds the private
answers, which `H` in the game on `W` has not answered. -/
def RelE (w : W) (T : Tb) (sim : Sim) (sk : ShortLived.State S) (T' : Tb) : Prop :=
  sim.table = w.table ∧ sim.own = w.own ∧ sim.t = w.t ∧ sim.stopped = false ∧ (∀ k, SimSlotRel k (w.slots k) (sim.slots k)) ∧
  sk.s = w.s ∧ sk.t = w.t ∧ sk.r = w.r ∧ (∀ k, SessRel T (w.slots k) (sk.sessions k)) ∧
  (∀ k e, w.slots k = some e → T' e.inp = some e.hD ∧ T' e.pt = e.v) ∧ (∀ x, ¬ w.Hides x → T' x = T x) ∧
  (∀ x, w.Hides x → T x = none) ∧
  (∀ x, w.table x ≠ none → x.length = 832) ∧ (∀ x, w.Hides x → x.length = 129 ∨ x.length = 832) ∧
  (∀ x, w.own x ≠ none → w.Hides x)

/-- The sessions that the game on `W` stands for. -/
def sessOf (w : W) (T : Tb) (k : ℕ) : Option ShortLived.Session :=
  (w.slots k).map fun e => ⟨e.muD, sampleInBall ((T (take 48 (e.v.getD 0))).getD 0), e.y.1, e.g⟩

/-- The bad states of the game that reads `H` at showing: `H` answered a hidden point, two slots share a hidden point,
or the challenges of the slots up to one that all are shown exceed the budget. -/
def BadB (w : W) (T : Tb) : Prop :=
  (∃ k e, w.slots k = some e ∧ (T e.inp ≠ none ∨ T e.pt ≠ none)) ∨
  (∃ j k ej ek, j ≠ k ∧ w.slots j = some ej ∧ w.slots k = some ek ∧
    (ej.inp = ek.inp ∨ ej.pt = ek.pt ∨ ej.inp = ek.pt ∨ ej.pt = ek.inp)) ∨
  (∃ k, (∀ i ≤ k, ∃ e v u, w.slots i = some e ∧ e.v = some v ∧ T (take 48 v) = some u) ∧
    ¬ ∀ j, load (sessOf w T) k j ≤ S.B * 2 ^ 32) ∨
  (∃ k e pt, w.slots k = some e ∧ e.bound.isSome ∧ e.salted = some pt ∧ (T pt ≠ none ∨ w.own pt ≠ none ∨
    ∃ j ej, j ≠ k ∧ w.slots j = some ej ∧ ej.bound.isSome ∧ ej.salted = some pt))

theorem sim_hides_iff {w : W} {sim : Sim} (h : ∀ k, SimSlotRel k (w.slots k) (sim.slots k)) (x : Bytes) :
    sim.Hides x ↔ w.Hides x := by
  unfold Sim.Hides W.Hides
  constructor
  · rintro ⟨k, se, hk, hx⟩
    have := h k; rw [hk] at this
    rcases hw : w.slots k with _ | e <;> rw [hw] at this <;> simp only [SimSlotRel] at this
    refine ⟨k, e, hw, ?_⟩
    rw [this.2.1] at hx; simpa using hx
  · rintro ⟨k, e, hk, hx⟩
    have := h k; rw [hk] at this
    rcases hs : sim.slots k with _ | se <;> rw [hs] at this <;> simp only [SimSlotRel] at this
    refine ⟨k, se, hs, ?_⟩
    rw [this.2.1]; rcases hx with rfl | rfl <;> simp
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem sessRel_grow {T T₂ : Tb} (hT : ∀ y, T y ≠ none → T₂ y = T y) {o : Option WSlot} {o' : Option ShortLived.Session}
    (h : SessRel T o o') : SessRel T₂ o o' := by
  cases o <;> cases o' <;> simp only [SessRel] at h ⊢
  obtain ⟨h1, h2, h3, v, u, hv, hu, hc, he, he'⟩ := h
  exact ⟨h1, h2, h3, v, u, hv, by rw [hT _ (by rw [hu]; simp), hu], hc, he, he'⟩

/-- **The adversary's view of `H` on both sides.** -/
theorem rcE_look {a} {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb} (hr : RelE w T sim sk T') (y : Bytes) :
    RC (fun r r' => r.1.1 = r'.1.1.1 ∧ RelE r.1.2 r.2 r'.1.1.2 r'.1.2 r'.2 ∧ r.1.2.slots = w.slots ∧ r.1.2.t = w.t ∧
      r.1.2.table = w.table ∧ r.1.2.s = w.s ∧ r.1.2.r = w.r ∧ r'.1.2 = sk)
      (look w y) ((lookBelow sim y).serve (ShortLived.step S a) sk) T T' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  have hh := sim_hides_iff e5 y
  unfold RC look lookBelow
  rw [e1, e2]
  rcases htab : w.table y with _ | v
  · by_cases hw : w.Hides y
    · rw [if_pos hw, if_pos (hh.2 hw)]
      rcases hown : w.own y with _ | v
      · simp only [serve_seq, serve_sample, serve_pure, lawWith_sample_seq, lawWith_pure, bind_map_left]
        refine Coupled.of_joint ((unif Out).bind fun v => PMF.pure (((v, { w with own := update w.own y (some v) }), T),
          (((v, (⟨w.table, update w.own y (some v), sim.t, sim.slots, sim.stopped⟩ : Sim)), sk), T')))
          (by rw [PMF.map_bind]; simp only [PMF.pure_map])
          (by rw [PMF.map_bind]; simp only [PMF.pure_map]) fun c hc => ?_
        obtain ⟨v, -, hc'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
        rw [PMF.mem_support_pure_iff] at hc'; subst hc'
        dsimp only
        refine ⟨rfl, ⟨rfl, rfl, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, fun z hz => ?_⟩, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
        by_cases ez : z = y
        · subst ez; exact hw
        · exact e15 z (by simpa [update_of_ne ez] using hz)
      · simp only [serve_pure, lawWith_pure]
        exact Coupled.pure ⟨rfl, ⟨e1 ▸ rfl, e2 ▸ rfl, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩, rfl, rfl,
          rfl, rfl, rfl, rfl⟩
    · rw [if_neg hw, if_neg (fun c => hw (hh.1 c))]
      have hT' := e11 y hw
      simp only [serve_map, below, serve_call, ShortLived.step, lawWith_map, lawWith_call]
      rcases hT : T y with _ | v
      · rw [hT] at hT'
        rw [roH_none hT, roH_none hT', PMF.map_comp, PMF.map_comp, PMF.map_comp]
        refine Coupled.of_joint ((unif Out).map fun v => (((v, w), update T y (some v)),
          (((v, sim), sk), update T' y (some v)))) (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
        have grow : ∀ z, T z ≠ none → update T y (some v) z = T z := fun z hz => by
          rw [update_of_ne (fun e => by subst e; exact hz hT)]
        refine ⟨rfl, ⟨e1, e2, e3, e4, e5, e6, e7, e8, fun k => sessRel_grow grow (e9 k), fun k e he => ?_,
          fun x hx => ?_, fun x hx => ?_, e13, e14, e15⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · have hi : e.inp ≠ y := fun c => hw ⟨k, e, he, .inl c.symm⟩
          have hp : e.pt ≠ y := fun c => hw ⟨k, e, he, .inr c.symm⟩
          simp only [update_of_ne hi, update_of_ne hp]; exact e10 k e he
        · by_cases ex : x = y
          · subst ex; simp
          · simp only [update_of_ne ex]; exact e11 x hx
        · have : x ≠ y := fun c => hw (c ▸ hx)
          simp only [update_of_ne this]; exact e12 x hx
      · rw [hT] at hT'
        rw [roH_some hT, roH_some hT', PMF.pure_map, PMF.pure_map, PMF.pure_map]
        exact Coupled.pure ⟨rfl, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩, rfl, rfl, rfl, rfl,
          rfl, rfl⟩
  · simp only [serve_pure, lawWith_pure]
    exact Coupled.pure ⟨rfl, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩, rfl, rfl, rfl, rfl, rfl,
      rfl⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The goal of each step: one reply, and states that agree or a bad state of the game on `W`. -/
abbrev GoalE (x : Move S.X S.Off) : (x.Reply × W) × Tb → (x.Reply × (Sim × ShortLived.State S)) × Tb → Prop :=
  fun r r' => (r.1.1 = r'.1.1 ∧ RelE r.1.2 r.2 r'.1.2.1 r'.1.2.2 r'.2) ∨ BadB (S := S) r.1.2 r.2

theorem rcE_hash (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (y : Bytes) :
    RC (GoalE (.hash y)) (host S a o₀ true true false none (.hash y) w) (comp a o₀ (.hash y) (sim, sk)) T T' := by
  unfold comp
  have h0 := rcE_look (a := a) hr y
  refine rc_map_right (rc_mono h0 fun r r' h => .inl ⟨h.1, ?_⟩)
  obtain ⟨-, h2, -, -, -, -, -, h8⟩ := h
  dsimp only; exact h2

set_option maxHeartbeats 2000000 in
theorem rcE_key (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (r : ZMod 512) (o : Vec 6 Fq) :
    RC (GoalE (.key r o)) (host S a o₀ true true false none (.key r o) w) (comp a o₀ (.key r o) (sim, sk)) T T' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  unfold comp
  refine rc_map_right ?_
  show RC _ (pure _) ((call (ShortLived.Move.key (X := S.X) (Off := S.Off) r o) >>= fun rep =>
    pure (rep, match rep with | some t => { sim with t := some t } | none => sim)).serve (ShortLived.step S a) sk) T T'
  rw [serve_seq, serve_call]
  show RC _ (pure _) (pure (match sk.t with
    | none => (some (image a.2 (rotP r sk.s) + o), { sk with t := some (image a.2 (rotP r sk.s) + o), r := r })
    | some _ => (none, sk)) >>= _) T T'
  rw [pure_bind, serve_pure]
  refine rc_pure ?_
  rcases ht : w.t with _ | t
  · have hk : sk.t = none := e7.trans ht
    simp only [hk, e6]
    exact .inl ⟨rfl, ⟨e1, e2, rfl, e4, e5, rfl, rfl, rfl, e9, e10, e11, e12, e13, e14, e15⟩⟩
  · have hk : sk.t = some t := e7.trans ht
    simp only [hk]
    exact .inl ⟨rfl, ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem load_sessOf {w : W} {T : Tb} {sessions : ℕ → Option ShortLived.Session}
    (h : ∀ k, SessRel T (w.slots k) (sessions k)) (k : ℕ) (j : Fin 128) : load (sessOf w T) k j = load sessions k j := by
  unfold load
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h i
  unfold sessOf
  rcases hw : w.slots i with _ | e <;> rcases hs : sessions i with _ | se <;> rw [hw, hs] at this <;>
    simp only [SessRel] at this
  · rfl
  · obtain ⟨-, -, -, v, u, hv, hu, hc, -⟩ := this
    simp only [Option.map_some, Option.elim_some]
    rw [hv, Option.getD_some, hu, Option.getD_some, hc]

/-- Marking a slot answered on both sides keeps the relation. -/
theorem relE_answered {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb} (hr : RelE w T sim sk T') {k : ℕ}
    {e : WSlot} {se : SimSlot} (hw : w.slots k = some e) (hs : sim.slots k = some se) :
    RelE { w with slots := update w.slots k (some { e with answered := true }) } T
      { sim with slots := update sim.slots k (some { se with answered := true }) } sk T' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  have hH : ∀ x, ({ w with slots := update w.slots k (some { e with answered := true }) } : W).Hides x ↔ w.Hides x :=
    fun x => hides_update_same (we' := { e with answered := true }) hw rfl rfl x
  refine ⟨e1, e2, e3, e4, fun j => ?_, e6, e7, e8, fun j => ?_, fun j ej hj => ?_, fun x hx => e11 x ((hH x).not.1 hx),
    fun x hx => e12 x ((hH x).1 hx), e13, fun x hx => e14 x ((hH x).1 hx), fun x hx => (hH x).2 (e15 x hx)⟩
  · by_cases c : j = k
    · subst c; have := e5 j; rw [hw, hs] at this; simp only [SimSlotRel] at this ⊢
      simp only [update_self]; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, by simp⟩
    · simp only [update_of_ne c]; exact e5 j
  · by_cases c : j = k
    · subst c; have := e9 j; rw [hw] at this; simp only [update_self]
      rcases hsj : sk.sessions j with _ | sj <;> rw [hsj] at this <;> simp only [SessRel] at this ⊢ <;> exact this
    · simp only [update_of_ne c]; exact e9 j
  · by_cases c : j = k
    · subst c; simp at hj; subst hj; exact e10 j e hw
    · simp only [update_of_ne c] at hj; exact e10 j ej hj

set_option maxHeartbeats 2000000 in
theorem rcE_answer (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (k : ℕ) :
    RC (GoalE (.answer k)) (host S a o₀ true true false none (.answer k) w) (comp a o₀ (.answer k) (sim, sk)) T T' := by
  have hr0 := hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  unfold comp
  refine rc_map_right ?_
  have hk5 := e5 k
  have hk9 := e9 k
  have hiff : (∀ i ≤ k, (sim.slots i).isSome) ↔ ∀ i ≤ k, (w.slots i).isSome := by
    refine forall₂_congr fun i _ => ?_
    have := e5 i
    rcases hw : w.slots i with _ | e <;> rcases hs : sim.slots i with _ | se <;> rw [hw, hs] at this <;>
      simp only [SimSlotRel] at this <;> simp
  dsimp only
  rcases hw : w.slots k with _ | e <;> rcases hs : sim.slots k with _ | se <;> rw [hw, hs] at hk5 <;>
    simp only [SimSlotRel] at hk5
  · simp only [host, common, simHost, hw, hs, serve_pure]
    exact rc_pure (.inl ⟨rfl, hr0⟩)
  · obtain ⟨hi, hh, hv, hb, ha⟩ := hk5
    rcases hss : sk.sessions k with _ | ss <;> rw [hw, hss] at hk9 <;> simp only [SessRel] at hk9
    obtain ⟨m1, m2, m3, v, u, hv', hu, hc, hbn, hbs⟩ := hk9
    by_cases c : e.bound.isSome ∧ ∀ i ≤ k, (w.slots i).isSome
    · have c' : se.bound.isSome ∧ ∀ i ≤ k, (sim.slots i).isSome := ⟨by rw [hb]; exact c.1, hiff.2 c.2⟩
      simp only [host, common, simHost, hw, hs, if_pos c, if_pos c', hi, serve_seq, serve_call, serve_pure]
      have hu' : e.u = some u := hbs c.1
      by_cases fits : ∀ j, load sk.sessions k j ≤ S.B * 2 ^ 32
      · have hstep : ShortLived.step S a (.answer k) sk = pure (some (rot ss.g ss.y + scale ss.c (rot sk.r sk.s.1)), sk) := by
          simp only [ShortLived.step, hss, if_pos fits]
        rw [hstep, pure_bind]
        refine rc_pure (.inl ⟨?_, ?_⟩)
        · simp only [hu', Option.map_some, Option.getD_some, hc, m2, m3, e6, e8]
        · have := relE_answered hr0 hw hs
          rw [hi] at this
          dsimp only
          exact this
      · have hstep : ShortLived.step S a (.answer k) sk = pure (none, sk) := by
          simp only [ShortLived.step, hss, if_neg fits]
        rw [hstep, pure_bind]
        refine rc_pure (.inr (.inr (.inr (.inl ⟨k, fun i hi => ?_, fun h => fits fun j => ?_⟩))))
        · have hsi := c.2 i hi
          obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.1 hsi
          have := e9 i; rw [hei] at this
          rcases hq : sk.sessions i with _ | q <;> rw [hq] at this <;> simp only [SessRel] at this
          obtain ⟨-, -, -, vi, ui, hvi, hui, -⟩ := this
          by_cases c2 : i = k
          · subst c2; rw [hw] at hei; cases hei
            exact ⟨{ e with answered := true }, vi, ui, by simp, hvi, hui⟩
          · exact ⟨ei, vi, ui, by simp only [update_of_ne c2]; exact hei, hvi, hui⟩
        · have := h j
          have hso : sessOf { w with slots := update w.slots k (some { e with answered := true }) } T = sessOf w T := by
            funext i; unfold sessOf; by_cases c2 : i = k
            · subst c2; simp [hw]
            · simp [update_of_ne c2]
          rw [hso, load_sessOf e9] at this; exact this
    · have c' : ¬ (se.bound.isSome ∧ ∀ i ≤ k, (sim.slots i).isSome) := fun h => c ⟨by rw [← hb]; exact h.1, hiff.1 h.2⟩
      simp only [host, common, simHost, hw, hs, if_neg c, if_neg c', serve_pure]
      exact rc_pure (.inl ⟨rfl, hr0⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- Binding a slot on both sides keeps the relation. -/
theorem relE_bound {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb} (hr : RelE w T sim sk T') {k : ℕ}
    {e : WSlot} {se : SimSlot} (hw : w.slots k = some e) (hs : sim.slots k = some se) (hv : e.v = some se.v)
    (msg : Bytes) (salt : Salt) (pt : Bytes) (hpt : pt.length = 832) (u : Out) (hu : T (take 48 se.v) = some u) :
    RelE ⟨w.s, w.t, w.r, update w.table pt (some se.v), w.own,
        update w.slots k (some ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some se.v, some u, some (msg, salt), some pt,
          e.answered⟩)⟩ T
      ⟨update sim.table pt (some se.v), sim.own, sim.t,
        update sim.slots k (some ⟨se.inShort, se.hidden, se.v, some (msg, salt), se.answered⟩), sim.stopped⟩ sk T' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  have hH : ∀ x, (⟨w.s, w.t, w.r, update w.table pt (some se.v), w.own,
        update w.slots k (some ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some se.v, some u, some (msg, salt), some pt,
          e.answered⟩)⟩ : W).Hides x ↔ w.Hides x :=
    fun x => hides_update_same (w := ⟨w.s, w.t, w.r, update w.table pt (some se.v), w.own, w.slots⟩)
      (we' := ⟨e.y, e.g, e.inp, e.pt, e.muD, e.hD, some se.v, some u, some (msg, salt), some pt, e.answered⟩) hw rfl rfl x
  refine ⟨by simp [e1], e2, e3, e4, fun j => ?_, e6, e7, e8, fun j => ?_, fun j ej hj => ?_,
    fun x hx => e11 x ((hH x).not.1 hx), fun x hx => e12 x ((hH x).1 hx), fun x hx => ?_,
    fun x hx => e14 x ((hH x).1 hx), fun x hx => (hH x).2 (e15 x hx)⟩
  · by_cases c : j = k
    · subst c; have := e5 j; rw [hw, hs] at this; simp only [SimSlotRel] at this ⊢
      simp only [update_self]; refine ⟨this.1, this.2.1, ?_, ?_, this.2.2.2.2⟩ <;> simp
    · simp only [update_of_ne c]; exact e5 j
  · by_cases c : j = k
    · subst c; have := e9 j; rw [hw] at this; simp only [update_self]
      rcases hsj : sk.sessions j with _ | sj <;> rw [hsj] at this <;> simp only [SessRel] at this ⊢
      obtain ⟨m1, m2, m3, v, u', hv', hu', hc, -⟩ := this
      rw [hv] at hv'; cases hv'
      rw [hu] at hu'; cases hu'
      exact ⟨m1, m2, m3, se.v, u, rfl, hu, hc, by simp, by simp⟩
    · simp only [update_of_ne c]; exact e9 j
  · by_cases c : j = k
    · subst c; simp at hj; subst hj; obtain ⟨a1, a2⟩ := e10 j e hw; exact ⟨a1, by rw [a2, hv]⟩
    · simp only [update_of_ne c] at hj; exact e10 j ej hj
  · by_cases ex : x = pt
    · rw [ex]; exact hpt
    · exact e13 x (by simpa [update_of_ne ex] using hx)

set_option maxHeartbeats 2000000 in
theorem rcE_bind (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (k : ℕ) (msg : Bytes) (w1 : Vec 6 (ZMod 16)) :
    RC (GoalE (.bind k msg w1)) (host S a o₀ true true false none (.bind k msg w1) w)
      (comp a o₀ (.bind k msg w1) (sim, sk)) T T' := by
  have hr0 := hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  unfold comp
  refine rc_map_right ?_
  have hk5 := e5 k
  have hk9 := e9 k
  dsimp only
  rcases ht : w.t with _ | t
  · have hst : sim.t = none := e3.trans ht
    simp only [host, common, simHost, ht, hst, serve_pure]
    exact rc_pure (.inl ⟨rfl, hr0⟩)
  have hst : sim.t = some t := e3.trans ht
  rcases hw : w.slots k with _ | e <;> rcases hs : sim.slots k with _ | se <;> rw [hw, hs] at hk5 <;>
    simp only [SimSlotRel] at hk5
  · simp only [host, common, simHost, ht, hst, hw, hs, serve_pure]
    exact rc_pure (.inl ⟨rfl, hr0⟩)
  · obtain ⟨hi, hh, hv, hb, ha⟩ := hk5
    rcases hbd : e.bound with _ | bb
    · have hsb : se.bound = none := hb.trans hbd
      simp only [host, common, simHost, ht, hst, hw, hs, hbd, hsb, hv, hi, bindPre, bindPost, serve_seq, serve_sample,
        LawfulMonad.bind_assoc, pure_bind, Bool.and_false, Bool.not_false, if_true]
      refine rc_bind (rc_map_right (R := fun r r' => r.1 = r'.1.1 ∧ r'.1.2 = sk ∧ r.2 = T ∧ r'.2 = T')
        (rc_mono (rc_sample (unif Salt) T T') fun r r' h => ⟨h.1, rfl, h.2.1, h.2.2⟩)) fun r0 r0' h0 => ?_
      obtain ⟨es, sk0, t0, t0'⟩ := h0
      rw [t0, t0', sk0, ← es]
      refine rc_bind (rcE_look (a := a) hr0 _) fun r1 r1' h1 => ?_
      obtain ⟨f1, rel1, s1, tt1, tab1, ss1, rr1, sk1⟩ := h1
      rw [f1]
      refine rc_bind (rcE_look (a := a) rel1 _) fun r2 r2' h2 => ?_
      obtain ⟨f2, rel2, s2, tt2, tab2, ss2, rr2, sk2⟩ := h2
      rw [sk2, f2]
      have hw2 : r2.1.2.slots k = some e := by rw [s2, s1, hw]
      have hs2 : r2'.1.1.2.slots k = some se := by
        have := rel2.2.2.2.2.1 k; rw [hw2] at this
        rcases hq : r2'.1.1.2.slots k with _ | q <;> rw [hq] at this <;> simp only [SimSlotRel] at this
        obtain ⟨q1, q2, q3, q4, q5⟩ := this
        have hq' : q = se := by
          have hvv : q.v = se.v := Option.some.inj (q3.symm.trans hv)
          cases q; cases se
          simp only [SimSlot.mk.injEq]
          simp only at q1 q2 q4 q5 hi hh hb ha hvv
          exact ⟨q1.trans hi.symm, q2.trans hh.symm, hvv, q4.trans hb.symm, q5.trans ha.symm⟩
        rw [hq']
      have hk2 := rel2.2.2.2.2.2.2.2.2.1 k
      rw [hw2] at hk2
      rcases hq : r2'.1.2.sessions k with _ | q <;> rw [hq] at hk2 <;> simp only [SessRel] at hk2
      obtain ⟨-, -, -, v2, u2, hv2, hu2, -, -⟩ := hk2
      rw [hv] at hv2; cases hv2
      rw [serve_pure]
      refine rc_bind_left (R₁ := fun r r' => r.1 = some u2 ∧ r.2 = r2.2 ∧ r'.2 = r2'.2)
        (rc_map_left (rc_mono (rc_call_present (T' := r2'.2) hu2 ()) fun r r' h => ⟨by rw [h.1], h.2.1, h.2.2.2⟩))
        fun r3 r3' h3 => ?_
      obtain ⟨f3, t3, t3'⟩ := h3
      rw [f3, t3, t3']
      refine rc_pure (.inl ⟨rfl, ?_⟩)
      dsimp only
      have := relE_bound rel2 hw2 hs2 hv msg r0.1 (take 64 r2'.1.1.1 ++ w1Encode w1) (length_pt _ _) u2 hu2
      rw [hi, sk2] at this
      exact this
    · have hsb : se.bound = some bb := hb.trans hbd
      simp only [host, common, simHost, ht, hst, hw, hs, hbd, hsb, serve_pure]
      exact rc_pure (.inl ⟨rfl, hr0⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}
/-- Any two runs, with what the first keeps of its table. -/
theorem rc_grow_left {α β : Type} (q : P α) (q' : P β) (T T' : Tb) :
    RC (fun r _ => ∀ y, T y ≠ none → r.2 y ≠ none) q q' T T' := by
  unfold RC
  refine Coupled.of_joint ((lawWith roH q T).bind fun a => (lawWith roH q' T').map fun b => (a, b)) ?_ ?_ fun c hc => ?_
  · rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
    have e : ∀ a : α × Tb, PMF.map (fun _ => a) (lawWith roH q' T') = PMF.pure a := fun a => PMF.map_const _ _
    simp only [e]; exact PMF.bind_pure _
  · rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
    have e : PMF.map (fun x => x) (lawWith roH q' T') = lawWith roH q' T' := PMF.map_id _
    simp only [e]; exact PMF.bind_const _ _
  · obtain ⟨a, ha, hc'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc'
    intro y hy
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hy
    rw [ro_keeps _ _ ho a ha]; simp

/-- Any two runs, with a property of every result of the first and what the first keeps of its table. -/
theorem rc_grow_left' {α β : Type} {Pr' : α → Prop} (q : P α) (q' : P β) (T T' : Tb) (hP : Leaves Pr' q) :
    RC (fun r _ => Pr' r.1 ∧ ∀ y, T y ≠ none → r.2 y ≠ none) q q' T T' := by
  unfold RC
  refine Coupled.of_joint ((lawWith roH q T).bind fun a => (lawWith roH q' T').map fun b => (a, b)) ?_ ?_ fun c hc => ?_
  · rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
    have e : ∀ a : α × Tb, PMF.map (fun _ => a) (lawWith roH q' T') = PMF.pure a := fun a => PMF.map_const _ _
    simp only [e]; exact PMF.bind_pure _
  · rw [PMF.map_bind]; simp only [PMF.map_comp, Function.comp_def]
    have e : PMF.map (fun x => x) (lawWith roH q' T') = lawWith roH q' T' := PMF.map_id _
    simp only [e]; exact PMF.bind_const _ _
  · obtain ⟨a, ha, hc'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hc
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc'
    refine ⟨lawWith_leaves hP T a ha, fun y hy => ?_⟩
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hy
    rw [ro_keeps _ _ ho a ha]; simp
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem sk_open_eq (a : Rho × Mat) {sk : ShortLived.State S} {t : Vec 6 Fq} {k : ℕ} (ht : sk.t = some t)
    (hs : sk.sessions k = none) (hk : k < S.cap) (msg : Bytes) (g : ZMod 512) (o : S.Off) :
    ShortLived.step S a (.open k msg g o) sk = (do
      let y ← sample S.nonce
      let x := S.form (image a.2 (rotP g y))
      let mu ← digest call (PK.of a t) msg
      let (_, c) ← challengeOf call mu (S.point o x)
      pure (some x, { sk with sessions := update sk.sessions k (some ⟨mu, c, y.1, g⟩) })) := by
  simp only [ShortLived.step, ht, hs, if_pos hk]

theorem sk_hash_eq (a : Rho × Mat) (x : Bytes) (st : ShortLived.State S) :
    ShortLived.step S a (.hash x) st = (·, st) <$> call x := rfl

theorem serve_below {β : Type} (a : Rho × Mat) (x : Bytes) (f : Out → Prog (ShortLived.Move S.X S.Off) ShortLived.Move.Reply β)
    (st : ShortLived.State S) :
    (below x >>= f).serve (ShortLived.step S a) st = call x >>= fun v => (f v).serve (ShortLived.step S a) st := by
  unfold below
  rw [serve_seq, serve_call, sk_hash_eq]
  simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, Function.comp, pure_bind]

/-- The slot that the game on `W` shows. -/
def newSlot (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair) (h0 hD v : Out) : WSlot :=
  ⟨y, g, take 64 h0 ++ ([1] ++ List.ofFn d), take 64 hD ++ w1Encode (S.point o₀ (S.form (image a.2 (rotP g y)))),
    take 64 hD, hD, some v, none, none, none, false⟩

theorem hides_newslot {w : W} {k : ℕ} (hk : w.slots k = none) (e : WSlot) (x : Bytes) :
    ({ w with slots := update w.slots k (some e) } : W).Hides x ↔ w.Hides x ∨ x = e.inp ∨ x = e.pt := by
  unfold W.Hides
  constructor
  · rintro ⟨j, e', hj, hx⟩
    by_cases c : j = k
    · subst c; simp at hj; subst hj; exact .inr hx
    · simp only [update_of_ne c] at hj; exact .inl ⟨j, e', hj, hx⟩
  · rintro (⟨j, e', hj, hx⟩ | hx)
    · by_cases c : j = k
      · subst c; rw [hk] at hj; cases hj
      · exact ⟨j, e', by simp only [update_of_ne c]; exact hj, hx⟩
    · exact ⟨k, e, by simp, hx⟩

theorem length_newInp (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair) (h0 hD v : Out) :
    (newSlot (S := S) a o₀ g d y h0 hD v).inp.length = 129 := length_inp _ _
theorem length_newPt (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair) (h0 hD v : Out) :
    (newSlot (S := S) a o₀ g d y h0 hD v).pt.length = 832 := length_pt _ _

/-- **After a showing whose hidden points were new, the relation holds.** -/
theorem relE_show {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb} (hr : RelE w T sim sk T')
    {k : ℕ} {t : Vec 6 Fq} (ht : w.t = some t) (hw : w.slots k = none) (hs : sim.slots k = none)
    (hss : sk.sessions k = none) (a : Rho × Mat) (o₀ : S.Off) (g : ZMod 512) (d : Fin 64 → Fin 256) (y : Pair)
    (h0 hD v u : Out)
    (hi : T' (newSlot (S := S) a o₀ g d y h0 hD v).inp = none) (hp : T' (newSlot (S := S) a o₀ g d y h0 hD v).pt = none)
    (hpk0 : T (PK.of a t).encode = none ∨ T (PK.of a t).encode = some h0)
    (hct0 : update T (PK.of a t).encode (some h0) (take 48 v) = none ∨
      update T (PK.of a t).encode (some h0) (take 48 v) = some u) :
    let e := newSlot (S := S) a o₀ g d y h0 hD v
    RelE (S := S) { w with slots := update w.slots k (some e) }
      (update (update T (PK.of a t).encode (some h0)) (take 48 v) (some u))
      ⟨sim.table, sim.own, some t, update sim.slots k (some ⟨some k, [e.inp, e.pt], v, none, false⟩), sim.stopped⟩
      { sk with sessions := update sk.sessions k (some ⟨take 64 hD, sampleInBall u, y.1, g⟩) }
      (update (update (update (update T' (PK.of a t).encode (some h0)) e.inp (some hD)) e.pt (some v)) (take 48 v)
        (some u)) := by
  intro e
  have hr0 := hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  set pk := (PK.of a t).encode with hpkdef
  set ct := take 48 v with hctdef
  have lpk : pk.length = 1952 := PK.length_encode _
  have lct : ct.length = 48 := length_take48 _
  have li : e.inp.length = 129 := length_newInp a o₀ g d y h0 hD v
  have lp : e.pt.length = 832 := length_newPt a o₀ g d y h0 hD v
  have ne_len : ∀ {x z : Bytes}, x.length ≠ z.length → x ≠ z := fun h c => h (by rw [c])
  have hH := hides_newslot hw e
  have hidk : ∀ x, w.Hides x → x ≠ pk ∧ x ≠ ct := fun x hx => by
    rcases e14 x hx with l | l <;> exact ⟨ne_len (by rw [l, lpk]; omega), ne_len (by rw [l, lct]; omega)⟩
  have priv : ∀ x, w.Hides x → T' x ≠ none := fun x hx => by
    obtain ⟨j, ej, hj, hx⟩ := hx
    have hsr := e5 j; rw [hj] at hsr
    rcases hq : sim.slots j with _ | q <;> rw [hq] at hsr <;> simp only [SimSlotRel] at hsr
    rcases hx with rfl | rfl
    · rw [(e10 j ej hj).1]; simp
    · rw [(e10 j ej hj).2, hsr.2.2.1]; simp
  have hinw : ¬ w.Hides e.inp := fun c => priv _ c hi
  have hptw : ¬ w.Hides e.pt := fun c => priv _ c hp
  have ipk : e.inp ≠ pk := ne_len (by rw [li, lpk]; omega)
  have ppk : e.pt ≠ pk := ne_len (by rw [lp, lpk]; omega)
  have ict : e.inp ≠ ct := ne_len (by rw [li, lct]; omega)
  have pct : e.pt ≠ ct := ne_len (by rw [lp, lct]; omega)
  have ipt : e.inp ≠ e.pt := ne_len (by rw [li, lp]; omega)
  have pkct : pk ≠ ct := ne_len (by rw [lpk, lct]; omega)
  -- the new tables agree with the old ones away from the key, the seed and the new points
  have grow : ∀ z, T z ≠ none → update (update T pk (some h0)) ct (some u) z = T z := fun z hz => by
    by_cases zc : z = ct
    · subst zc
      rcases hct0 with c | c
      · exfalso; by_cases zp : ct = pk
        · exact pkct zp.symm
        · rw [update_of_ne zp] at c; exact hz c
      · rw [update_self]; rw [c.symm]
        by_cases zp : ct = pk
        · exact absurd zp.symm pkct
        · rw [update_of_ne zp]
    · rw [update_of_ne zc]
      by_cases zp : z = pk
      · subst zp; rcases hpk0 with c | c
        · exact absurd c hz
        · rw [update_self, c]
      · rw [update_of_ne zp]
  refine ⟨e1, e2, ht.symm ▸ rfl, e4, fun j => ?_, e6, e7, e8, fun j => ?_, fun j ej hj => ?_, fun x hx => ?_,
    fun x hx => ?_, e13, fun x hx => ?_, fun x hx => (hH x).2 (.inl (e15 x hx))⟩
  · by_cases c : j = k
    · subst c; simp only [update_self, SimSlotRel]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | rfl
    · simp only [update_of_ne c]; exact e5 j
  · by_cases c : j = k
    · subst c; simp only [update_self, SessRel]
      refine ⟨rfl, rfl, rfl, v, u, rfl, by rw [hctdef]; simp, rfl, fun _ => rfl, fun h => by simp [e, newSlot] at h⟩
    · simp only [update_of_ne c]; exact sessRel_grow grow (e9 j)
  · by_cases c : j = k
    · subst c; simp at hj; subst hj
      refine ⟨?_, ?_⟩
      · rw [update_of_ne ict, update_of_ne ipt, update_self]; rfl
      · rw [update_of_ne pct, update_self]; rfl
    · simp only [update_of_ne c] at hj
      have hji : w.Hides ej.inp := ⟨j, ej, hj, .inl rfl⟩
      have hjp : w.Hides ej.pt := ⟨j, ej, hj, .inr rfl⟩
      have a1 : ej.inp ≠ e.inp := fun c' => hinw (c' ▸ hji)
      have a2 : ej.inp ≠ e.pt := fun c' => hptw (c' ▸ hji)
      have a3 : ej.pt ≠ e.inp := fun c' => hinw (c' ▸ hjp)
      have a4 : ej.pt ≠ e.pt := fun c' => hptw (c' ▸ hjp)
      obtain ⟨b1, b2⟩ := hidk _ hji
      obtain ⟨b3, b4⟩ := hidk _ hjp
      refine ⟨?_, ?_⟩
      · rw [update_of_ne b2, update_of_ne a2, update_of_ne a1, update_of_ne b1]; exact (e10 j ej hj).1
      · rw [update_of_ne b4, update_of_ne a4, update_of_ne a3, update_of_ne b3]; exact (e10 j ej hj).2
  · have hx' := (hH x).not.1 hx
    push Not at hx'
    obtain ⟨hx1, hx2, hx3⟩ := hx'
    by_cases xc : x = ct
    · subst xc; simp
    · rw [update_of_ne xc, update_of_ne hx3, update_of_ne hx2, update_of_ne xc]
      by_cases xp : x = pk
      · subst xp; simp
      · rw [update_of_ne xp, update_of_ne xp]; exact e11 x hx1
  · rcases (hH x).1 hx with c | c | c
    · obtain ⟨b1, b2⟩ := hidk x c
      rw [update_of_ne b2, update_of_ne b1]; exact e12 x c
    · subst c; rw [update_of_ne ict, update_of_ne ipk]
      have := e11 _ hinw; rw [← this]; exact hi
    · subst c; rw [update_of_ne pct, update_of_ne ppk]
      have := e11 _ hptw; rw [← this]; exact hp
  · rcases (hH x).1 hx with c | c | c
    · exact e14 x c
    · subst c; exact .inl li
    · subst c; exact .inr lp

/-- **A showing whose new hidden point `H` below had answered ends in a bad state.** -/
theorem badB_show {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb} (hr : RelE w T sim sk T') {k : ℕ}
    (hw : w.slots k = none) (e : WSlot) (x : Bytes) (hx : x = e.inp ∨ x = e.pt) (hT' : T' x ≠ none)
    (Tf : Tb) (hgrow : ∀ z, T z ≠ none → Tf z ≠ none) :
    BadB (S := S) { w with slots := update w.slots k (some e) } Tf := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  by_cases hh : w.Hides x
  · obtain ⟨j, ej, hj, hxj⟩ := hh
    have cj : j ≠ k := fun c => by subst c; rw [hw] at hj; cases hj
    refine .inr (.inl ⟨j, k, ej, e, cj, by simp only [update_of_ne cj]; exact hj, by simp, ?_⟩)
    rcases hx with rfl | rfl <;> rcases hxj with h | h
    · exact .inl h.symm
    · exact .inr (.inr (.inr h.symm))
    · exact .inr (.inr (.inl h.symm))
    · exact .inr (.inl h.symm)
  · refine .inl ⟨k, e, by simp, ?_⟩
    rw [e11 x hh] at hT'
    rcases hx with rfl | rfl
    · exact .inl (hgrow _ hT')
    · exact .inr (hgrow _ hT')

set_option maxHeartbeats 4000000 in
theorem rcE_show (a : Rho × Mat) (o₀ : S.Off) {w : W} {T : Tb} {sim : Sim} {sk : ShortLived.State S} {T' : Tb}
    (hr : RelE w T sim sk T') (k : ℕ) (g : ZMod 512) :
    RC (GoalE (.show k g)) (host S a o₀ true true false none (.show k g) w) (comp a o₀ (.show k g) (sim, sk)) T T' := by
  have hr0 := hr
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hr
  unfold comp
  refine rc_map_right ?_
  have hk5 := e5 k
  have hk9 := e9 k
  dsimp only
  rcases ht : w.t with _ | t
  · have hst : sim.t = none := e3.trans ht
    simp only [host, showing, simHost, ht, hst, serve_pure]
    exact rc_pure (.inl ⟨rfl, hr0⟩)
  have hst : sim.t = some t := e3.trans ht
  have hskt : sk.t = some t := e7.trans ht
  rcases hw : w.slots k with _ | e <;> rcases hs : sim.slots k with _ | se <;> rw [hw, hs] at hk5 <;>
    simp only [SimSlotRel] at hk5
  · rw [hw] at hk9
    rcases hss : sk.sessions k with _ | ss <;> rw [hss] at hk9 <;> simp only [SessRel] at hk9
    by_cases hcap : k < S.cap
    · simp only [host, showing, simHost, ht, hst, hw, hs, if_pos hcap, Option.isSome_none, Bool.false_eq_true,
        false_or, not_le.2 hcap, if_false, Sim.index, serve_seq, serve_sample, serve_call, fresh, if_true]
      simp only [sk_open_eq a hskt hss hcap, showPre, showPost, digest, challengeOf, LawfulMonad.bind_assoc, pure_bind,
        map_eq_bind_pure_comp, Function.comp, bind_pure_comp]
      have lpk : (PK.of a t).encode.length = 1952 := PK.length_encode _
      have ne_len : ∀ {x z : Bytes}, x.length ≠ z.length → x ≠ z := fun h c => h (by rw [c])
      have pk_plain : ¬ w.Hides (PK.of a t).encode := fun c => by rcases e14 _ c with l | l <;> rw [lpk] at l <;> omega
      refine rc_bind (rc_sample _ _ _) fun r1 r1' h1 => ?_
      obtain ⟨ed, t1, t1'⟩ := h1
      rw [ed, t1, t1']
      refine rc_bind (rc_sample _ _ _) fun r2 r2' h2 => ?_
      obtain ⟨ey, t2, t2'⟩ := h2
      rw [ey, t2, t2']
      refine rc_bind (rc_call_same (e11 _ pk_plain)) fun r3 r3' h3 => ?_
      obtain ⟨eh, t3, t3', hpk0⟩ := h3
      rw [eh] at t3 t3' hpk0
      rw [eh]
      set d := r1'.1 with hd
      set y := r2'.1 with hy
      set h0 := r3'.1 with hh0
      set pk := (PK.of a t).encode with hpkdef
      set inp := take 64 h0 ++ ([1] ++ List.ofFn d) with hinp
      have linp : inp.length = 129 := length_inp _ _
      have ipk : inp ≠ pk := ne_len (by rw [linp, lpk]; omega)
      refine rc_bind (rc_sample_call inp r3.2 r3'.2) fun r4 r4' h4 => ?_
      obtain ⟨t4, h4⟩ := h4
      rcases h4 with ⟨e4, hf4, t4'⟩ | ⟨hb4, t4'⟩
      · -- the digest input is new
        rw [e4] at t4'
        rw [e4]
        set hD := r4'.1 with hhD
        set x := S.form (image a.2 (rotP g y)) with hx
        set pt := take 64 hD ++ w1Encode (S.point o₀ x) with hpt
        have lpt : pt.length = 832 := length_pt _ _
        have ppk : pt ≠ pk := ne_len (by rw [lpt, lpk]; omega)
        have pinp : pt ≠ inp := ne_len (by rw [lpt, linp]; omega)
        refine rc_bind (rc_sample_call pt r4.2 r4'.2) fun r5 r5' h5 => ?_
        obtain ⟨t5, h5⟩ := h5
        rcases h5 with ⟨e5', hf5, t5'⟩ | ⟨hb5, t5'⟩
        · -- the point is new
          rw [e5'] at t5'
          rw [e5']
          set v := r5'.1 with hv
          set ct := take 48 v with hct
          have lct : ct.length = 48 := length_take48 _
          have ct_plain : ¬ w.Hides ct := fun c => by rcases e14 _ c with l | l <;> rw [lct] at l <;> omega
          have hct_eq : r5'.2 ct = r5.2 ct := by
            rw [t5', t4', t5, t4, t3, t3', update_of_ne (ne_len (by rw [lct, lpt]; omega)),
              update_of_ne (ne_len (by rw [lct, linp]; omega))]
            by_cases c : ct = pk
            · rw [c]; simp
            · rw [update_of_ne c, update_of_ne c]; exact e11 _ ct_plain
          refine rc_bind (rc_call_same hct_eq) fun r6 r6' h6 => ?_
          obtain ⟨eu, t6, t6', hct0⟩ := h6
          rw [eu] at t6 t6' hct0
          rw [eu, serve_below]
          have hpk6 : r6'.2 pk = some h0 := by
            rw [t6', t5', t4', t3', update_of_ne (ne_len (by rw [lpk, lct]; omega)), update_of_ne ppk.symm,
              update_of_ne ipk.symm, update_self]
          refine rc_bind_right (rc_call_present_right hpk6 ()) fun r7 r7' h7 => ?_
          obtain ⟨-, t7, e7', t7'⟩ := h7
          rw [e7', serve_below]
          have hinp6 : r7'.2 inp = some hD := by
            rw [t7', t6', t5', t4', update_of_ne (ne_len (by rw [linp, lct]; omega)), update_of_ne pinp.symm, update_self]
          refine rc_bind_right (rc_call_present_right hinp6 ()) fun r8 r8' h8 => ?_
          obtain ⟨-, t8, e8', t8'⟩ := h8
          rw [e8', serve_below]
          have hpt6 : r8'.2 pt = some v := by
            rw [t8', t7', t6', t5', update_of_ne (ne_len (by rw [lpt, lct]; omega)), update_self]
          refine rc_bind_right (rc_call_present_right hpt6 ()) fun r9 r9' h9 => ?_
          obtain ⟨-, t9, e9', t9'⟩ := h9
          rw [e9']
          simp only [serve_pure, Bool.false_eq_true, if_false]
          refine rc_pure (.inl ⟨rfl, ?_⟩)
          dsimp only
          rw [t9, t8, t7, t6, t5, t4, t3, t9', t8', t7', t6', t5', t4', t3']
          have hi : T' inp = none := by rw [t3', update_of_ne ipk] at hf4; exact hf4
          have hp : T' pt = none := by rw [t4', update_of_ne pinp, t3', update_of_ne ppk] at hf5; exact hf5
          have hct0' : update T pk (some h0) ct = none ∨ update T pk (some h0) ct = some r6'.1 := by
            rw [t5, t4, t3] at hct0; exact hct0
          exact relE_show hr0 ht hw hs hss a o₀ g d y h0 hD v r6'.1 hi hp hpk0 hct0'
        · -- the point had been answered
          refine rc_grow_left' (Pr' := fun out : Option S.X × W => out.2 =
              { w with slots := update w.slots k (some (newSlot (S := S) a o₀ g d y h0 hD r5.1)) }) _ _ _ _ ?_ |>
            rc_mono <| fun r r' h => .inr ?_
          · exact leaves_seq' _ fun u => rfl
          · rw [h.1]
            refine badB_show hr0 hw _ pt (.inr rfl) ?_ r.2 fun z hz => h.2 z ?_
            · rw [t4', update_of_ne pinp, t3', update_of_ne ppk] at hb5; exact hb5
            · rw [t5, t4, t3]
              by_cases zp : z = pk
              · subst zp; simp
              · rw [update_of_ne zp]; exact hz
      · -- the digest input had been answered
        refine rc_grow_left' (Pr' := fun out : Option S.X × W => ∃ v, out.2 =
            { w with slots := update w.slots k (some (newSlot (S := S) a o₀ g d y h0 r4.1 v)) }) _ _ _ _ ?_ |>
          rc_mono <| fun r r' h => .inr ?_
        · exact leaves_seq' _ fun v => leaves_seq' _ fun u => ⟨v, rfl⟩
        · obtain ⟨⟨v, hv⟩, hg⟩ := h
          rw [hv]
          refine badB_show hr0 hw _ inp (.inl rfl) ?_ r.2 fun z hz => hg z ?_
          · rw [t3', update_of_ne ipk] at hb4; exact hb4
          · rw [t4, t3]
            by_cases zp : z = pk
            · subst zp; simp
            · rw [update_of_ne zp]; exact hz
    · simp only [host, showing, simHost, ht, hst, hw, hs, if_neg hcap, Option.isSome_none, Bool.false_eq_true, false_or,
        not_lt.1 hcap, if_true, serve_pure]
      exact rc_pure (.inl ⟨rfl, hr0⟩)
  · simp only [host, showing, simHost, ht, hst, hw, hs, Option.isSome_some, true_or, if_true, serve_pure]
    exact rc_pure (.inl ⟨rfl, hr0⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- One step of the game that reads `H` at showing keeps every slot's hidden points, its value once drawn, and what a
session reads from it. -/
def WMonoB (w w' : W) : Prop :=
  ∀ k e, w.slots k = some e → ∃ e', w'.slots k = some e' ∧ e'.inp = e.inp ∧ e'.pt = e.pt ∧
    (e.v.isSome → e'.v = e.v) ∧ e'.muD = e.muD ∧ e'.y = e.y ∧ e'.g = e.g

theorem wMonoB_refl (w : W) : WMonoB w w := fun k e h => ⟨e, h, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem wMonoB_of {w w' : W} (hs : w'.slots = w.slots) : WMonoB w w' :=
  fun k e h => ⟨e, by rw [hs]; exact h, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem wMonoB_update {w w' : W} (hm : WMonoB w w') (k : ℕ) (e' : WSlot)
    (he : ∀ e, w.slots k = some e → e'.inp = e.inp ∧ e'.pt = e.pt ∧ (e.v.isSome → e'.v = e.v) ∧ e'.muD = e.muD ∧
      e'.y = e.y ∧ e'.g = e.g) :
    WMonoB w { w' with slots := update w'.slots k (some e') } := fun j e h => by
  by_cases c : j = k
  · subst c; exact ⟨e', by simp, he e h⟩
  · obtain ⟨e'', h1, h2⟩ := hm j e h
    exact ⟨e'', by simp only [update_of_ne c]; exact h1, h2⟩

theorem look_monoB (w : W) (x : Bytes) : Leaves (fun r : Out × W => WMonoB w r.2) (look w x) := by
  unfold look
  split
  · exact wMonoB_refl w
  · split
    · split
      · exact wMonoB_refl w
      · exact fun v => wMonoB_of rfl
    · exact leaves_map _ fun _ => wMonoB_refl w

theorem bindPre_monoB (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (w : W) :
    Leaves (fun c : (Salt × Out) × W => WMonoB w c.2) (bindPre a t msg w) := by
  unfold bindPre
  refine leaves_seq' _ fun salt => leaves_seq (look_monoB w _) fun r1 h1 => ?_
  obtain ⟨h0, st1⟩ := r1
  refine leaves_seq (look_monoB st1 _) fun r2 h2 => fun j e h => ?_
  obtain ⟨e2, hk2, i2, p2, v2, m2, y2, g2⟩ := h1 j e h
  obtain ⟨e3, hk3, i3, p3, v3, m3, y3, g3⟩ := h2 j e2 hk2
  exact ⟨e3, hk3, i3.trans i2, p3.trans p2, fun hv => (v3 (by rw [v2 hv]; exact hv)).trans (v2 hv), m3.trans m2,
    y3.trans y2, g3.trans g2⟩

/-- **Each step of the game that reads `H` at showing keeps the slots in this sense.** -/
theorem hostB_mono (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) :
    Leaves (fun r => WMonoB w r.2) (host S a o₀ true true false none x w) := by
  cases x with
  | hash y => exact look_monoB w y
  | key r o =>
    show Leaves _ (pure _)
    cases w.t <;> exact wMonoB_of rfl
  | «show» k g =>
    simp only [host, showing]
    rcases ht : w.t with _ | t
    · exact wMonoB_refl w
    rcases hs : w.slots k with _ | e
    · dsimp only
      by_cases hk : k < S.cap
      · rw [if_pos hk]
        refine leaves_seq' _ fun c => leaves_seq' _ fun v => ?_
        dsimp only [showPost]
        split <;> exact leaves_seq' _ fun u => wMonoB_update (wMonoB_refl w) k _ fun e' he => by rw [hs] at he; cases he
      · rw [if_neg hk]; exact wMonoB_refl w
    · exact wMonoB_refl w
  | bind k msg w1 =>
    simp only [host, common]
    rcases ht : w.t with _ | t
    · exact wMonoB_refl w
    rcases hs : w.slots k with _ | e
    · exact wMonoB_refl w
    dsimp only
    rcases hb : e.bound with _ | bb
    · refine leaves_seq (bindPre_monoB a t msg w) fun c hc => ?_
      rcases hv : e.v with _ | v0
      · exact leaves_seq' _ fun v => by
          dsimp only [bindPost]
          exact leaves_seq' _ fun u => wMonoB_update hc k _ fun e' he => by
            rw [hs] at he; cases he
            refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
            intro h; rw [hv] at h; cases h
      · dsimp only
        show Leaves _ (pure v0 >>= _)
        rw [pure_bind]
        dsimp only [bindPost]
        exact leaves_seq' _ fun u => wMonoB_update hc k _ fun e' he => by
          rw [hs] at he; cases he
          refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
          intro _; rw [hv]
    · exact wMonoB_refl w
  | answer k =>
    show Leaves _ (pure _)
    rcases hs : w.slots k with _ | e
    · exact wMonoB_refl w
    · dsimp only
      split
      · exact wMonoB_update (wMonoB_refl w) k _ fun e' he => by
          rw [hs] at he; cases he; exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
      · exact wMonoB_refl w

/-- **A bad state of the game that reads `H` at showing stays bad.** -/
theorem badB_mono {w w' : W} {T T' : Tb} (hm : WMonoB w w') (hT : ∀ y, T y ≠ none → T' y = T y)
    (hbs : ∀ k e, w.slots k = some e → e.bound.isSome → ∃ e', w'.slots k = some e' ∧ e'.bound.isSome ∧ e'.salted = e.salted)
    (ho : ∀ z, w.own z ≠ none → w'.own z ≠ none) (hb : BadB (S := S) w T) : BadB (S := S) w' T' := by
  have hT2 : ∀ y, T y ≠ none → T' y ≠ none := fun y hy => by rw [hT y hy]; exact hy
  rcases hb with ⟨k, e, hk, hc⟩ | ⟨j, k, ej, ek, hjk, hj, hk, hc⟩ | ⟨k, hall, hload⟩ | ⟨k, e, pt, hk, hbk, hs, hc⟩
  · obtain ⟨e', hk', hi, hp, -⟩ := hm k e hk
    refine .inl ⟨k, e', hk', ?_⟩
    rcases hc with c | c
    · exact .inl (by rw [hi]; exact hT2 _ c)
    · exact .inr (by rw [hp]; exact hT2 _ c)
  · obtain ⟨ej', hj', ij, pj, -⟩ := hm j ej hj
    obtain ⟨ek', hk', ik, pk, -⟩ := hm k ek hk
    exact .inr (.inl ⟨j, k, ej', ek', hjk, hj', hk', by rw [ij, pj, ik, pk]; exact hc⟩)
  · refine .inr (.inr (.inl ⟨k, fun i hi => ?_, fun h => hload fun j => ?_⟩))
    · obtain ⟨e, v, u, he, hv, hu⟩ := hall i hi
      obtain ⟨e', he', -, -, hv', -⟩ := hm i e he
      exact ⟨e', v, u, he', by rw [hv' (by rw [hv]; rfl), hv], by rw [hT _ (by rw [hu]; simp), hu]⟩
    · have hs : ∀ i ≤ k, sessOf w' T' i = sessOf w T i := fun i hi => by
        obtain ⟨e, v, u, he, hv, hu⟩ := hall i hi
        obtain ⟨e', he', -, -, hv', hm', hy', hg'⟩ := hm i e he
        unfold sessOf
        rw [he, he']
        simp only [Option.map_some]
        rw [hv' (by rw [hv]; rfl), hm', hy', hg', hv, Option.getD_some, hT _ (by rw [hu]; simp)]
      have := h j
      unfold load at this ⊢
      rwa [Finset.sum_congr rfl fun i hi => by rw [hs i (by simpa [Nat.lt_succ_iff] using hi)]] at this
  · obtain ⟨e', hk', hb', hs'⟩ := hbs k e hk hbk
    refine .inr (.inr (.inr ⟨k, e', pt, hk', hb', by rw [hs', hs], ?_⟩))
    rcases hc with c | c | ⟨j, ej, hjk, hj, hbj, hsj⟩
    · exact .inl (hT2 _ c)
    · exact .inr (.inl (ho _ c))
    · obtain ⟨ej', hj', hbj', hsj'⟩ := hbs j ej hj hbj
      exact .inr (.inr ⟨j, ej', hjk, hj', hbj', by rw [hsj', hsj]⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

/-- The key's encoding in a state, if the key is fixed. -/
def pkOf (a : Rho × Mat) (w : W) : Bytes := match w.t with
  | some t => (PK.of a t).encode
  | none => []

/-- Clashes of the first 64 bytes that the end of the game needs to be absent, among the values of `H` as the adversary
sees it: one whose first 64 bytes are a slot's private digest; one whose first 64 bytes are a bound slot's salted digest,
at a point other than that binding's digest input; one whose first 64 bytes are those of its own point. -/
def ClashB (a : Rho × Mat) (w : W) (T : Tb) : Prop :=
  ∃ x vx, view w T x = some vx ∧ (
    (∃ k e, w.slots k = some e ∧ take 64 vx = e.muD) ∨
    (∃ k e msg salt p h0, w.slots k = some e ∧ e.bound = some (msg, salt) ∧ e.salted = some p ∧
      take 64 vx = List.take 64 p ∧ view w T (pkOf a w) = some h0 ∧ x ≠ take 64 h0 ++ formatted salt msg) ∨
    take 64 vx = List.take 64 x)

/-- Each bound slot's salted digest is the first 64 bytes of the value at its digest input, as the adversary sees it. -/
def InvB (a : Rho × Mat) (w : W) (T : Tb) : Prop :=
  ∀ k e msg salt p, w.slots k = some e → e.bound = some (msg, salt) → e.salted = some p →
    ∃ h0 hX, view w T (pkOf a w) = some h0 ∧ view w T (take 64 h0 ++ formatted salt msg) = some hX ∧
      List.take 64 p = take 64 hX

/-- What the game that reads `H` at showing ends with: the chance of a bad state or a clash. -/
def badB (o₀ : S.Off) (𝒜 : Adversary S) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
    mean (lawWith (under roH (host S a o₀ true true false none)) (𝒜 a) (W.start s, fun _ => none))
      fun r => ind (BadB (S := S) r.2.1 r.2.2 ∨ ClashB a r.2.1 r.2.2)
end Freshet.Core.Games
