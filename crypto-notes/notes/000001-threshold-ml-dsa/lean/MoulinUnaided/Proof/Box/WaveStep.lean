import MoulinUnaided.Proof.Box.WaveFrame
import MoulinUnaided.Proof.Box.WaveLocal
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
open scoped ENNReal
variable {G : Setup} (O : Table)

abbrev Outcome (G : Setup) := Msg × Request G × Bool
def logged (s : State G) (o : Outcome G) : List (Tag G) :=
  if o.2.2 then (o.2.1.party, o.2.1.run, o.2.1.seen, none) :: s.tags else s.tags
def settle (s : State G) (c : ℕ) (o : Option (Outcome G)) : Option Msg × State G :=
  (o.map (·.1), o.elim s fun o => reset s c o.2.1 (logged s o))
variable (u : Run G) (a : Request G)
def picksOf (y : Tn → Fin 256 → Moulin.F) (ts : Tn → Option Ready) : Tn → Option Chal := fun i =>
  (ts i).bind fun t => (O.pick u.row a.A a.mu (wTilde u.row a.A t.rows.test.tie (y i))).map (·.c)
def nextOf (y : Tn → Fin 256 → Moulin.F) (ts : Tn → Option Ready) (picks : Tn → Option Chal) : Tn → Option Tested := fun i =>
  (ts i).bind fun t => (picks i).map fun ch => ⟨∑ g, (digitLine (t.rows.digit g) (a.dw i) g).sigma (y i g),
    testLine t.rows.test u.row ch a.d.v, t.rows.cell, t.rows.cover, t.y1⟩
def afterTwo (y : Tn → Fin 256 → Moulin.F) (ts : Tn → Option Ready) : Outcome G :=
  let L := .two y :: a.seen; let picks := picksOf O u a y ts; let next := nextOf u a y ts picks
  let b := { a with seen := L, picks := picks, W := y }
  if ∀ i, next i = none then (.quiet, { b with attempts := .done }, false) else
    (.quiet, { b with attempts := .three next, out3 := (L, fun i => (next i).map (·.test.sent (Least u.parties a.party))) }, true)
def afterThree (y : Tn → Moulin.F) (ts : Tn → Option Tested) : Outcome G := let L := .three y :: a.seen
  (.quiet, { a with
    seen := L, testVal := y, attempts := .four fun i => (ts i).map fun t => ⟨fun g => (t.cover g).unmasked, t.y1⟩
    out4 := (L, fun i => (ts i).map fun t =>
      t.σ + t.test.sigma (y i) + (cellLine t.cell u.row (Moulin.coords (y i) 0)).sigma 0 - phi t.cover) }, true)
def afterFour (y : Tn → Moulin.F) (ts : Tn → Option Covered) : Outcome G :=
  (.cover fun i => (ts i).bind fun t => (a.picks i).map fun ch => answered t.y1 a.ks ch + coverOn t.cover (y i),
    { a with seen := .four y :: a.seen, attempts := .done }, false)
def turnAt (x : Item G) : Option (Outcome G) := match x, a.attempts with
  | .two y, .two ts => afterTwo O u a y ts
  | .three y, .three ts => afterThree u a y ts
  | .four y, .four ts => afterFour a y ts
  | _, _ => none
def unpadAt (T : Seen G → Prop) : Option (Outcome G) := match a.out2, a.out3, a.out4 with
  | some v, _, _ => if T a.start then some (.digits v, { a with out2 := none }, false) else none
  | none, some (L, v), _ => if T L then some (.values v, { a with out3 := none }, false) else none
  | none, none, some (L, v) => if T L then some (.values v, { a with out4 := none }, false) else none
  | none, none, none => none
variable {u a} {s : State G} {c : ℕ}
theorem turn_eq (x : Item G) : fixed O (s.turn u c a x) =
    PMF.pure ((turnAt O u a x).map fun o => (o.1, reset s c o.2.1 (logged s o))) := by
  by_cases h : ∃ y ts, x = .two y ∧ a.attempts = .two ts
  · obtain ⟨y, ts, rfl, e⟩ := h
    simp only [State.turn, turnAt, e]
    rw [fixed_bind, fixed_each_pure O (a := curry (picksOf O u a y ts)) fun b => fixed_each_pure O fun i => by
      show _ = PMF.pure ((ts (b, i)).bind _)
      cases ts (b, i) <;> simp [PMF.pure_map], PMF.pure_bind, fixed_pure, uncurry_curry, afterTwo]
    refine congrArg PMF.pure ?_
    split_ifs with h h' h'
    exacts [rfl, (h' h).elim, (h h').elim, rfl]
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, tries, _, _, _⟩ := a
    cases x <;> cases tries <;> first | rfl | exact (h ⟨_, _, rfl, rfl⟩).elim
theorem answer_turn (ha : s.requests[c]? = some a) (hu : s.runs[a.run]? = some u) (x : Item G) :
    fixed O (answer (.turn c x) s) = PMF.pure (settle s c (turnAt O u a x)) := by
  simp only [answer, State.inRequest, State.inRun, ha, hu, Option.elim, fixed_tried, turn_eq, PMF.pure_map]
  cases turnAt O u a x <;> rfl
theorem unpad_eq : s.unpad u c a = (unpadAt a (s.Tagged u.parties a.run ·)).map fun o => (o.1, reset s c o.2.1 (logged s o)) := by
  unfold State.unpad unpadAt
  split <;> simp only [*] <;> (try split_ifs) <;> rfl
theorem answer_unpad (ha : s.requests[c]? = some a) (hu : s.runs[a.run]? = some u) :
    fixed O (answer (.unpad c) s) = PMF.pure (settle s c (unpadAt a (s.Tagged u.parties a.run ·))) := by
  simp only [answer, State.inRequest, State.inRun, ha, hu, Option.elim, fixed_tried, fixed_pure, PMF.pure_map, unpad_eq]
  cases unpadAt a (s.Tagged u.parties a.run ·) <;> rfl
def Stays (a : Request G) (o : Option (Outcome G)) : Prop := ∀ x ∈ o, x.2.1.run = a.run ∧ x.2.1.party = a.party
theorem stays_turn (x : Item G) : Stays a (turnAt O u a x) := by
  intro o ho
  unfold turnAt at ho
  split at ho <;> cases ho
  · unfold afterTwo; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, rfl⟩
theorem stays_unpad (T) : Stays a (unpadAt a T) := by
  intro o ho
  unfold unpadAt at ho
  split at ho <;> (try split_ifs at ho) <;> cases ho <;> exact ⟨rfl, rfl⟩

variable {O} {D : Duo G} {P : Finset (Party G)} {key : StoredShare}
theorem settle_other (hl : ¬ D.1.s.Leads a.run a.party) {o : Option (Outcome G)} (ho : Stays a o) (n : Noises G) :
    settle (D.plus O n) c o = ((settle D.1.s c o).1, (D.set (settle D.1.s c o).2).plus O n) := by
  cases o with
  | none => rfl
  | some o =>
    have e := D.plus_wave O n c o.2.1
    rw [Duo.onWave_other O n (by rw [(ho o rfl).1, (ho o rfl).2]; exact hl)] at e
    exact congrArg (fun s : State G => (some o.1, { s with tags := logged D.1.s o })) e.symm
theorem led_cases (f : D.Facts O) (c : ℕ) : (∃ a P key, Led D c a P key) ∨ D.1.s.led c = none ∧ (D.1.s.requests[c]? = none ∨
    ∃ a u, D.1.s.requests[c]? = some a ∧ D.1.s.runs[a.run]? = some u ∧ ¬ D.1.s.Leads a.run a.party) := by
  cases ha : D.1.s.requests[c]? with
  | none => exact .inr ⟨by simp [State.led, ha], .inl rfl⟩
  | some a =>
    obtain ⟨P, key, hu⟩ := f.started a (List.mem_of_getElem? ha)
    by_cases hl : lead P = some a.party
    · exact .inl ⟨a, P, key, ha, hu, hl⟩
    · exact .inr ⟨by simp [State.led, ha, hu, Run.parties, hl], .inr ⟨a, _, rfl, hu, fun h => hl ((State.leads_iff hu).1 h)⟩⟩
theorem couples_other {c : ℕ} (hl : D.1.s.led c = none) (h : D.1.s.requests[c]? = none ∨
    ∃ a u, D.1.s.requests[c]? = some a ∧ D.1.s.runs[a.run]? = some u ∧ ¬ D.1.s.Leads a.run a.party) :
    (∀ x, Couples O D (.turn c x)) ∧ Couples O D (.unpad c) := by
  refine ⟨fun x => couples_play (by simp only [Sim.judged, hl]) fun n => ?_,
    couples_play (by simp only [Sim.judged, hl]) fun n => ?_⟩ <;> rcases h with h | ⟨a, u, ha, hu, h⟩
  · simp only [answer, State.inRequest, D.plus_wave_at, h, Option.map_none, Option.elim, fixed_pure, PMF.pure_map]
  · rw [answer_turn O ha hu, answer_turn O (s := D.plus O n) (c := c) (a := a)
      (by rw [D.plus_wave_at, ha, Option.map_some, Duo.onWave_other O n h]) hu, PMF.pure_map, settle_other h (stays_turn O x)]
  · simp only [answer, State.inRequest, D.plus_wave_at, h, Option.map_none, Option.elim, fixed_pure, PMF.pure_map]
  · rw [answer_unpad O ha hu, answer_unpad O (s := D.plus O n) (c := c) (a := a)
      (by rw [D.plus_wave_at, ha, Option.map_some, Duo.onWave_other O n h]) hu, PMF.pure_map]
    exact congrArg PMF.pure (settle_other h (stays_unpad _) n)

theorem Led.led (h : Led D c a P key) : D.1.s.led c = some (.batch P key, a) := by
  simp [State.led, h.wave, h.run, Run.parties, h.lead]
theorem Led.plus (h : Led D c a P key) (n : Noises G) :
    (D.plus O n).requests[c]? = some ((D.known O n a.run (.batch P key)).wave (nth n a.run) a) := by
  rw [D.plus_wave_at, h.wave, Option.map_some, Duo.onWave_lead O n h.run h.lead]
abbrev moved {U : Type} (φ : Tn → Moves U) (v : Noise) (w : Tn → Local × U) : Tn → Local := fun i => (φ i (v.try i, w i)).1
abbrev drawn {U : Type} (φ : Tn → Moves U) (v : Noise) (w : Tn → Local × U) : Tn → U := fun i => (φ i (v.try i, w i)).2
theorem couples_moved {U : Type} [Fintype U] [Nonempty U] {x : Call G} {r : ℕ} (hr : r < G.runs) {φ : Tn → Moves U}
    {ε : Tn → ℝ≥0∞} (hφ : ∀ i, Carries (φ i) (ε i)) (cost : ∑ i, ε i ≤ D.1.s.lawCost x * unit)
    {S : (Tn → U) → x.Reply × Duo G} (sim : fixed O (both x D) = (unif (Tn → U)).map S)
    (real : ∀ n w, fixed O (answer x (D.plus O n)) = PMF.pure ((S (drawn φ (nth n r) w)).1,
      (S (drawn φ (nth n r) w)).2.plus O (put n r (moved φ (nth n r) w)))) : Couples O D x := fun F hF => by
  rw [sim, mean_map]
  exact (tries_le hr hφ (sim := fun u n => F ((S u).1, (S u).2.plus O n)) (fun _ _ => hF _) fun n w => by
    rw [real n w, mean_pure]).trans (add_le_add le_rfl cost)
structure Same (a b : Request G) : Prop where
  W : b.W = a.W
  dw : b.dw = a.dw
  A : b.A = a.A
  picks : b.picks = a.picks
  d : b.d = a.d
namespace Same
variable {b : Request G} (h : Same a b) (K : Known) (v v' : Noise) (i : Tn)
include h
theorem trueW : K.TrueW i b = K.TrueW i a := by rw [Known.TrueW, Known.TrueW, h.W, h.dw, h.A]
theorem gvOn : K.gvOn i b = K.gvOn i a := by rw [Known.gvOn, Known.gvOn, h.picks]
theorem clean (e : b.testVal = a.testVal) : K.Clean i b = K.Clean i a := by rw [Known.Clean, Known.Clean, h.trueW, h.gvOn, e]
theorem gated : K.gated v i b = K.gated v i a := funext fun t => by simp only [Known.gated, h.trueW, h.gvOn]
theorem covered (e : b.testVal = a.testVal) (e' : b.out4 = a.out4) : K.covered v i b = K.covered v i a := funext fun t => by
  simp only [Known.covered, h.clean K i e, e']
theorem out2 (e : b.out2 = a.out2) : (K.wave v a).out2 = (K.wave v' b).out2 := by simp only [Known.wave, e, h.A]
theorem out3 (e : b.out3 = a.out3) : (K.wave v a).out3 = (K.wave v' b).out3 := by
  simp only [Known.wave, e, h.gvOn, h.picks, h.d]
theorem out4 (e : b.out4 = a.out4) (e' : b.testVal = a.testVal) (e'' : b.attempts = a.attempts) :
    (K.wave v a).out4 = (K.wave v b).out4 := by simp only [Known.wave, e, h.clean K _ e', e'']
theorem tries (e : b.out4 = a.out4) (e' : b.testVal = a.testVal) (e'' : b.attempts = a.attempts) :
    (K.wave v a).attempts = (K.wave v b).attempts := by
  simp only [Known.wave, e'', h.A, h.gated, h.covered K v _ e' e]
end Same
theorem out4_none {b : Request G} (K : Known) (v v' : Noise) (h : a.out4 = none) (h' : b.out4 = none) :
    (K.wave v a).out4 = (K.wave v' b).out4 := by simp only [Known.wave, h, h', Option.map_none]
def lift (K : Known) (v : Noise) (o : Outcome G) : Outcome G := (o.1, K.wave v o.2.1, o.2.2)
theorem couples_turn (f : D.Facts O) (h : Led D c a P key) {x : Item G}
    (hx : Sim.judged D.Valid (.turn c x) D.1 = D.1.play (.turn c x)) {o : Outcome G}
    (ho : turnAt O (.batch P key) a x = some o) {φ : Tn → Moves Unit} (hφ : ∀ i, Carries (φ i) 0)
    (out : ∀ i ∉ a.took, φ i = keep) (step : ∀ n w, let K := D.known O n a.run (.batch P key); let v := nth n a.run
      turnAt O (.batch P key) (K.wave v a) x = some (lift K (v.setTry (moved φ v w)) o)) : Couples O D (.turn c x) := by
  refine couples_moved (f.run_lt h.run) hφ (by simp) (S := fun _ => (some o.1, D.set (reset D.1.s c o.2.1 (logged D.1.s o))))
    ?_ fun n w => ?_
  · rw [both_play O hx, answer_turn O h.wave h.run, ho, PMF.pure_map]
    exact (PMF.map_const ..).symm
  · have st := stays_turn O x o ho
    rw [answer_turn O (h.plus n) h.run, step n w]
    exact congrArg (fun s => PMF.pure (some o.1, s)) (plus_frame (D' := D.set (reset D.1.s c o.2.1 (logged D.1.s o))) f h rfl
      rfl (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) st.1 st.2 n
      fun i hi => congrArg (fun ψ : Moves Unit => (ψ _).1) (out i hi)).symm
end MoulinUnaided.Box.Waves
