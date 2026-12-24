import Pingo.Game.Engine.IdealRel
/-! How the engine's world and the reduction move at a draw, a start, a reply and Verdict. -/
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

section General
variable {G : Setting} (f : G.Func) (i : G.Party) (ν : G.Nonce) {p q : G.Dg}
theorem begun_self (L j P) : (begun f i ν L j p P).pools p = some { P with started := insert i P.started } := by simp [begun]
theorem begun_ne (L j P) (e : q ≠ p) : (begun f i ν L j p P).pools q = f.pools q := update_of_ne e ..
/-- The functionality after a pass. -/
def passing (p : G.Dg) (o : G.Output) (P : G.Pool) (d : G.Dg) : G.Func :=
  { f with runs := f.runs.set i ν (.passed p o), pools := update f.pools p (some { P with digest := some d }) }
theorem passing_self (o P d) : (passing f i ν p o P d).pools p = some { P with digest := some d } := by simp [passing]
theorem passing_ne (o P d) (e : q ≠ p) : (passing f i ν p o P d).pools q = f.pools q := update_of_ne e ..
/-- The simulator after a start. -/
def opened (σ : G.Sim) (i : G.Party) (ν : G.Nonce) (L : G.Lay) (j : Fin G.T) (p : G.Dg) (d : G.Att → Coin.Score) (l : G.Log) : G.Sim :=
  { σ with runs := σ.runs.set i ν (.live L j ⟨p, []⟩), masked := update σ.masked p d, log := l }
theorem stays_passed {r : G.Runs} {i c : G.Party} {ν ν' : G.Nonce} {y : G.Run} (np : ∀ p o, r i ν ≠ .passed p o)
    (h : ∃ o, r c ν' = .passed p o) : ∃ o, r.set i ν y c ν' = .passed p o := by
  obtain ⟨o, h⟩ := h
  exact ⟨o, (set_ne _ _ (by rintro ⟨rfl, rfl⟩; exact np _ _ h)).trans h⟩
theorem was_used {r : G.Runs} {i c : G.Party} {ν ν' : G.Nonce} {y : G.Run} (e : ¬ (c = i ∧ ν' = ν))
    (h : r.set i ν y c ν' ≠ .unused) : r c ν' ≠ .unused := by rwa [set_ne _ _ e] at h
end General

theorem unif_any {α : Type} (a b : Fintype α) [c : Nonempty α] : @unif α a c = @unif α b c := by
  rw [Subsingleton.elim a b]

theorem poolAt_inj {x y : Layout Γ × (Place Γ → Salt)} (e : poolAt x = poolAt y) : x = y := by
  injection e with e; injection e with e; injection e with a b; exact Prod.ext a b

theorem Base.set (h : Base φ s u R g t) {ν : Salt} {r : (κ.setting C).Run} {w : Watch (κ.setting C)} (hn : w.names = u.1.names)
    (hd : u.1.drawn ⊆ w.drawn) (hi : (i, ν) ∈ w.drawn) (np : ∀ p o, u.2.2.1.runs i ν ≠ .passed p o) :
    Base φ s (w, u.2.1, { u.2.2.1 with runs := u.2.2.1.runs.set i ν r }, u.2.2.2) R g t := by
  refine ⟨h.alike, h.bad, h.state, h.tables, h.chain, h.tapes, h.fair, h.hid, h.known, h.known', h.runs, h.masked, h.log,
    hn ▸ h.one, hn ▸ h.bits, hn ▸ h.pool, hn ▸ h.empty, hn ▸ h.started, fun p L c k => ?_, fun c ν' k => ?_⟩
  · obtain ⟨list, a, b⟩ := h.passed p L c k
    exact ⟨list, hn ▸ a, fun j e => stays_passed np (b j e)⟩
  · by_cases e : c = i ∧ ν' = ν
    · rw [e.1, e.2]; exact hi
    · exact hd (h.drawn _ _ (was_used e k))

theorem Base.sim (h : Base φ s u R g t) {σ σ' : (κ.setting C).Sim} (hk : σ.known = u.2.1.known) (e1 : σ'.runs = σ.runs)
    (e2 : σ'.masked = σ.masked) (e3 : σ'.log = σ.log) : Base φ s (u.1, σ, u.2.2) { R with sim := σ' } g t :=
  ⟨h.alike, h.bad, h.state, h.tables, h.chain, h.tapes, h.fair, h.hid, h.known, hk.trans h.known', e1, e2, e3,
    h.one, h.bits, h.pool, h.empty, h.started, h.passed, h.drawn⟩

theorem Base.link (h : Base φ s u R g t) (z : κ.Chain) (a : Dig × κ.bare.Coins) :
    Base φ s (u.1, u.2.1, u.2.2.1, update u.2.2.2 (.chain z.1 z.2.1 z.2.2) (some a)) { R with chain := update R.chain z (some a) } g t := by
  refine ⟨h.alike, h.bad, h.state, ⟨h.tables.1, fun x => ?_⟩, fun y => ?_, h.tapes, h.fair, h.hid, h.known, h.known', h.runs,
    h.masked, h.log, h.one, h.bits, h.pool, h.empty, h.started, h.passed, h.drawn⟩
  · exact (update_of_ne (by exact fun k => by cases k) _ _).trans (h.tables.2 x)
  · by_cases k : y = z
    · subst k; simp only [update_self]
    · simp only [update_of_ne k]
      exact (update_of_ne (fun e => k (have := Hash.chain.inj e; Prod.ext this.1 (Prod.ext this.2.1 this.2.2))) _ _).trans (h.chain y)

theorem Base.name (h : Base φ s u R g t) (x : Layout Γ × (Place Γ → Salt)) (p : Dig) :
    Base φ s (u.1, u.2.1, u.2.2.1, update u.2.2.2 (.name x) (some p)) R g (update t (poolAt x) (some p)) := by
  refine ⟨h.alike, h.bad, h.state, ⟨fun y hy => ?_, fun y => ?_⟩, fun y => ?_, h.tapes, h.fair, h.hid, h.known, h.known', h.runs,
    h.masked, h.log, h.one, h.bits, h.pool, h.empty, h.started, h.passed, h.drawn⟩
  · rw [update_of_ne (hy x)]; exact h.tables.1 y hy
  · by_cases k : y = x
    · subst k; simp only [update_self]; rfl
    · rw [update_of_ne (fun e => k (poolAt_inj e))]
      exact (update_of_ne (fun e => k (Hash.name.inj e)) _ _).trans (h.tables.2 y)
  · exact (update_of_ne (by exact fun k => by cases k) _ _).trans (h.chain y)

theorem name_coupled (h : Base φ s u R g t) (x : Layout Γ × (Place Γ → Salt)) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = update u.2.2.2 (.name x) (some r.1) ∧ r'.2 = update t (poolAt x) (some r'.1)) 1 0
      (ro (Hash.law (κ.setting C)) (.name x) u.2.2.2) (ro (laws Γ) (poolAt x) t) :=
  cmono (ro_coupled (V := Hash.Ans (κ.setting C)) (V' := Ora.Ans) (ν := Hash.law _) (ν' := laws Γ) (z := .name x)
    (z' := poolAt x) (Equiv.refl Dig) (PMF.map_id (unif Dig))
    (Option.map_id'.trans (h.tables.2 x))) fun _ _ h => h

theorem link_coupled {σ : Type} {G : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ)} (h : Base φ s u R g t) (z : κ.Chain) (v : σ) :
    Coupled (fun r r' => r.2 = update u.2.2.2 (.chain z.1 z.2.1 z.2.2) (some r.1) ∧
        r' = ((r.1, { R with chain := update R.chain z (some r.1) }), v)) 1 0
      (ro (Hash.law (κ.setting C)) (.chain z.1 z.2.1 z.2.2) u.2.2.2) (lawWith G (R.link z) v) := by
  have e := h.chain z
  unfold Relay.link
  cases k : R.chain z with
  | some a =>
    rw [k] at e
    rw [ro_some _ e]
    exact .pure ⟨by rw [← e, update_eq_self], by rw [← k, update_eq_self]⟩
  | none =>
    rw [k] at e
    simp only [ro_none _ e, Option.elim, lawWith_map, lawWith_sample, PMF.map_comp]
    rw [show Hash.law (κ.setting C) (.chain z.1 z.2.1 z.2.2) = unif (Dig × κ.bare.Coins) from unif_any _ _]
    exact cmap_same _ fun a _ => ⟨rfl, rfl⟩

/-- The pool that a start finds or makes. -/
def poolAfter (φ : Fixed κ C) (u : World' κ C) (L : Layout Γ) (p : Dig) : (κ.setting C).Pool :=
  (u.2.2.1.pools p).getD ⟨κ.lay L, fun a => (Γ.circuit.coin (φ.ρ p a) : ℤ), ∅, none⟩
theorem poolOf_eager (L : Layout Γ) (p : Dig) : poolOf (eager φ.ρ) u.2.2.1 (κ.lay L) p = .pure (poolAfter φ u L p) := by
  unfold poolOf poolAfter
  cases u.2.2.1.pools p with
  | some P => rfl
  | none => exact PMF.pure_map _ _
theorem Base.after (h : Base φ s u R g t) {x : Layout Γ × (Place Γ → Salt)} {p : Dig} (new : ∀ y, (y, p) ∈ u.1.names → y = x) :
    (poolAfter φ u x.1 p).lay = κ.lay x.1 ∧ (poolAfter φ u x.1 p).coins = (fun a => (Γ.circuit.coin (φ.ρ p a) : ℤ)) ∧
      (poolAfter φ u x.1 p).started = R.started p ∧ (poolAfter φ u x.1 p).digest = R.named p := by
  by_cases k : ∃ y, (y, p) ∈ u.1.names
  · obtain ⟨y, k⟩ := k
    obtain rfl := new y k
    obtain ⟨P, e, a⟩ := h.pool _ _ k
    rwa [poolAfter, e]
  · obtain ⟨a, b, c⟩ := h.empty p k
    rw [poolAfter, a, b, c]
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem Base.begin (h : Base φ s u R g t) {L : Layout Γ} {list : Place Γ → Salt} {p : Dig} {ν : Salt} {j : Place Γ}
    (new : ∀ y, (y, p) ∈ u.1.names → y = (L, list)) (hd : u.2.2.1.runs i ν = .drawn) (hi : i ∉ C) {w : Watch (κ.setting C)}
    (hn : w.names = insert ((L, list), p) u.1.names) (hw : w.drawn = u.1.drawn) {b}
    (hb : Agree (G := κ.setting C) (κ.lay L) b (bitsAt κ φ.T p)) :
    Base φ s (w, u.2.1, begun u.2.2.1 i ν (κ.lay L) j p (poolAfter φ u L p), u.2.2.2)
      { R with bits := update R.bits p b, started := update R.started p (insert i (R.started p)) }
      { g with shared := (g.shared.answer g.log.Corrupt (some i) (.start p L)).2 } t := by
  have mem : ∀ {y q}, (y, q) ∈ w.names → q = p ∧ y = (L, list) ∨ q ≠ p ∧ (y, q) ∈ u.1.names := fun {y q} k => by
    rw [hn] at k
    by_cases e : q = p
    · subst e; exact .inl ⟨rfl, k.elim (fun k => (Prod.mk.inj k).1) (new y)⟩
    · exact .inr ⟨e, k.resolve_left fun k => e (Prod.mk.inj k).2⟩
  obtain ⟨a1, a2, a3, a4⟩ := h.after new
  refine ⟨h.alike, h.bad, h.state, h.tables, h.chain, h.tapes, h.fair, h.hid, h.known, h.known', h.runs, h.masked, h.log,
    fun x y q k k' => ?_, fun x q k => ?_, fun x q k => ?_, fun q k => ?_, fun x q c k k' => ?_, fun q M c k => ?_, fun c ν' k => ?_⟩
  · rcases mem k with ⟨rfl, rfl⟩ | ⟨e, k⟩ <;> rcases mem k' with ⟨e', rfl⟩ | ⟨e', k'⟩
    exacts [rfl, absurd rfl e', absurd e' e, h.one _ _ _ k k']
  · rcases mem k with ⟨rfl, rfl⟩ | ⟨e, k⟩
    · simpa only [update_self] using hb
    · simpa only [update_of_ne e] using h.bits _ _ k
  · rcases mem k with ⟨rfl, rfl⟩ | ⟨e, k⟩
    · exact ⟨_, begun_self .., a1, a2, by simp only [update_self, ← a3]; ext; simp, a4⟩
    · simpa only [begun_ne _ _ _ _ _ _ e, update_of_ne e] using h.pool _ _ k
  · have e : q ≠ p := fun e => k ⟨(L, list), by rw [hn, e]; exact Set.mem_insert ..⟩
    simpa only [begun_ne _ _ _ _ _ _ e, update_of_ne e] using h.empty q fun ⟨y, a⟩ => k ⟨y, by rw [hn]; exact .inr a⟩
  · rcases mem k with ⟨rfl, rfl⟩ | ⟨e, k⟩
    · simp only [update_self, mem_insert] at k'
      rcases k' with rfl | k'
      · exact .inr ⟨rfl, rfl, rfl, fun a => hi ((h.bad _).1 a)⟩
      · by_cases z : ∃ y, (y, q) ∈ u.1.names
        · obtain ⟨y, z⟩ := z
          obtain rfl := new y z
          exact .inl (h.started _ _ _ z k')
        · rw [(h.empty q z).2.1] at k'; cases k'
    · exact .inl (h.started _ _ _ k (by simpa only [update_of_ne e] using k'))
  · obtain ⟨l, a, b⟩ := h.passed q M c k
    exact ⟨l, by rw [hn]; exact .inr a, fun j e => stays_passed (fun _ _ d => by rw [hd] at d; cases d) (b j e)⟩
  · rw [hw]
    by_cases e : c = i ∧ ν' = ν
    · rw [e.1, e.2]; exact h.drawn _ _ (by rw [hd]; exact fun k => by cases k)
    · exact h.drawn _ _ (was_used e k)

theorem Base.unpassed (h : Base φ s u R g t) {L : Layout Γ} {list : Place Γ → Salt} {p : Dig} {j : Place Γ}
    (k : ((L, list), p) ∈ u.1.names) (hj : L.S j = i) {v} (hl : u.2.2.1.runs i (list j) = .live (κ.lay L) j v) :
    g.shared.passed p L i = none := by
  by_contra e
  obtain ⟨l, a, b⟩ := h.passed p L i e
  obtain ⟨o, d⟩ := b j hj
  cases h.one _ _ _ a k
  rw [hl] at d; cases d

theorem Base.pass (h : Base φ s u R g t) {L : Layout Γ} {list : Place Γ → Salt} {p d : Dig} {j : Place Γ}
    (k : ((L, list), p) ∈ u.1.names) (hj : L.S j = i) {v} (hl : u.2.2.1.runs i (list j) = .live (κ.lay L) j v) {P o}
    (hP : u.2.2.1.pools p = some P) :
    Base φ s (u.1, u.2.1, passing u.2.2.1 i (list j) p o P d, u.2.2.2) { R with named := update R.named p (some d) }
      { g with shared := { g.shared with
        passed := fun q M l => if q = p ∧ M = L ∧ l = i then some d else g.shared.passed q M l } } t := by
  refine ⟨h.alike, h.bad, h.state, h.tables, h.chain, h.tapes, h.fair, h.hid, h.known, h.known', h.runs, h.masked, h.log,
    h.one, h.bits, fun x q a => ?_, fun q a => ?_, h.started, fun q M c a => ?_, fun c ν' a => ?_⟩
  · by_cases e : q = p
    · subst e
      obtain ⟨P', b, c1, c2, c3, -⟩ := h.pool _ _ a
      cases hP.symm.trans b
      exact ⟨_, passing_self .., c1, c2, c3, by simp only [update_self]⟩
    · simpa only [passing_ne _ _ _ _ _ _ e, update_of_ne e] using h.pool _ _ a
  · have e : q ≠ p := fun e => a ⟨_, e ▸ k⟩
    simpa only [passing_ne _ _ _ _ _ _ e, update_of_ne e] using h.empty q a
  · by_cases e : q = p ∧ M = L ∧ c = i
    · obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨list, k, fun j' e => ⟨o, ?_⟩⟩
      obtain rfl := M.S.injective (e.trans hj.symm)
      exact set_self (G := κ.setting C) u.2.2.1.runs _ _ _
    · obtain ⟨l, b, c⟩ := h.passed q M c (by simpa only [if_neg e] using a)
      exact ⟨l, b, fun j e => stays_passed (fun _ _ d => by rw [hl] at d; cases d) (c j e)⟩
  · by_cases e : c = i ∧ ν' = list j
    · rw [e.1, e.2]; exact h.drawn _ _ (by rw [hl]; exact fun k => by cases k)
    · exact h.drawn _ _ (was_used e a)

/-! ## The simulator inside the reduction -/
section Sim
variable {σ : Type} {G : (x : Move (scheme Γ)) → σ → PMF (x.Reply × σ)} {S : κ.Pages} {L : Layout Γ} {p : Dig} {d : Coins} {v : σ}
  {ν : Salt} {j : Place Γ}
/-- The simulator's state with the known streams of the reduction. -/
abbrev fitted (S : κ.Pages) (R : Relay κ C) : (κ.setting C).Sim := { R.sim with known := some (κ.table C S R.bits) }

theorem simulate_eq (c : (κ.setting C).Call) : lawWith G (Relay.simulate S L p d c R) v =
    (lawWith (under G (Relay.side L p d)) (simulator c (fitted S R)) (R, v)).map fun r =>
      ((r.1.1, { r.2.1 with sim := r.1.2 }), r.2.2) := by
  simp only [Relay.simulate, lawWith_map, lawWith_serve, PMF.map_comp]; rfl

theorem simulate_start {x} (e : opens (G := κ.setting C) i ν x = some (κ.lay L, j)) :
    lawWith G (Relay.simulate S L p d (.start i ν x) R) v =
      (R.sim.log.send (κ.table C S R.bits) (uncurry d) (κ.lay L) j ⟨p, []⟩).map fun o =>
        ((some (p, o.1), { R with
          started := update R.started p (insert i (R.started p))
          sim := opened (fitted S R) i ν (κ.lay L) j p (uncurry d) o.2 }), v) := by
  rw [simulate_eq, simulator, lawWith_call_seq]
  simp only [under, Relay.side, lawWith, pure, PMF.pure_map, PMF.pure_bind, e, lawWith_sample_seq, PMF.map_bind]
  rfl

theorem simulate_reply {y : (κ.setting C).View} (hl : R.sim.runs i ν = .live (κ.lay L) j y) (e : κ.Msg) :
    lawWith G (Relay.simulate S L p d (.reply i ν e) R) v =
      if y.len < last (G := κ.setting C) (κ.lay L) then
        if keep (G := κ.bare) (κ.lay L) (y.len + 1) e = e then (lawWith G (R.link (y.len + 1, y.now, e)) v).bind fun a =>
          match next (G := κ.setting C) (κ.lay L) y e a.1.1 with
          | none => .pure ((.stop, { a.1.2 with sim := { fitted S R with runs := R.sim.runs.set i ν .stopped } }), a.2)
          | some y' => (R.sim.log.send (κ.table C S R.bits) (R.sim.masked y.pid) (κ.lay L) j y').map fun o =>
            ((o.1, { a.1.2 with sim := { fitted S R with runs := R.sim.runs.set i ν (.live (κ.lay L) j y'), log := o.2 } }), a.2)
        else .pure ((.stop, { R with sim := { fitted S R with runs := R.sim.runs.set i ν .stopped } }), v)
      else .pure ((.stop, { R with sim := fitted S R }), v) := by
  rw [simulate_eq, simulator]
  simp only [hl]
  split_ifs with a b
  · rw [advance_eq, if_pos b, lawWith_seq, lawWith_map, lawWith_call, under, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [comp]
    cases next (G := κ.setting C) (κ.lay L) y e r.1.1
    · exact PMF.pure_map _ _
    · simp only [lawWith_sample_seq, PMF.map_bind, lawWith, pure, PMF.pure_map]; rfl
  · rw [advance_eq, if_neg b]; exact PMF.pure_map _ _
  · exact PMF.pure_map _ _

theorem simulate_verdict {y : (κ.setting C).View} (hl : R.sim.runs i ν = .live (κ.lay L) j y) (a : κ.K) :
    lawWith G (Relay.simulate S L p d (.verdict i ν a) R) v =
      if y.len < last (G := κ.setting C) (κ.lay L) then .pure (((), { R with sim := fitted S R }), v) else
        (lawWith G (Relay.side L p d (.judge i ν
          (if R.sim.log.Passes (κ.table C S R.bits) (κ.lay L) j y a then some y.now else none)) R) v).map fun r =>
          (((), { r.1.2 with sim := { fitted S R with runs := R.sim.runs.set i ν .stopped } }), r.2) := by
  rw [simulate_eq, simulator]
  simp only [hl]
  by_cases k : y.len < last (G := κ.setting C) (κ.lay L)
  · rw [if_pos k, if_pos k]; exact PMF.pure_map _ _
  · rw [if_neg k, if_neg k, lawWith_map, lawWith_call, under, PMF.map_comp, PMF.map_comp]; rfl
end Sim
end Pingo.Game.Engine
