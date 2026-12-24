import Ml87.Glaze.Joined.Proof.Wire.Track
-- A copy of `Glaze.Joined.Proof.Wire.Keep` at the constants of ML-DSA-87.
/-! # The calls of the network and of members keep the record and the seats -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire
open Common hiding Vec
open Function Classical
open Finset hiding image
open Moulin.Engine (World Crs)
open MoulinUnaided.EngineWire (Suite Message)
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {r : ℕ} {s : Crs (setup Γ C)} {z : Record Φ} {D D' : Channel Γ C} {w w' : World (setup Γ C)} {c : ℕ}
  {a : Lane (setup Γ C)} {fed : Feeds Γ} {l : Pools Γ} {tab : Table Γ} {p : Late Γ}

theorem _root_.Glaze.Game.Joined.OnEngine.Tied.every {α β : Type} (p : PMF α) (p' : PMF β) : Tied (fun _ _ => True) p p' := fun φ φ' k =>
  mean_le p fun a ha => (mean_const p' (φ a)).ge.trans (mean_mono p' fun b hb => k a ha b hb trivial)
theorem Tracks.entry (h : Tracks z D w) (ha : w.runs[c]? = some a) : ∃ y, z.runs[c]? = some y := ⟨_, List.getElem?_eq_getElem (h.length ▸ (List.getElem?_eq_some_iff.1 ha).1)⟩
theorem Tracks.run (h : Tracks z D w) {y} (hy : z.runs[c]? = some y) : ∃ a, w.runs[c]? = some a := ⟨_, List.getElem?_eq_getElem (h.length ▸ (List.getElem?_eq_some_iff.1 hy).1)⟩
/-- The record shows whether a session is closed. -/
theorem Tracks.ended (h : Tracks z D w) (t : ∀ a ∈ w.runs, Timed a) (ha : w.runs[c]? = some a) (hk : a.kept ≠ none) : (∃ y ∈ z.runs[c]?, z.Ended y.2) ↔ Shut w a := by
  obtain ⟨y, hy⟩ := h.entry ha
  have e := (h.same c a y ha hy).2.2.1 (.inr hk)
  refine ⟨fun ⟨y', hy', p, all⟩ j hj => ?_, fun g => ⟨y, hy, e ▸ (t a (List.mem_of_getElem? ha)).kept hk, fun j hj => ?_⟩⟩
  · cases hy.symm.trans hy'
    obtain ⟨c', q⟩ := List.mem_iff_getElem?.1 (all j (e ▸ hj))
    obtain ⟨b, hb⟩ := h.run q
    obtain ⟨u₁, -, u₂, u₃, -⟩ := h.same c' b _ hb q
    exact ⟨b, List.mem_of_getElem? hb, u₁.symm, (u₂ (.inr (u₃ p))).symm.trans e, Option.isSome_iff_ne_none.2 (u₃ p)⟩
  · obtain ⟨b, hb, rfl, dg, k⟩ := g j (e ▸ hj)
    obtain ⟨c', hb⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨y', q⟩ := h.entry hb
    obtain ⟨u₁, -, u₂, -⟩ := h.same c' b y' hb q
    rw [e, ← dg, ← u₁, ← u₂ (.inr (Option.isSome_iff_ne_none.1 k))]
    exact List.mem_of_getElem? q
theorem Tracks.same_runs (h : Tracks z D w) {z' : Record Φ} (e : w'.runs = w.runs) (e₁ : z'.runs = z.runs) (n : ∀ c ns, D'.nonces c = some ns → z'.nonces c = ns) : Tracks z' D' w' :=
  ⟨by rw [e, e₁, h.length], by rw [e, e₁]; exact h.same, n⟩
theorem past_later {a b : Lane (setup Γ C)} (h : a.Later b) : past a.dg ≤ past b.dg := by have := h.dg.length_le; unfold past; rw [h.task]; omega
theorem Tracks.reply (h : Tracks z D w) (o : Sound r s D w) {x held tags y} (d : Did r s (.reply c x held tags : Act Φ) y D w D' w') {z' : Record Φ}
    (e₁ : z'.runs = if y.isSome then (z.took c x).runs else z.runs) (e₂ : z'.nonces = z.nonces) : Tracks z' D' w' := by
  obtain ⟨m, len, n, d⟩ := d
  refine ⟨?_, fun c' b y' hb hy => ?_, by rw [n, e₂]; exact h.nonces⟩
  · rw [e₁, len, ← h.length]; split; exacts [List.length_modify .., rfl]
  obtain ⟨a, ha⟩ : ∃ a, w.runs[c']? = some a := ⟨_, List.getElem?_eq_getElem (len ▸ (List.getElem?_eq_some_iff.1 hb).1)⟩
  obtain ⟨_, hb', la, -, same, -⟩ := m.old c' a ha
  cases hb.symm.trans hb'
  obtain ⟨y₀, h₀⟩ := h.entry ha
  obtain ⟨u₁, u₂, u₃, u₄, u₅⟩ := h.same c' a y₀ ha h₀
  by_cases k : c = c'
  swap
  · obtain rfl : y₀ = y' := by
      rw [e₁] at hy; split at hy
      · rw [Record.took, List.getElem?_modify_ne _ _ k, h₀] at hy; exact Option.some.inj hy
      · exact Option.some.inj (h₀.symm.trans hy)
    rw [same (by simpa using k)]; exact ⟨u₁, u₂, u₃, u₄, u₅⟩
  subst k
  obtain ⟨_, hb', d₁, d₂, -⟩ := d a ha
  cases hb.symm.trans hb'
  rcases y with _ | msg
  · rw [e₁] at hy
    obtain rfl : y₀ = y' := Option.some.inj (h₀.symm.trans hy)
    refine ⟨u₁.trans la.seat.symm, u₂.trans la.task.symm, fun q => ?_, fun q => ?_, u₅.trans (past_later la)⟩
    · obtain rfl | n := d₁ rfl; exacts [u₃ q, absurd q n]
    · rw [la.done (o.orderly.sane.kept a (List.mem_of_getElem? ha) (Option.isSome_iff_ne_none.2 (u₄ q)))]; exact u₄ q
  · obtain ⟨hw, alive, ns, hn, dg⟩ := d₂ nofun
    rw [e₁, if_pos (by rfl), Record.took, List.getElem?_modify_eq, h₀] at hy
    obtain rfl := Option.some.inj hy
    have e : (y₀.2.1, { x with nonces := if y₀.2.2 = [] then z.nonces c else x.nonces, handle := 0 } :: y₀.2.2) = b.dg := by rw [dg, u₃ (.inl hw), h.nonces c ns hn]; rfl
    refine ⟨u₁.trans la.seat.symm, u₂.trans la.task.symm, fun _ => e, fun q => alive.resolve_left fun k => ?_, (congrArg past e).le⟩
    obtain ⟨⟨e', k'⟩, k⟩ := Option.ne_none_iff_exists'.1 k
    have := ((m.timed b (List.mem_of_getElem? hb)).echo k).1
    rw [← e] at this; dsimp only at q; omega
/-- The record after a member answered its run. -/
def Record.after (z : Record Φ) (c : ℕ) (x : Run Γ) (m : Option (Message Φ)) : Record Φ := if m.isSome then
  { z.took c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ with outbox := if x matches .vouch .. then update z.outbox c m else z.outbox } else z
theorem Record.after_desk (x m) : (z.after c x m).toDesk = z.toDesk := by unfold Record.after; split <;> rfl
theorem reached (h : Seated r s z.toDesk fed w l tab) (t : Tracks z D w) (o : Sound r s D w) {y x m} (q : z.seat y = some c) (e : l y.1 = some p) (hx : (spoken p y.1 y.2)[(fed y).1]? = some x)
    (d : Did r s (.reply c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 default : Act Φ) m D w D' w') :
    Seated r s (z.after c x m).toDesk (update fed y ((fed y).1 + 1, if isOpen x then m.map (linksIn ·.body.vals p.order.quartets) else (fed y).2)) w' l tab ∧ Tracks (z.after c x m) D' w' := by
  refine ⟨?_, t.reply o d (by unfold Record.after; split <;> rfl) (by unfold Record.after; split <;> rfl)⟩
  obtain ⟨_, a, e', ha, -, sat⟩ := h.seat y c q
  cases e.symm.trans e'
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have n3 : (fed y).1 < 3 := by rcases (h.tidy e).spoken y.1 y.2 with ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, ⟨e, -⟩ | ⟨_, -, e⟩⟩⟩ <;> rw [e] at lt <;> simp at lt <;> omega
  obtain ⟨pa, hw⟩ := sat.waits n3
  obtain ⟨b, hb, -, -, k⟩ := d.2.2.2 a ha
  obtain ⟨dg, alive, msg⟩ := k rfl hw ⟨by omega, by omega⟩
  have := h.reached (vals := m.map (·.body.vals)) q e hx d.1 ha hb rfl dg alive msg
  rwa [Option.map_map, ← Record.after_desk (z := z) (c := c) x m] at this

section
variable {σ σ' : Type} {h : (x : Act Φ ⊕ Notice Γ C) → σ → PMF (Two Act.Reply (fun _ => Unit) x × σ)} {h' : (x : Act Φ ⊕ Notice Γ C) → σ' → PMF (Two Act.Reply (fun _ => Unit) x × σ')}
  {ch : σ → Channel Γ C} {wd : σ → World (setup Γ C)} {I : Record Φ → σ → σ' → Prop} {flag : σ' → Prop}
variable (r s wd I) in
/-- The relation holds of the states `b`, `b'` for each record that keeps the seats. -/
def Keeps (z : Record Φ) (w : World (setup Γ C)) (b : σ) (b' : σ') : Prop := ∀ z' : Record Φ, z'.task = z.task → z'.seat = z.seat →
  (∀ fed l tab, Seated r s z.toDesk fed w l tab → Seated r s z'.toDesk fed (wd b) l tab) → I z' b b'
/-- Two games with one channel code below, and related states above it, until the alarm. -/
theorem carry_tied (sound : ∀ z u u', I z u u' → Sound r s (ch u) (wd u))
    (act : ∀ z u u' (x : Act Φ), x.Batch → I z u u' → Tied (fun b b' => b.1 = b'.1 ∧ Did r s x b.1 (ch u) (wd u) (ch b.2) (wd b.2) ∧
      (Keeps r s wd I z (wd u) b.2 b'.2 ∧ (x.Passes b.1 → x.Passed true b.1 (wd u)) ∨ x.Passed false b.1 (wd u) ∧ ∀ v ∈ (h' (.inr none) b'.2).support, flag v.2)) (h (.inl x) u) (h' (.inl x) u'))
    (seat : ∀ (z : Record Φ) u u' id c a, I z u u' → (wd u).runs[c]? = some a → Seats z.toDesk id c a → Tied (fun b b' => ch b.2 = ch u ∧ wd b.2 = wd u ∧ I { z with toDesk := z.toDesk.sit id c a } b.2 b'.2)
      (h (.inr (some (id, a.party, c, a.dg.1))) u) (h' (.inr (some (id, a.party, c, a.dg.1))) u'))
    (ready : ∀ z u u', I z u u' → ∀ c ∈ z.ready, ∃ a, (wd u).runs[c]? = some a ∧ a.wait ≠ none)
    (x : Net Φ) {z u u'} (hI : I z u u') (t : Tracks z (ch u) (wd u)) :
    Tied (fun b b' => b.1 = b'.1 ∧ I b.1.2 b.2 b'.2 ∧ Tracks b.1.2 (ch b.2) (wd b.2) ∨ flag b'.2) (lawWith h (x.carry s z) u) (lawWith h' (x.carry s z) u') := by
  have o := sound _ _ _ hI
  have calm (x : Act Φ) (hx : x.Batch) (np : ∀ y, ¬ x.Passed false y (wd u)) {β : Type} (f : x.Reply → β × Record Φ)
      (k : ∀ y D' w', Did r s x y (ch u) (wd u) D' w' → (f y).2.task = z.task ∧ (f y).2.seat = z.seat ∧ Tracks (f y).2 D' w' ∧
        ∀ fed l tab, Seated r s z.toDesk fed (wd u) l tab → Seated r s (f y).2.toDesk fed w' l tab) :
      Tied (fun b b' => b.1 = b'.1 ∧ I b.1.2 b.2 b'.2 ∧ Tracks b.1.2 (ch b.2) (wd b.2) ∨ flag b'.2)
        (lawWith h (f <$> call (R := Two Act.Reply fun _ => Unit) (.inl x)) u) (lawWith h' (f <$> call (R := Two Act.Reply fun _ => Unit) (.inl x)) u') := by
    rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
    refine .map ((act z u u' x hx hI).mono fun b _ b' _ ⟨e, d, q⟩ => .inl ?_)
    obtain ⟨k₁, k₂, k₃, k₄⟩ := k _ _ _ d
    exact ⟨congrArg f e, (q.resolve_right fun q => np _ q.1).1 _ k₁ k₂ k₄, k₃⟩
  have still (x : Act Φ) {y D' w'} (d : Shift r s none (wd u) w' ∧ w'.runs = (wd u).runs ∧ D'.nonces = (ch u).nonces) : ((some y : Option x.Reply), z).2.task = z.task ∧ z.seat = z.seat ∧ Tracks z D' w' ∧
      ∀ fed l tab, Seated r s z.toDesk fed (wd u) l tab → Seated r s z.toDesk fed w' l tab := ⟨rfl, rfl, t.same_runs d.2.1 rfl (d.2.2 ▸ t.nonces), fun _ _ _ q => q.shift d.1 nofun⟩
  rcases x with _ | ⟨j, S, n⟩ | ⟨⟨j, t'⟩ | ⟨c, ns⟩ | ⟨c, x, held, tags⟩ | ⟨c, tags⟩ | x | ⟨n, i, j, k⟩⟩ | ⟨id, c⟩ | c
  · exact .pure (.inl ⟨rfl, hI, t⟩)
  · refine calm (.start j ⟨.batch S 0 n 4⟩) rfl (fun _ => id) _ fun y D' w' ⟨m, n, d⟩ => ⟨by split <;> rfl, by split <;> rfl, ?_, fun _ _ _ q => by split <;> exact q.shift m nofun⟩
    cases y
    · exact t.same_runs d rfl (n ▸ t.nonces)
    obtain ⟨b, e, p, dg, k⟩ := d
    refine ⟨by simp [e, t.length], fun c b' y hb hy => ?_, n ▸ t.nonces⟩
    rw [e] at hb
    simp only [if_true] at hy
    by_cases lt : c < (wd u).runs.length
    · rw [List.getElem?_append_left lt] at hb; rw [List.getElem?_append_left (t.length ▸ lt)] at hy; exact t.same c b' y hb hy
    · rw [List.getElem?_append_right (not_lt.1 lt)] at hb; rw [List.getElem?_append_right (t.length ▸ not_lt.1 lt)] at hy
      obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hb); obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? hy)
      exact ⟨p.symm, by rw [dg], fun _ => dg.symm, fun q => by simp only [past, List.length_nil] at q; omega, by rw [dg]⟩
  · exact .pure (.inl ⟨rfl, hI, t⟩)
  · refine calm (.begin c ns) trivial (fun _ => id) _ fun y D' w' ⟨m, e, n⟩ => ⟨by split <;> rfl, by split <;> rfl, t.same_runs e (by split <;> rfl) fun c' ns' q => ?_,
      fun _ _ _ q => by split <;> exact q.shift m nofun⟩
    rw [n] at q
    split <;> rename_i k <;> simp only [k, if_true, if_false, Bool.false_eq_true] at q
    · by_cases e : c' = c
      · subst e; rw [update_self] at q; exact (update_self ..).trans (Option.some.inj q)
      · rw [update_of_ne e] at q; exact (update_of_ne e ..).trans (t.nonces _ _ q)
    · exact t.nonces _ _ q
  · simp only [Net.carry]
    rcases hy : z.runs[c]? with _ | y₀
    · exact .pure (.inl ⟨rfl, hI, t⟩)
    simp only [Option.elim_some]
    split
    · exact .pure (.inl ⟨rfl, hI, t⟩)
    next out =>
    obtain ⟨a, ha⟩ := t.run hy
    have e := (t.same c a y₀ ha hy).2.2.1
    refine calm (.reply c x held tags) trivial (fun _ => id) _ fun y D' w' d => ⟨by split <;> rfl, by split <;> rfl, t.reply o d (by split <;> rfl) (by split <;> rfl), fun fed l tab q => ?_⟩
    have q' := q.shift d.1 fun c' k a' ha' => by
      cases k; cases ha.symm.trans ha'
      exact (Classical.em (a.wait = none)).symm.imp_left fun k => e (.inl k) ▸ out
    split
    swap; · exact q'
    next some =>
    obtain ⟨b, hb, -, k, -⟩ := d.2.2.2 a ha
    obtain ⟨hw, alive, ns, -, dg⟩ := k (Option.isSome_iff_ne_none.1 some)
    have := q'.note (c := c) (P := past y₀.2 = -1) fun p => ⟨b, hb, by rw [dg, past_cons, ← e (.inl hw), p]; rfl, alive, fun y k => by
      obtain ⟨_, _, -, ha', -, sat⟩ := q.seat y c k
      cases ha.symm.trans ha'
      have := sat.listed; rw [← e (.inl hw)] at this; omega⟩
    convert this using 1
    unfold Desk.note; split <;> simp [*, Record.took]
  · simp only [Net.carry, lawWith_call_seq]
    refine (act z u u' (.pass c tags) trivial hI).bind fun b _ b' _ ⟨e, d, q⟩ => ?_
    rw [← e]
    obtain ⟨q, k⟩ | ⟨⟨k, a, ha, kept, cl⟩, fl⟩ := q
    · rw [if_neg fun v => v.2 (let ⟨_, a, ha, kept, cl⟩ := k v.1; (t.ended o.timed ha kept).2 (cl.2 rfl))]
      have := still (.pass c tags) (y := b.1) d
      exact .pure (.inl ⟨rfl, q z rfl rfl this.2.2.2, this.2.2.1⟩)
    · rw [if_pos ⟨k, fun v => nomatch cl.1 ((t.ended o.timed ha kept).1 v)⟩, lawWith_call_seq, lawWith_call_seq]
      exact (Tied.every _ _).bind fun _ _ v hv _ => .pure (.inr (fl v hv))
  · exact calm (.G x) trivial (fun _ => id) _ fun y D' w' d => still _ d
  · exact calm (.key n i j k) trivial (fun _ => id) _ fun y D' w' d => still _ d
  · simp only [Net.carry]
    rcases hy : z.runs[c]? with _ | y₀
    · exact .pure (.inl ⟨rfl, hI, t⟩)
    simp only [Option.elim_some]
    split
    swap; · exact .pure (.inl ⟨rfl, hI, t⟩)
    next st =>
    obtain ⟨a, ha, hw⟩ := ready _ _ _ hI c st.1
    obtain ⟨e₁, e₂, -⟩ := t.same c a y₀ ha hy
    rw [e₁, e₂] at st ⊢
    rw [lawWith_map, lawWith_map, lawWith_call, lawWith_call]
    exact .map ((seat z u u' id c a hI ha st).mono fun b _ b' _ ⟨k₁, k₂, k₃⟩ => .inl ⟨rfl, k₃, k₁ ▸ k₂ ▸ ⟨t.length, t.same, t.nonces⟩⟩)
  · exact .pure (.inl ⟨rfl, hI, t⟩)
end

section
variable {X : Type} (hand : (x : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ) → X × Pools Γ → PMF (Both Φ x × X × Pools Γ))
/-- The host below `carry`, where a seat makes the session and admits the member first. -/
def seating : (x : Act Φ ⊕ Notice Γ C) → X × Pools Γ → PMF (Two Act.Reply (fun _ => Unit) x × X × Pools Γ)
  | .inl y, u => hand (.inl (.inl y)) u | .inr none, u => hand (.inl (.inr none)) u | .inr (some y), u => hand (.inl (.inr (some y))) (u.1, enrol y u.2)
def feedAll {σ : Type} (h : (x : Act Φ) → σ → PMF (x.Reply × σ)) (c G : ℕ) : List (Run Γ) → Option (List Four) × Record Φ → σ → PMF ((Option (List Four) × Record Φ) × σ)
  | [], v, u => .pure (v, u)
  | x :: l, v, u => (h (.reply c ⟨{ vals := said x }, fun _ => .inr 0, fun _ => [], 0⟩ 0 default) u).bind fun m =>
      feedAll h c G l (if isOpen x then m.1.map (linksIn ·.body.vals G) else v.1, v.2.after c x m.1) m.2
variable {hand} (hl : ∀ x u, hand (.inr x) u = ((late Γ).net (· ∈ C) x u.2).map fun y => (y.1, u.1, y.2))
include hl
theorem law_carry (x : Net Φ) (z u) : lawWith hand (couple r s (.inl x) z) u = (lawWith (seating hand) (x.carry s z.1) u).map fun y => ((y.1.1, y.1.2, z.2), y.2) := by
  simp only [couple, lawWith_map, lawWith_via]
  refine congrArg (fun h => (lawWith h _ u).map _) (funext₂ fun y u => ?_)
  rcases y with y | _ | y
  · exact lawWith_call ..
  · exact lawWith_call ..
  · simp only [seating, enrol]
    cases (Moulin.Engine.honest y.2.2.2.old).head? <;>
      simp only [Option.elim, Prog.ret_seq, lawWith_call_seq, lawWith_call, hl, pure, PMF.pure_map, PMF.pure_bind] <;> rfl
theorem law_sync (y z) (u : X × Pools Γ) : lawWith hand (couple r s (.inr y) z) u = (do pure (← u.2 y.1, ← z.1.seat y) : Option _).elim (.pure ((none, z), u)) fun (p, c) =>
    (feedAll (fun x => hand (.inl (.inl x))) c p.order.quartets ((spoken p y.1 y.2).drop (z.2 y).1) ((z.2 y).2, z.1) u).map fun v =>
      ((v.1.1, v.1.2, update z.2 y ((spoken p y.1 y.2).length, v.1.1)), v.2) := by
  have fold (c G) (q : List (Run Γ)) : ∀ v u, lawWith hand (q.foldlM (fun u x => do
      let m ← (feed c x u.2).via fun y => call (R := Both Φ) (.inl y)
      pure (if x matches .open .. then m.1.map (linksIn ·.body.vals G) else u.1, m.2)) v) u = feedAll (fun x => hand (.inl (.inl x))) c G q v u := by
    induction q with
    | nil => exact fun _ _ => rfl
    | cons x q ih =>
      intro v u
      simp only [List.foldlM_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, feed, via_map, via_call, bind_map_left, lawWith_call_seq, feedAll]
      exact congrArg _ (funext fun m => (ih _ _).trans (by cases x <;> rfl))
  simp only [couple, lawWith_call_seq, hl, pure, PMF.pure_map, PMF.pure_bind]
  cases u.2 y.1 with
  | none => rfl
  | some p =>
    cases z.1.seat y with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.elim_some]
      erw [lawWith_seq, fold]
      rfl
end
/-- Two hosts that answer the calls of a member alike. -/
theorem feed_tied {σ σ' : Type} {h : (x : Act Φ) → σ → PMF (x.Reply × σ)} {h' : (x : Act Φ) → σ' → PMF (x.Reply × σ')} {ch : σ → Channel Γ C} {wd : σ → World (setup Γ C)} {V : σ → σ' → Prop}
    (sound : ∀ u u', V u u' → Sound r s (ch u) (wd u)) (act : ∀ u u' x, V u u' → Tied (fun b b' => b.1 = b'.1 ∧ Did r s (.reply c x 0 default : Act Φ) b.1 (ch u) (wd u) (ch b.2) (wd b.2) ∧ V b.2 b'.2)
      (h (.reply c x 0 default) u) (h' (.reply c x 0 default) u')) {y} (e : l y.1 = some p) : ∀ (k : ℕ) {fed : Feeds Γ} {z : Record Φ} {u u'}, z.seat y = some c → V u u' →
    Seated r s z.toDesk fed (wd u) l tab → Tracks z (ch u) (wd u) → (fed y).1 + k = (spoken p y.1 y.2).length →
    Tied (fun b b' => b.1 = b'.1 ∧ V b.2 b'.2 ∧ b.1.2.toDesk = z.toDesk ∧ Seated r s z.toDesk (update fed y ((spoken p y.1 y.2).length, b.1.1)) (wd b.2) l tab ∧ Tracks b.1.2 (ch b.2) (wd b.2))
      (feedAll h c p.order.quartets ((spoken p y.1 y.2).drop (fed y).1) ((fed y).2, z) u) (feedAll h' c p.order.quartets ((spoken p y.1 y.2).drop (fed y).1) ((fed y).2, z) u')
  | 0, fed, z, u, u', _, v, st, t, n => by
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .pure ⟨rfl, v, rfl, by rw [← n]; exact (update_eq_self y fed).symm ▸ st, t⟩
  | k + 1, fed, z, u, u', q, v, st, t, n => by
    have lt : (fed y).1 < (spoken p y.1 y.2).length := by omega
    rw [List.drop_eq_getElem_cons lt]
    refine (act u u' _ v).bind fun b _ b' _ ⟨e₁, d, v'⟩ => ?_
    obtain ⟨st', t'⟩ := reached st t (sound _ _ v) q e (List.getElem?_eq_getElem lt) d
    have := feed_tied sound act e k (by rw [show (z.after c _ b.1).seat = z.seat from congrArg _ (Record.after_desk ..)]; exact q) v' st' t' (by rw [update_self]; dsimp only; omega)
    rw [update_self, Record.after_desk] at this
    simp only [update_idem] at this
    exact e₁ ▸ this

end Glaze.Game.Joined.OnEngine.Wire
