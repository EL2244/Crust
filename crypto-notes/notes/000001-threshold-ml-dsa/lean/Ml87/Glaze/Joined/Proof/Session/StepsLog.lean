import Ml87.Glaze.Joined.Proof.Session.StepsFrame
-- A copy of `Glaze.Joined.Proof.Session.StepsLog` at the constants of ML-DSA-87.
/-! # Sessions: a new point of a typed oracle, and changes of log and ledgers, keep the state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t t' : Top Γ} {s s' : Sim Γ} {c c' : Core U Z} {id : Sid} {p p' : Pool Γ}

theorem table_at {T : Table Γ} {z : Ora Γ} {v w : z.Ans} (h : update T z (some v) z = some w) : v = w :=
  Option.some.inj (update_on.symm.trans h)
theorem table_keeps {T : Table Γ} {z : Ora Γ} (v : z.Ans) (hz : T z = none) (y w) (h : T y = some w) : update T z (some v) y = some w := by
  rwa [update_off fun e => by subst e; rw [hz] at h; cases h]
theorem table_cases {T : Table Γ} {z : Ora Γ} {v : z.Ans} {y w} (h : update T z (some v) y = some w) : T y = some w ∨ out y w = out z v ∧ y = z := by
  by_cases e : y = z
  · subst e; exact .inr ⟨table_at h ▸ rfl, rfl⟩
  · exact .inl ((update_off e).symm.trans h)
/-- A new point whose answer does not clash opens no new walk. -/
theorem stable_new {T : Table Γ} {cm} {z : Ora Γ} {v : z.Ans} (hc : ¬ Clash T cm z v) : Stable T (update T z (some v)) := fun x ⟨y, w, h1, h2⟩ z' w' h e =>
  (table_cases h).resolve_right fun c => hc ⟨x, c.1 ▸ e, .inl ⟨y, w, h1, .inr h2⟩⟩
theorem oneWay_new {T : Table Γ} {cm} {z : Ora Γ} {v : z.Ans} (u : OneWay T) (hc : ¬ Clash T cm z v) : OneWay (update T z (some v)) := by
  intro y w y' w' x h h' e e'
  rcases table_cases h with h | h <;> rcases table_cases h' with h' | h'
  · exact u _ _ _ _ x h h' e e'
  · exact absurd ⟨x, h'.1 ▸ e', .inl ⟨y, w, h, .inl e⟩⟩ hc
  · exact absurd ⟨x, h.1 ▸ e, .inl ⟨y', w', h', .inl e'⟩⟩ hc
  · exact h.2.trans h'.2.symm
theorem frame_ora {z : Ora Γ} {v : z.Ans} (hz : s.table z = none) (hc : ¬ Clash s.table (commits s) z v) :
    Frame t s c t { s with table := update s.table z (some v) } c :=
  ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h, table_keeps v hz, stable_new hc, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ q hq => ⟨q, hq, .refl q⟩⟩
/-- A new point whose answer does not clash. -/
theorem Sane.ora (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {z : Ora Γ} {v : z.Ans} (hz : s.table z = none)
    (hc : ¬ Clash s.table (commits s) z v) : Sane U Z j g N k t { s with table := update s.table z (some v) } c :=
  have F := frame_ora (t := t) (c := c) hz hc
  H.frame F (fun _ _ hp => H.poolSame hT F hp fun _ _ => Iff.rfl)
    (fun _ _ _ hh => H.heldSame F hh fun _ hp _ hp' _ _ e => Option.mem_unique hp hp' ▸ e) H.approved H.cap H.places (oneWay_new H.unique hc)
    fun x y e => ⟨(H.fresh x y e).1, fun z' w h o => (table_cases h).elim (fun h => (H.fresh x y e).2 z' w h o)
      fun c => absurd ⟨y, c.1 ▸ o, .inr ⟨x, e⟩⟩ hc⟩

/-! ## Log and ledgers -/
/-- Log and ledgers after a step of party `i`. -/
abbrev Top.step (t : Top Γ) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (out : Said Γ) (l : Ledger Γ) : Top Γ :=
  (t.1.add (.step i run x out []), update t.2 i l)
/-- A ledger with a new entry for one pool. -/
abbrev _root_.Glaze.Game.Joined.Ledger.put (l : Ledger Γ) (id : Sid) (h : Held Γ) : Ledger Γ := { l with pools := update l.pools id (some h) }
variable {i : Party Γ.ρ} {run : ℕ} {x : Command (types Γ) ⊕ In Γ} {out : Said Γ}
theorem events_step (l) : ∀ e ∈ t.1.events, e ∈ (t.step i run x out l).1.events := fun _ => List.mem_cons_of_mem _
theorem joins_step (l) : joins (t.step i run x out l).1 =
    match x with | .inr (.join id _ B) => insert (id, B) (joins t.1) | _ => joins t.1 := by
  rcases x with x | x
  · rfl
  · cases x <;> first | rfl | simp [joins, Log.add]
theorem Sane.joins_le (H : Sane U Z j g N k t s c) (al : (model Γ N.a N.s).allows t.1 i run x) (l) :
    ∑ y ∈ joins (t.step i run x out l).1, y.2.size ≤ N.a := by
  rw [joins_step]; split
  · exact al
  · exact H.cap
theorem pools_put (h : Held Γ) (i' id') : ((t.step i run x out ((t.2 i).put id h)).2 i').pools id' =
    if i' = i ∧ id' = id then some h else (t.2 i').pools id' := by
  by_cases e : i' = i
  · subst e; by_cases e' : id' = id <;> simp [e']
  · simp [e]
theorem approved_put (h : Held Γ) (i') : ((t.step i run x out ((t.2 i).put id h)).2 i').approved = (t.2 i').approved := by
  by_cases e : i' = i
  · subst e; simp
  · simp [e]
theorem used_put {h : Held Γ} (hu : ∀ y ∈ (t.2 i).pools id, ∀ b, y.stage b = .used → h.stage b = .used) (id' b i')
    (e : stageOf t id' b i' = some .used) : stageOf (t.step i run x out ((t.2 i).put id h)) id' b i' = some .used := by
  rw [stageOf, pools_put]; split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 e
    exact congrArg some (hu y hy b e)
  · exact e
theorem busy_put {h : Held Γ} (hu : ∀ y ∈ (t.2 i).pools id, ∀ b, y.stage b ≠ .fresh → h.stage b ≠ .fresh) (id' b i')
    (e : ∃ y ∈ stageOf t id' b i', y ≠ .fresh) : ∃ y ∈ stageOf (t.step i run x out ((t.2 i).put id h)) id' b i', y ≠ .fresh := by
  rw [stageOf, pools_put]; split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c
    obtain ⟨_, e, ne⟩ := e
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, rfl, hu y hy b ne⟩
  · exact e
/-- A change of log and ledgers alone. -/
theorem Sane.retop (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (pub : t'.1.pub = t.1.pub) (events : ∀ e ∈ t.1.events, e ∈ t'.1.events)
    (cap : ∑ y ∈ joins t'.1, y.2.size ≤ N.a) (names : ∀ i id, (t'.2 i).pools id ≠ none ↔ (t.2 i).pools id ≠ none)
    (used : ∀ id b i, stageOf t id b i = some .used → stageOf t' id b i = some .used)
    (busy : ∀ id b i, (∃ x ∈ stageOf t id b i, x ≠ .fresh) → ∃ x ∈ stageOf t' id b i, x ≠ .fresh)
    (ledgers : ∀ i id, ∀ h ∈ (t'.2 i).pools id, HeldOk g k s c i id h)
    (approved : ∀ i run M, (t'.2 i).approved run = some M → Approved k t'.1 M) : Sane U Z j g N k t' s c :=
  have F : Frame t s c t' s c := ⟨pub, events, used, busy, .refl _, .refl _, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ q hq => ⟨q, hq, .refl q⟩⟩
  H.frame F (fun _ _ hp => H.poolSame hT F hp fun _ _ => names _ _) ledgers approved cap H.places H.unique H.fresh
/-- A step that changes no pool of its ledger, such as a command or a refusal. -/
theorem Sane.noted (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (al : (model Γ N.a N.s).allows t.1 i run x) {l : Ledger Γ}
    (pools : l.pools = (t.2 i).pools) (approved : ∀ r M, l.approved r = some M → Approved k (t.step i run x out l).1 M) :
    Sane U Z j g N k (t.step i run x out l) s c := by
  have e (i') : ((t.step i run x out l).2 i').pools = (t.2 i').pools := by
    by_cases e : i' = i
    · subst e; simpa using pools
    · simp [e]
  refine H.retop hT rfl (events_step l) (H.joins_le al l) (fun _ _ => by rw [e]) (fun _ _ _ h => by rwa [stageOf, e])
    (fun _ _ _ h => by rwa [stageOf, e]) (fun i id h hh => H.ledgers i id h (e i ▸ hh)) fun i' r M h => ?_
  by_cases e : i' = i
  · subst e; exact approved r M (by simpa using h)
  · exact (H.approved i' r M (by simpa [e] using h)).mono (events_step l)
theorem Sane.refused (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (al : (model Γ N.a N.s).allows t.1 i run x) :
    Sane U Z j g N k (t.step i run x out (t.2 i)) s c :=
  H.noted hT al rfl fun r M h => (H.approved i r M h).mono (events_step _)
/-- A step that changes one entry of its ledger and nothing else. -/
theorem Sane.restaged (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (al : (model Γ N.a N.s).allows t.1 i run x) {h h' : Held Γ}
    (hh : h ∈ (t.2 i).pools id) (ok : HeldOk g k s c i id h') (used : ∀ b, h.stage b = .used → h'.stage b = .used)
    (busy : ∀ b, h.stage b ≠ .fresh → h'.stage b ≠ .fresh) : Sane U Z j g N k (t.step i run x out ((t.2 i).put id h')) s c := by
  refine H.retop hT rfl (events_step _) (H.joins_le al _) (fun i' id' => ?_)
    (used_put fun y hy => Option.mem_unique hh hy ▸ used) (busy_put fun y hy => Option.mem_unique hh hy ▸ busy) (fun i' id' y hy => ?_)
    fun i' r M e => (H.approved i' r M (by rwa [approved_put] at e)).mono (events_step _)
  · rw [pools_put]; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e; simp [show (t.2 i').pools id' = some h from hh]
    · rfl
  · rw [pools_put] at hy; split_ifs at hy with e
    · obtain ⟨rfl, rfl⟩ := e; cases hy; exact ok
    · exact H.ledgers i' id' y hy

end Glaze.Game.Joined.Sess
