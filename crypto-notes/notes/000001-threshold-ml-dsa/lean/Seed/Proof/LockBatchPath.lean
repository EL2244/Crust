import Seed.Proof.LockBatchState
/-! The reduction's rows along a path: the invariant, and what each call keeps. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Common Seed.Keys Seed.Batch
variable {S U V P K Y Lb C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {L : p.Layout R}
  [Fintype R]

variable (L K Y Lb C) in
/-- The lock's draws and the reduction's batches. -/
abbrev Both := p.LockDraws K Y Lb C × Batches L

/-- The reduction's rows after a path. -/
def rows (z : Both K Y Lb C L) : List (BatchCall K Lb C L) → Rows p R
  | [] => fun s v => { w := world (z.2 s v) }
  | x :: xs => (served k keyed z.1 (bst keyed xs) (rows z xs) x).2

/-- Told values were planted in the row. -/
def Planted (σ : BatchState K Lb L) (s : S) (v : V) : Prop := σ.lock.named = some (s, v) ∧ σ.shift s v ≠ none
/-- The values that the row's keys stand on. -/
def aim (z : Both K Y Lb C L) (σ : BatchState K Lb L) (s : S) (v : V) (E : Shifts L s) : Vals :=
  if σ.lock.named = some (s, v) then z.1.2.1 s v else points E (world (z.2 s v)) 0
/-- The shifts and the tail's polynomials of an opened row. -/
def opening (ω : p.Draws K Y) (σ : BatchState K Lb L) (s : S) (v : V) : Option (Shifts L s × (Fin 205 → Zp[X])) :=
  (σ.shift s v).bind fun E => (σ.lock.game.deal s).map fun D => (E, tailPoly ω s D v)

/-- What holds of a row in a state. -/
structure RowOk (z : Both K Y Lb C L) (σ : BatchState K Lb L) (s : S) (v : V) (q : RowState p R s) : Prop where
  inv : RInv L (Planted σ s v) (world (z.2 s v)) q
  seen : ∀ h ∈ q.seen, h.1 ∈ σ.lock.game.exposedTail s ∧
    ∀ i ∈ p.committee s, ((q.got h i).1 v).1.2 = ((honest z.1.1 s i h.1).1 v).1.2
  opened : ∀ E τ, opening z.1.1 σ s v = some (E, τ) → Opened k τ (aim z σ s v E) E q

variable {k keyed} {z : Both K Y Lb C L} {σ : BatchState K Lb L} {s : S} {v : V} {q : RowState p R s}

theorem opening_some {ω : p.Draws K Y} {E : Shifts L s} {τ : Fin 205 → Zp[X]} : opening ω σ s v = some (E, τ) ↔
    σ.shift s v = some E ∧ ∃ D, σ.lock.game.deal s = some D ∧ τ = tailPoly ω s D v := by
  unfold opening
  constructor
  · intro h
    obtain ⟨E', h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨D, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    cases h4
    exact ⟨h1, D, h3, rfl⟩
  · rintro ⟨h1, D, h2, rfl⟩
    rw [h1, h2]; rfl

theorem opening_stays (h : SInv keyed σ) (x : BatchCall K Lb C L) (hs : (batchStep keyed σ x).shift s v = σ.shift s v)
    (ω : p.Draws K Y) : opening ω (batchStep keyed σ x) s v = opening ω σ s v := by
  unfold opening
  rw [hs]
  cases e : σ.shift s v with
  | none => rfl
  | some E =>
    obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 (h.opened s v (by simp [e])).1
    rw [hD, (later_batch σ x).deal s D hD]
theorem planted_stays (h : SInv keyed σ) (x : BatchCall K Lb C L) (hs : (batchStep keyed σ x).shift s v = σ.shift s v) :
    Planted (batchStep keyed σ x) s v ↔ Planted σ s v := by
  unfold Planted
  rw [hs]
  exact and_congr_left fun h0 => named_iff h x h0
theorem aim_stays (h : SInv keyed σ) (x : BatchCall K Lb C L) (h0 : σ.shift s v ≠ none) (E : Shifts L s) :
    aim z (batchStep keyed σ x) s v E = aim z σ s v E := by
  simp only [aim, named_iff h x h0]

theorem RowOk.stays (hq : RowOk k z σ s v q) (h : SInv keyed σ) (x : BatchCall K Lb C L)
    (hs : (batchStep keyed σ x).shift s v = σ.shift s v) : RowOk k z (batchStep keyed σ x) s v q := by
  refine ⟨propext (planted_stays h x hs) ▸ hq.inv, fun j hj => ⟨(later_batch σ x).exposed s (hq.seen j hj).1,
    (hq.seen j hj).2⟩, fun E τ e => ?_⟩
  rw [opening_stays h x hs] at e
  rw [aim_stays h x (by simp [(opening_some.1 e).1])]
  exact hq.opened E τ e

theorem small_of_named (h : SInv keyed σ) (hn : σ.lock.named = some (s, v)) {D : Finset (p.Party s)}
    (hD : ∀ j ∈ D, j.1 ∈ σ.lock.game.exposedTail s) : #D ≤ p.f s :=
  (Finset.card_le_card_of_injOn (fun j : p.Party s => j.1) (fun j hj => hD j hj) Subtype.val_injective.injOn).trans
    (h.safe _ (h.inv.2 _ hn).1).1

theorem tailPoint_true {ω : p.Draws K Y} {D : p.Deal} (hD : D.base ⊆ p.committee s) {got : p.Party s → Zp → p.Row}
    {h : p.Party s} (hg : ∀ i ∈ p.committee s, ((got h i).1 v).1.2 = ((honest ω s i h.1).1 v).1.2) :
    tailPoint D v got h = evals (tailPoly ω s D v) h.1 := by
  rw [evals_tailPoly, tailPoint]
  refine congrArg _ (HiddenAlg.through_congr (fun i hi => ?_) 0)
  unfold dealt
  split_ifs
  · rfl
  · exact hg i (hD hi)

variable (k keyed) in
/-- The points that a seen party shows in the seed's game. -/
def gotten (d : p.LockDraws K Y Lb C) (t : p.LockState K Lb) (s : S) (h : Zp) : Zp → p.Row :=
  (Option.map (fun g : (Zp → p.Row) × (Fin (p.f s) → p.Row) × p.Coin => g.1)
    (lockAnswer k keyed d t (.game (.inspect s h)))).getD 0
theorem inspect_true (d : p.LockDraws K Y Lb C) (t : p.LockState K Lb) {h : Zp} (hh : h ∈ t.game.exposedTail s) (i : Zp)
    (hi : i ∈ p.committee s) : ((gotten k keyed d t s h i).1 v).1.2 = ((honest d.1 s i h).1 v).1.2 := by
  simp only [gotten, lockAnswer, inspect_step, lockReply, reply]
  split_ifs
  · simp [hi]
  · simp [hi, tailsOf]

theorem rows_other {xs : List (BatchCall K Lb C L)} {x : BatchCall K Lb C L} (h : touch x ≠ some (s, v)) :
    rows k keyed z (x :: xs) s v = rows k keyed z xs s v := by
  cases x with
  | look s' v' g =>
    simp only [rows, served]
    split_ifs
    · exact update_other _ _ fun e => h (congrArg some e)
    · rfl
  | keys s' v' E =>
    simp only [rows, served]
    split_ifs
    · exact update_other _ _ fun e => h (congrArg some e)
    · exact update_other _ _ fun e => h (congrArg some e)
    · rfl
  | _ => rfl

theorem look_eq (hq : RowOk k z σ s v q) (h : SInv keyed σ) {g : p.Party s} (hg : g ∉ q.seen) {c : Zp → p.Row}
    (hc : ∀ i ∈ p.committee s, ((c i).1 v).1.2 = ((honest z.1.1 s i g.1).1 v).1.2) :
    q.look k ((σ.shift s v).bind fun E => (σ.lock.game.deal s).map (E, ·)) v g c =
      { q with w := lookW k (opening z.1.1 σ s v) q g, seen := insert g q.seen, got := Function.update q.got g c } := by
  unfold opening
  rcases σ.shift s v with _ | E
  · simp only [RowState.look, if_neg hg, Option.bind_none, lookW]
  rcases e : σ.lock.game.deal s with _ | D
  · simp only [RowState.look, if_neg hg, Option.bind_some, Option.map_none, lookW]
  have key : ∀ j ∈ insert g q.seen, tailPoint D v (Function.update q.got g c) j = evals (tailPoly z.1.1 s D v) j.1 :=
    fun j hj => tailPoint_true (h.base s D e) fun i hi => by
      by_cases e : j = g
      · subst e; rw [Function.update_self]; exact hc i hi
      · rw [Function.update_of_ne e]; exact (hq.seen j ((mem_insert.1 hj).resolve_left e)).2 i hi
  simp only [RowState.look, if_neg hg, Option.bind_some, Option.map_some, lookW, near,
    standIn_congr q.z key, standIn_congr q.z fun j hj => key j (mem_insert_of_mem hj)]

theorem rows_look {xs : List (BatchCall K Lb C L)} (hq : RowOk k z (bst keyed xs) s v (rows k keyed z xs s v))
    (g : p.Party s) : ∃ c : Zp → p.Row, (g.1 ∈ (bst keyed xs).lock.game.exposedTail s →
      ∀ i ∈ p.committee s, ((c i).1 v).1.2 = ((honest z.1.1 s i g.1).1 v).1.2) ∧
    rows k keyed z (.look s v g :: xs) s v =
      if g.1 ∈ (bst keyed xs).lock.game.exposedTail s ∧ g ∉ (rows k keyed z xs s v).seen then
        { rows k keyed z xs s v with
          w := lookW k (opening z.1.1 (bst keyed xs) s v) (rows k keyed z xs s v) g
          seen := insert g (rows k keyed z xs s v).seen
          got := Function.update (rows k keyed z xs s v).got g c }
      else rows k keyed z xs s v := by
  refine ⟨_, fun hg => inspect_true (k := k) (keyed := keyed) z.1 _ hg, ?_⟩
  by_cases hg : g.1 ∈ (bst keyed xs).lock.game.exposedTail s
  · simp only [rows, served, if_pos hg, Rows.set, update_same]
    by_cases hs : g ∈ (rows k keyed z xs s v).seen
    · rw [if_neg fun e => e.2 hs, RowState.look, if_pos hs]
    · rw [if_pos ⟨hg, hs⟩]
      exact look_eq hq (sinv xs) hs (inspect_true (k := k) (keyed := keyed) z.1 _ hg)
  · simp only [rows, served, if_neg hg]
    rw [if_neg fun e => hg e.1]

theorem rows_keys {xs : List (BatchCall K Lb C L)} (hq : RowOk k z (bst keyed xs) s v (rows k keyed z xs s v))
    (E : Shifts L s) (ho : Opens C keyed (bst keyed xs) s v) : ∃ D, (bst keyed xs).lock.game.deal s = some D ∧
    rows k keyed z (.keys s v E :: xs) s v =
      (rows k keyed z xs s v).plant k E (tell k (aim z (bst keyed xs) s v E) (evals (tailPoly z.1.1 s D v) 0)) := by
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 ho.2.2.1
  have hD' := hD
  rw [keys_deal] at hD'
  refine ⟨D, hD', ?_⟩
  simp only [rows, served, if_pos ho, Rows.set, update_same]
  congr 1
  rw [← column_tail]
  by_cases hn : (bst keyed xs).lock.named = some (s, v)
  · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (bst keyed xs).lock = (bst keyed xs).lock := by
      simp only [lockStep, hn, or_true, if_true]
    simp only [aim, lockAnswer, hs, lockReply, ho.2.1, hn, or_true, and_self, if_true, hD', Option.map_some,
      Option.getD_some]
    rfl
  · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (bst keyed xs).lock =
        lockStep keyed (.game (.tail s v) : p.LockCall K Lb C) (bst keyed xs).lock := by
      simp only [lockStep, ho.2.1, hn, not_true, or_self, if_false]
    have ht := ho.2.2.2
    rw [hs] at ht hD
    have ht := ht.resolve_right hn
    simp only [aim, if_neg hn, lockAnswer, lockReply, reply, hD, Option.bind_some, if_pos ht, Option.getD_some]
    rw [(hq.inv.plain fun e => hn e.1).2 E]
    rfl

/-- What one call keeps of a row. -/
def Kept (k : Timelock.Kem C) (z : Both K Y Lb C L) (σ : BatchState K Lb L) (s : S) (v : V) (q q' : RowState p R s) : Prop :=
  Agree (L.plan s) q.seen q.w q'.w ∧ q.seen ⊆ q'.seen ∧ ∀ E τ, opening z.1.1 σ s v = some (E, τ) → pub k τ E q' = pub k τ E q

theorem kept_refl : Kept k z σ s v q q :=
  ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩, subset_rfl, fun _ _ _ => rfl⟩

theorem row_step {xs : List (BatchCall K Lb C L)} (hq : RowOk k z (bst keyed xs) s v (rows k keyed z xs s v))
    (x : BatchCall K Lb C L) : RowOk k z (bst keyed (x :: xs)) s v (rows k keyed z (x :: xs) s v) ∧
      Kept k z (bst keyed xs) s v (rows k keyed z xs s v) (rows k keyed z (x :: xs) s v) := by
  have hσ := sinv (keyed := keyed) xs
  by_cases e : touch x = some (s, v)
  swap
  · rw [rows_other e]; exact ⟨hq.stays hσ x (shift_other _ e), kept_refl⟩
  cases x with
  | look s' v' g =>
    cases e
    obtain ⟨c, hc, e⟩ := rows_look hq g
    rw [e]
    split_ifs with hg
    · have hseen : ∀ j ∈ insert g (rows k keyed z xs s v).seen, j.1 ∈ (bst keyed xs).lock.game.exposedTail s :=
        fun j hj => (mem_insert.1 hj).elim (fun e => e ▸ hg.1) fun e => (hq.seen j e).1
      cases eo : opening z.1.1 (bst keyed xs) s v with
      | none =>
        have := look_spec (k := k) (a := 0) (o := none) hq.inv (fun _ _ e => by cases e)
          (fun hp => small_of_named hσ hp.1 hseen) (Function.update (rows k keyed z xs s v).got g c)
        refine ⟨⟨this.1, fun j hj => ⟨hseen j hj, fun i hi => ?_⟩, fun E τ e => ?_⟩, this.2.1, subset_insert _ _,
          fun E τ e => by rw [eo] at e; cases e⟩
        · by_cases e : j = g
          · subst e; simp only [Function.update_self]; exact hc hg.1 i hi
          · simp only [Function.update_of_ne e]; exact (hq.seen j ((mem_insert.1 hj).resolve_left e)).2 i hi
        · exact absurd (eo.symm.trans e) (by simp)
      | some o =>
        obtain ⟨E, τ⟩ := o
        have := look_spec (k := k) (a := aim z (bst keyed xs) s v E) (o := some (E, τ)) hq.inv
          (fun E' τ' e => by
            cases e
            exact ⟨hq.opened E τ eo, fun hp => if_neg fun hn => hp ⟨hn, by simp [(opening_some.1 eo).1]⟩⟩)
          (fun hp => small_of_named hσ hp.1 hseen) (Function.update (rows k keyed z xs s v).got g c)
        refine ⟨⟨this.1, fun j hj => ⟨hseen j hj, fun i hi => ?_⟩, fun E' τ' e => ?_⟩, this.2.1, subset_insert _ _,
          fun E' τ' e => ?_⟩
        · by_cases e : j = g
          · subst e; simp only [Function.update_self]; exact hc hg.1 i hi
          · simp only [Function.update_of_ne e]; exact (hq.seen j ((mem_insert.1 hj).resolve_left e)).2 i hi
        · cases eo.symm.trans e; exact (this.2.2 E τ rfl).1
        · cases eo.symm.trans e; exact (this.2.2 E τ rfl).2
    · exact ⟨hq, kept_refl⟩
  | keys s' v' E =>
    cases e
    by_cases ho : Opens C keyed (bst keyed xs) s v
    · obtain ⟨D, hD, e⟩ := rows_keys hq E ho
      rw [e]
      have hb : bst keyed (.keys s v E :: xs) = ⟨lockStep keyed (.keys s v : p.LockCall K Lb C) (bst keyed xs).lock,
          Function.update (bst keyed xs).shift s (Function.update ((bst keyed xs).shift s) v (some E))⟩ := if_pos ho
      have hsh : (bst keyed (.keys s v E :: xs)).shift s v = some E := by rw [hb]; exact update_same _ _ _ _
      have hnm : (bst keyed (.keys s v E :: xs)).lock.named = (bst keyed xs).lock.named := by
        rw [hb]; simp only [lockStep]; split_ifs <;> rfl
      have hdl : (bst keyed (.keys s v E :: xs)).lock.game.deal s = some D := by rw [hb, ← hD]; exact congrFun (keys_deal (C := C) _ s v) s
      have h0 : RInv L False (world (z.2 s v)) (rows k keyed z xs s v) :=
        (eq_false fun hp : Planted (bst keyed xs) s v => hp.2 ho.1) ▸ hq.inv
      have := plant_spec (k := k) (pl := Planted (bst keyed (.keys s v E :: xs)) s v) (E := E)
        (a := aim z (bst keyed xs) s v E) h0 (tailPoly_deg z.1.1 s D v)
        (fun hp => small_of_named hσ (hnm ▸ hp.1) fun j hj => (hq.seen j hj).1)
        (fun hp => if_neg fun hn => hp ⟨hnm ▸ hn, by simp [hsh]⟩)
      refine ⟨⟨this.1, fun j hj => ⟨(later_batch (keyed := keyed) (bst keyed xs) (.keys s v E : BatchCall K Lb C L)).exposed s
        (hq.seen j hj).1, (hq.seen j hj).2⟩, fun E' τ' e => ?_⟩, this.2.1, subset_rfl, fun E' τ' e => ?_⟩
      · obtain ⟨e1, D', e2, rfl⟩ := opening_some.1 e
        cases hsh.symm.trans e1
        cases hdl.symm.trans e2
        simpa only [aim, hnm] using this.2.2
      · exact absurd (ho.1.symm.trans (opening_some.1 e).1) (by simp)
    · have hb : bst keyed (.keys s v E :: xs) = bst keyed xs := if_neg ho
      have hr : rows k keyed z (.keys s v E :: xs) s v = rows k keyed z xs s v := by simp only [rows, served, if_neg ho]
      rw [hb, hr]; exact ⟨hq, kept_refl⟩
  | _ => cases e

theorem row_ok (z : Both K Y Lb C L) (s : S) (v : V) :
    ∀ xs : List (BatchCall K Lb C L), RowOk k z (bst keyed xs) s v (rows k keyed z xs s v)
  | [] => ⟨⟨world_deg _, by simp [rows], fun h => absurd rfl h.2, fun _ =>
      ⟨fun _ _ => poly_zero _ _, fun _ => rfl⟩⟩, by simp [rows], fun _ _ e => by cases e⟩
  | x :: xs => (row_step (row_ok z s v xs) x).1
end Seed.Setup.Bt
