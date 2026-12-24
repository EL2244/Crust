import Seed.Proof.LockBatchPath
/-! For each path, a one-to-one map from the reduction's draws to real draws that keeps all answers. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Bt
open Classical Finset Polynomial Common Seed.Keys Seed.Batch
variable {S U V P K Y Lb C R : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop) {L : p.Layout R}
  [Fintype R]

/-- The real world of a row after the path xs. -/
def fin (z : Both K Y Lb C L) (xs : List (BatchCall K Lb C L)) (s : S) (v : V) : BWorld p R s :=
  match opening z.1.1 (bst keyed xs) s v with
  | some (E, τ) => lastW k τ (aim z (bst keyed xs) s v E) E (rows k keyed z xs s v)
  | none => (rows k keyed z xs s v).w

/-- The world w answers as the reduction did along xs. -/
def Keeps' (z : Both K Y Lb C L) (xs : List (BatchCall K Lb C L)) (s : S) (v : V) (w : BWorld p R s) : Prop :=
  Agree (L.plan s) (rows k keyed z xs s v).seen (rows k keyed z xs s v).w w ∧
    ∀ E τ, opening z.1.1 (bst keyed xs) s v = some (E, τ) → points E w 0 = aim z (bst keyed xs) s v E ∧
      pub k τ E (rows k keyed z xs s v) = shown k E w ((aim z (bst keyed xs) s v E).1 * (aim z (bst keyed xs) s v E).1)
        (rho (aim z (bst keyed xs) s v E).2) (evals τ)

variable {k keyed} {z z' : Both K Y Lb C L} {xs : List (BatchCall K Lb C L)} {s : S} {v : V}

theorem planted_open (h : Planted (bst keyed xs) s v) (ω : p.Draws K Y) :
    ∃ E τ, opening ω (bst keyed xs) s v = some (E, τ) := by
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 h.2
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 ((sinv xs).opened s v h.2).1
  exact ⟨E, _, opening_some.2 ⟨hE, D, hD, rfl⟩⟩

theorem aim_plain {E : Shifts L s} {τ : Fin 205 → Zp[X]} (e : opening z.1.1 (bst keyed xs) s v = some (E, τ))
    (hp : ¬ Planted (bst keyed xs) s v) : aim z (bst keyed xs) s v E = points E (world (z.2 s v)) 0 :=
  if_neg fun hn => hp ⟨hn, by simp [(opening_some.1 e).1]⟩

theorem fin_spec (z : Both K Y Lb C L) (xs : List (BatchCall K Lb C L)) (s : S) (v : V) :
    world (coins (L.plan s) (fin k keyed z xs s v)) = fin k keyed z xs s v ∧ Keeps' k keyed z xs s v (fin k keyed z xs s v) ∧
      (¬ Planted (bst keyed xs) s v → ∀ E : Shifts L s, points E (fin k keyed z xs s v) 0 = points E (world (z.2 s v)) 0) := by
  have hq := row_ok (k := k) (keyed := keyed) z s v xs
  unfold fin Keeps'
  cases e : opening z.1.1 (bst keyed xs) s v with
  | none =>
    have hp : ¬ Planted (bst keyed xs) s v := fun h => by
      obtain ⟨E, τ, e'⟩ := planted_open h z.1.1
      rw [e] at e'; cases e'
    exact ⟨world_coins hq.inv.deg (hq.inv.plain hp).1, ⟨fun _ _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩,
      fun _ _ e => by cases e⟩, fun _ => (hq.inv.plain hp).2⟩
  | some o =>
    obtain ⟨E, τ⟩ := o
    have := last_row hq.inv (hq.opened E τ e) (aim_plain e)
    refine ⟨world_coins this.1 this.2.1, ⟨this.2.2.1, fun E' τ' e' => ?_⟩, fun hp E' => ?_⟩
    · cases e'; exact this.2.2.2
    · exact points_shift E E' (this.2.2.2.1.trans (aim_plain e hp))

theorem Keeps'.tail {x : BatchCall K Lb C L} {w : BWorld p R s} (h : Keeps' k keyed z (x :: xs) s v w) :
    Keeps' k keyed z xs s v w := by
  have hk := (row_step (row_ok (k := k) (keyed := keyed) z s v xs) x).2
  refine ⟨hk.1.trans h.1 hk.2.1, fun E τ e => ?_⟩
  have h0 : (bst keyed xs).shift s v ≠ none := by simp [(opening_some.1 e).1]
  have e' : opening z.1.1 (bst keyed (x :: xs)) s v = some (E, τ) :=
    (opening_stays (sinv xs) x (shift_stays _ x h0) _).trans e
  have := h.2 E τ e'
  rw [show aim z (bst keyed (x :: xs)) s v E = _ from aim_stays (sinv xs) x h0 E, hk.2.2 E τ e] at this
  exact this

theorem keeps_suffix {ys : List (BatchCall K Lb C L)} (hs : ys <:+ xs) {w : BWorld p R s}
    (h : Keeps' k keyed z xs s v w) : Keeps' k keyed z ys s v w := by
  obtain ⟨l, rfl⟩ := hs
  induction l with
  | nil => exact h
  | cons x l ih => exact ih h.tail

theorem reply_eq (B : Batches L) (x : BatchCall K Lb C L)
    (h : ∀ s v, Keeps' k keyed z (x :: xs) s v (world (B s v))) :
    batchReply k keyed (bst keyed xs) (z.1.1, B, z.1.2.2) x =
      (served k keyed z.1 (bst keyed xs) (rows k keyed z xs) x).1 := by
  cases x with
  | game y => cases y <;> rfl
  | name s v => rfl
  | «seal» u =>
    by_cases hr : Ready (bst keyed xs)
    · obtain ⟨s, v, hn, h0⟩ := id hr
      obtain ⟨E, τ, e⟩ := planted_open (xs := xs) ⟨hn, h0⟩ z.1.1
      have ha := ((h s v).tail.2 E τ e).1
      rw [aim, if_pos hn] at ha
      simp only [batchReply, served, if_pos hr, lockAnswer, lockStep, lockReply, hn, rowKey, (opening_some.1 e).1,
        Option.getD_some, ha]
    · simp only [batchReply, served, if_neg hr]
      cases u <;> rfl
  | look s v g =>
    by_cases hg : g.1 ∈ (bst keyed xs).lock.game.exposedTail s
    · have hr : (served k keyed z.1 (bst keyed xs) (rows k keyed z xs) (.look s v g)).1 =
          some (holding (rows k keyed z (.look s v g :: xs) s v).w g) := by
        simp only [rows, served, if_pos hg, Rows.set, update_same]
      have hm : g ∈ (rows k keyed z (.look s v g :: xs) s v).seen := by
        obtain ⟨c, -, e⟩ := rows_look (row_ok (k := k) (keyed := keyed) z s v xs) g
        rw [e]
        split_ifs with hs
        · exact mem_insert_self _ _
        · by_contra hn; exact hs ⟨hg, hn⟩
      obtain ⟨h1, h2, -⟩ := (h s v).1 g hm
      rw [hr]
      simp only [batchReply, if_pos hg, holding, h1, Option.some.injEq, Prod.mk.injEq, true_and]
      exact funext fun j => funext fun r => Prod.ext (h2 j r).1.symm (h2 j r).2.symm
    · simp only [batchReply, served, if_neg hg]
  | keys s v E =>
    by_cases ho : Opens C keyed (bst keyed xs) s v
    · obtain ⟨D, hD, -⟩ := rows_keys (row_ok (k := k) z s v xs) E ho
      have hr : (served k keyed z.1 (bst keyed xs) (rows k keyed z xs) (.keys s v E)).1 =
          let q := rows k keyed z (.keys s v E :: xs) s v
          some (shown k E q.w q.y q.r fun x g => (standIn q.seen (tailPoint D v q.got) q.z g).eval x) := by
        simp only [rows, served, if_pos ho, Rows.set, update_same, hD, Option.map_some]
      have hb : bst keyed (.keys s v E :: xs) = ⟨lockStep keyed (.keys s v : p.LockCall K Lb C) (bst keyed xs).lock,
          Function.update (bst keyed xs).shift s (Function.update ((bst keyed xs).shift s) v (some E))⟩ := if_pos ho
      have e : opening z.1.1 (bst keyed (.keys s v E :: xs)) s v = some (E, tailPoly z.1.1 s D v) :=
        opening_some.2 ⟨by rw [hb]; exact update_same _ _ _ _, D, (later_batch (keyed := keyed) (bst keyed xs)
          (.keys s v E : BatchCall K Lb C L)).deal s D hD, rfl⟩
      obtain ⟨h1, h2⟩ := (h s v).2 E _ e
      have hq := row_ok (k := k) (keyed := keyed) z s v (.keys s v E :: xs)
      have hst := standIn_congr (rows k keyed z (.keys s v E :: xs) s v).z fun j hj =>
        tailPoint_true ((sinv (keyed := keyed) xs).base s D hD) (hq.seen j hj).2
      rw [hr]
      simp only [batchReply, if_pos ho, hD, Option.map_some, Option.some.injEq, column_tail, h1, hst]
      exact h2.symm
    · simp only [batchReply, served, if_neg ho]

/-- The two draws tell each row the same values. -/
def Told (keyed : V → Prop) (z z' : Both K Y Lb C L) (xs : List (BatchCall K Lb C L)) : Prop :=
  z.1.1 = z'.1.1 ∧ (∀ s v, Planted (bst keyed xs) s v → z.1.2.1 s v = z'.1.2.1 s v) ∧
    ∀ s v (E : Shifts L s), points E (world (z.2 s v)) 0 = points E (world (z'.2 s v)) 0

theorem Told.tail {x : BatchCall K Lb C L} (h : Told keyed z z' (x :: xs)) : Told keyed z z' xs :=
  ⟨h.1, fun s v hp => h.2.1 s v ((planted_stays (sinv xs) x (shift_stays _ x hp.2)).2 hp), h.2.2⟩

/-- A relation between the worlds that looks and plants keep holds along the path. -/
theorem pair_path (Q : BWorld p R s → BWorld p R s → Prop)
    (hl : ∀ q q' : RowState p R s, Alike q q' → Q q.w q'.w → ∀ (o : Option (Shifts L s × (Fin 205 → Zp[X]))) g,
      Q (lookW k o q g) (lookW k o q' g))
    (hp : ∀ q q' : RowState p R s, Alike q q' → Q q.w q'.w → ∀ (E : Shifts L s) t,
      Alike (q.plant k E t) (q'.plant k E t) ∧ Q (q.plant k E t).w (q'.plant k E t).w)
    (h0 : Q (world (z.2 s v)) (world (z'.2 s v))) (xs : List (BatchCall K Lb C L)) (h : Told keyed z z' xs) :
      Alike (rows k keyed z xs s v) (rows k keyed z' xs s v) ∧ Q (rows k keyed z xs s v).w (rows k keyed z' xs s v).w := by
  induction xs with
  | nil =>
    have e : ∀ z : Both K Y Lb C L, rows k keyed z [] s v = { w := world (z.2 s v) } := fun _ => rfl
    have al : ∀ w w' : BWorld p R s, Alike ({ w := w } : RowState p R s) { w := w' } := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    rw [e, e]
    exact ⟨al _ _, h0⟩
  | cons x xs ih =>
    have ih := ih h.tail
    by_cases e : touch x = some (s, v)
    swap
    · rw [rows_other e, rows_other e]; exact ih
    cases x with
    | look s' v' g =>
      cases e
      obtain ⟨c, -, e⟩ := rows_look (row_ok (k := k) (keyed := keyed) z s v xs) g
      obtain ⟨c', -, e'⟩ := rows_look (row_ok (k := k) (keyed := keyed) z' s v xs) g
      rw [e, e', ← h.1]
      generalize rows k keyed z xs s v = q at ih ⊢
      generalize rows k keyed z' xs s v = q' at ih ⊢
      by_cases hc : g.1 ∈ (bst keyed xs).lock.game.exposedTail s ∧ g ∉ q.seen
      · rw [if_pos hc, if_pos (ih.1.1 ▸ hc)]
        exact ⟨⟨congrArg (insert g) ih.1.1, ih.1.2⟩, hl q q' ih.1 ih.2 _ g⟩
      · rw [if_neg hc, if_neg (ih.1.1 ▸ hc)]
        exact ih
    | keys s' v' E =>
      cases e
      by_cases ho : Opens C keyed (bst keyed xs) s v
      · obtain ⟨D, hD, e⟩ := rows_keys (row_ok (k := k) z s v xs) E ho
        obtain ⟨D', hD', e'⟩ := rows_keys (row_ok (k := k) z' s v xs) E ho
        obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
        have hb : bst keyed (.keys s v E :: xs) = ⟨lockStep keyed (.keys s v : p.LockCall K Lb C) (bst keyed xs).lock,
            Function.update (bst keyed xs).shift s (Function.update ((bst keyed xs).shift s) v (some E))⟩ := if_pos ho
        have hsh : (bst keyed (.keys s v E :: xs)).shift s v = some E := by rw [hb]; exact update_same _ _ _ _
        have ha : aim z (bst keyed xs) s v E = aim z' (bst keyed xs) s v E := by
          unfold aim
          split_ifs with hn
          · exact h.2.1 s v ⟨(later_batch (keyed := keyed) (bst keyed xs) (.keys s v E : BatchCall K Lb C L)).named _ hn,
              by rw [hsh]; exact Option.some_ne_none E⟩
          · exact h.2.2 s v E
        rw [e, e', ha, h.1]
        exact hp _ _ ih.1 ih.2 E _
      · have hr : ∀ z : Both K Y Lb C L, rows k keyed z (.keys s v E :: xs) s v = rows k keyed z xs s v := fun z => by
          simp only [rows, served, if_neg ho]
        rw [hr, hr]; exact ih
    | _ => cases e

theorem fin_cases (h : Told keyed z z' xs) (e : fin k keyed z xs s v = fin k keyed z' xs s v) :
    (rows k keyed z xs s v).w = (rows k keyed z' xs s v).w ∨
      ∃ τ a, ∃ E : Shifts L s, lastW k τ a E (rows k keyed z xs s v) = lastW k τ a E (rows k keyed z' xs s v) := by
  unfold fin at e
  rw [h.1] at e
  rcases o : opening z'.1.1 (bst keyed xs) s v with _ | ⟨E, τ⟩
  · rw [o] at e; exact .inl e
  · have ha : aim z (bst keyed xs) s v E = aim z' (bst keyed xs) s v E := by
      unfold aim
      split_ifs with hn
      · exact h.2.1 s v ⟨hn, by rw [(opening_some.1 o).1]; exact Option.some_ne_none E⟩
      · exact h.2.2 s v E
    rw [o] at e
    dsimp only at e
    rw [ha] at e
    exact .inr ⟨τ, _, E, e⟩

theorem coins_eq (h : Told keyed z z' xs) (e : fin k keyed z xs s v = fin k keyed z' xs s v) : z.2 s v = z'.2 s v := by
  obtain ⟨d, hd⟩ : ∃ d : BWorld p R s, d = world (z.2 s v) - world (z'.2 s v) := ⟨_, rfl⟩
  have d1 : ∀ j r, ((world (z.2 s v)).1 j r).1 = ((world (z'.2 s v)).1 j r).1 + (d.1 j r).1 := fun j r => by simp [hd]
  have d2 : ∀ j r, ((world (z.2 s v)).1 j r).2 = ((world (z'.2 s v)).1 j r).2 + (d.1 j r).2 := fun j r => by simp [hd]
  have d3 : ∀ j r, (d.1 j r).2.eval 0 = 0 := fun j r => by simp [hd, world, pair, poly_zero]
  have a := pair_path (k := k) (RelP L d) (fun _ _ => relP_look) (fun _ _ => relP_plant) ⟨d1, h.2.2 s v⟩ xs h
  have e1 : ∀ j r, (d.1 j r).1 = 0 := fun j r => by
    rcases fin_cases h e with e | ⟨τ, b, E, e⟩
    · have := a.2.1 j r
      rw [e] at this
      exact left_eq_add.mp this
    · exact relP_last a.1 a.2 τ b E e j r
  have e1' : ∀ j r, ((world (z.2 s v)).1 j r).1 = ((world (z'.2 s v)).1 j r).1 := fun j r => by rw [d1, e1, add_zero]
  have b := pair_path (k := k) (v := v) (fun w w' => RelP L d w w' ∧ RelZ d w w')
    (fun _ _ hq hw o g => ⟨relP_look hq hw.1 o g, relZ_look hq hw.2 o g⟩)
    (fun _ _ hq hw E t => ⟨(relP_plant hq hw.1 E t).1, (relP_plant hq hw.1 E t).2, relZ_plant hq hw.2 E t⟩)
    ⟨⟨d1, h.2.2 s v⟩, e1', funext fun i => i.elim, fun j r => ⟨d2 j r, d3 j r⟩⟩ xs h
  have e2 : ∀ j r, (d.1 j r).2 = 0 := fun j r => by
    rcases fin_cases h e with e | ⟨τ, c, E, e⟩
    · have := (b.2.2.2.2 j r).1
      rw [e] at this
      exact left_eq_add.mp this
    · exact relZ_last b.1 b.2.2 τ c E e j r
  exact world_inj (Prod.ext (funext fun j => funext fun r => Prod.ext (e1' j r) (by rw [d2, e2, add_zero]))
    (funext fun i => i.elim))

variable (k keyed) in
/-- Real draws for the path, with the values that the real game does not read kept aside. -/
def pathMap (xs : List (BatchCall K Lb C L)) (z : Both K Y Lb C L) : BatchDraws K Y Lb C L × (S → V → Vals) :=
  ((z.1.1, fun s v => coins (L.plan s) (fin k keyed z xs s v), z.1.2.2), fun s v =>
    if Planted (bst keyed xs) s v then points (L := L) 0 (world (z.2 s v)) 0 else z.1.2.1 s v)

theorem pathMap_inj (xs : List (BatchCall K Lb C L)) : Function.Injective (pathMap (Y := Y) k keyed xs) := by
  intro z z' h
  have h1 : z.1.1 = z'.1.1 := congrArg (·.1.1) h
  have h2 : z.1.2.2 = z'.1.2.2 := congrArg (·.1.2.2) h
  have hf : ∀ s v, fin k keyed z xs s v = fin k keyed z' xs s v := fun s v => by
    rw [← (fin_spec z xs s v).1, ← (fin_spec z' xs s v).1]
    exact congrArg world (congrFun (congrFun (congrArg (·.1.2.1) h) s) v)
  have h3 := fun s v => congrFun (congrFun (congrArg Prod.snd h) s) v
  have hp : ∀ s v, Planted (bst keyed xs) s v → z.1.2.1 s v = z'.1.2.1 s v := fun s v hp => by
    obtain ⟨E, τ, e⟩ := planted_open hp z.1.1
    have a := ((fin_spec (k := k) z xs s v).2.1.2 E τ e).1
    have b := ((fin_spec (k := k) z' xs s v).2.1.2 E τ (h1 ▸ e)).1
    rw [aim, if_pos hp.1] at a b
    rw [← a, ← b, hf]
  have ht : Told keyed z z' xs := ⟨h1, hp, fun s v E => by
    by_cases e : Planted (bst keyed xs) s v
    · exact points_shift 0 E (by simpa only [pathMap, if_pos e] using h3 s v)
    · rw [← (fin_spec (k := k) z xs s v).2.2 e E, ← (fin_spec (k := k) z' xs s v).2.2 e E, hf]⟩
  refine Prod.ext (Prod.ext h1 (Prod.ext (funext fun s => funext fun v => ?_) h2))
    (funext fun s => funext fun v => coins_eq ht (hf s v))
  by_cases e : Planted (bst keyed xs) s v
  · exact hp s v e
  · simpa only [pathMap, if_neg e] using h3 s v
end Seed.Setup.Bt
