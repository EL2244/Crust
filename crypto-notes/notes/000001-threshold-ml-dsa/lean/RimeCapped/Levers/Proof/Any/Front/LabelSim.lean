import RimeCapped.Levers.Proof.Any.Front.LabelRel
/-! # Any T of N: code of the game beside code of the direct game -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Any (nearest Tag Masked)
variable {G : Sharing} {D : Draws G} {α β : Type} {L : Option (Label G × Dig)} {b m m' n : ℕ}

/-- The chance that one of m new labels meets an older one, after b labels. -/
def span (b m : ℕ) : ℝ≥0∞ := ∑ x ∈ range m, ((b + x : ℕ) : ℝ≥0∞) / 2 ^ 512
theorem span_add (b m m' : ℕ) : span b (m + m') = span b m + span (b + m) m' := by simp only [span, sum_range_add, Nat.add_assoc]
theorem span_le (Q : ℕ) : span 0 Q ≤ (Q : ℝ≥0∞) ^ 2 / 2 ^ 513 := by
  have e : 2 * ∑ x ∈ range Q, x ≤ Q ^ 2 := by
    rw [mul_comm, sum_range_id_mul_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  simp only [span, zero_add, div_eq_mul_inv, ← sum_mul]
  rw [pow_succ' 2 512, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  gcongr
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ≥0∞)).2 e
/-- The table holds the label L, if there is one. -/
def Has (L : Option (Label G × Dig)) (T : Table₀ D) : Prop := ∀ x ∈ L, lab T x.1 = some x.2
/-- The code d of the game lies below the code d' of the direct game, and draws at most m new labels. -/
def Twin (L : Option (Label G × Dig)) (m : ℕ) (d : Any.Code D α) (d' : Code D α) : Prop :=
  ∀ b T T', Near b T T' → Has L T → ∀ (F : α × Table₀ D → ℝ≥0∞) (F' : α × Table D → ℝ≥0∞), (∀ r, F r ≤ 1) → Nice F' →
    (∀ v S S', Near (b + m) S S' → Has L S → F (v, S) ≤ F' (v, S')) → mean (run₀ d T) F ≤ mean (run d' T') F' + span b m
theorem mean_run₀_bind (d : Any.Code D α) (f : α → Any.Code D β) (T : Table₀ D) (F : β × Table₀ D → ℝ≥0∞) :
    mean (run₀ (d >>= f) T) F = mean (run₀ d T) fun r => mean (run₀ (f r.1) r.2) F := mean_lawWith_seq _ _ _ _ _
theorem Nice.add_const {F : α × Table D → ℝ≥0∞} (h : Nice F) (e : ℝ≥0∞) : Nice fun r => F r + e := fun v T z hz => by
  rw [mean_add_const, ← h v T z hz]
theorem Has.update {T : Table₀ D} (h : Has L T) {z : Spot₀ G} (hz : T z = none) (v) : Has L (update T z v) := by
  rintro ⟨x, d⟩ hx
  have := h _ hx
  cases x <;> exact (up_ne₀ (fun e => by subst e; cases hz.symm.trans this) _).trans this
theorem run₀_fresh {T : Table₀ D} {z : Spot₀ G} (h : T z = none) :
    run₀ (call z) T = (oracle₀ D z).map fun v => (v, update T z (some v)) := (lawWith_call _ z T).trans (ro_none _ h)
theorem run₀_known {T : Table₀ D} {z : Spot₀ G} {v} (h : T z = some v) : run₀ (call z) T = .pure (v, T) := (lawWith_call _ z T).trans (ro_some _ h)
theorem Label.run_fresh {T : Table₀ D} {X : Label G} (h : lab T X = none) : run₀ (X.ask₀ D) T = (unif Dig).map fun d => (d, X.put₀ T d) := by
  cases X with
  | tag vw i l => exact run₀_fresh (z := .inr (.inl (.tag vw i l))) h
  | mask vw j ct c => exact run₀_fresh (z := .inr (.inl (.mask vw j ct c))) h
theorem Label.run_known {T : Table₀ D} {X : Label G} {d} (h : lab T X = some d) : run₀ (X.ask₀ D) T = .pure (d, T) := by
  cases X with
  | tag vw i l => exact run₀_known (z := .inr (.inl (.tag vw i l))) h
  | mask vw j ct c => exact run₀_known (z := .inr (.inl (.mask vw j ct c))) h

namespace Twin
theorem mono {d : Any.Code D α} {d' : Code D α} (h : Twin L m d d') (hm : m ≤ m') : Twin L m' d d' := fun b T T' N H F F' h1 hn hr => by
  refine (h b T T' N H F F' h1 hn fun v S S' c => hr v S S' (c.mono (by omega))).trans (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset (range_mono hm)
theorem pure (v : α) : Twin (D := D) L 0 (pure v) (pure v) := fun b T T' N H F F' _ _ hr => by
  rw [run_pure, mean_pure]; exact ((mean_lawWith_pure ..).trans_le (hr v T T' N H)).trans le_self_add
theorem bind {d : Any.Code D α} {d' : Code D α} {f : α → Any.Code D β} {f' : α → Code D β} (h : Twin L m d d')
    (h' : ∀ v, Twin L m' (f v) (f' v)) : Twin L (m + m') (d >>= f) (d' >>= f') := fun b T T' N H F F' h1 hn hr => by
  rw [mean_run₀_bind, run_bind, mean_bind, span_add]
  refine (h b T T' N H _ _ (fun _ => mean_le_one _ h1) ((hn.run f').add_const (span (b + m) m')) fun v S S' c c' =>
    h' v (b + m) S S' c c' F F' h1 hn fun v S S' c => hr v S S' (by rwa [← Nat.add_assoc])).trans_eq ?_
  rw [mean_add_const]; ring
theorem bind₀ {d : Any.Code D α} {d' : Code D α} {f : α → Any.Code D β} {f' : α → Code D β} (h : Twin L 0 d d')
    (h' : ∀ v, Twin L m (f v) (f' v)) : Twin L m (d >>= f) (d' >>= f') := (h.bind h').mono (Nat.zero_add m).le
theorem map {d : Any.Code D α} {d' : Code D α} (h : Twin L m d d') (f : α → β) : Twin L m (f <$> d) (f <$> d') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind (m' := 0) fun _ => pure _
theorem draw (p : PMF β) {k : β → Any.Code D α} {k' : β → Code D α} (h : ∀ v ∈ p.support, Twin L m (k v) (k' v)) :
    Twin L m (.draw p k) (.draw p k') := fun b T T' N H F F' h1 hn hr => by
  simp only [run₀, run, lawWith, mean_bind]
  rw [← mean_add_const]
  exact mean_mono _ fun v hv => h v hv b T T' N H F F' h1 hn hr
theorem sample (p : PMF α) : Twin (D := D) L 0 (sample p) (sample p) := draw p fun v _ => pure v
theorem each {f : Fin n → Any.Code D α} {f' : Fin n → Code D α} (h : ∀ j, Twin L m (f j) (f' j)) : Twin L (n * m) (each n f) (each n f') := by
  induction n with
  | zero => exact (pure _).mono (Nat.zero_le _)
  | succ n ih => exact ((h 0).bind fun _ => (ih fun j => h j.succ).bind (m' := 0) fun _ => pure _).mono (by rw [Nat.succ_mul]; omega)
theorem ite (c : Prop) [Decidable c] {d e : Any.Code D α} {d' e' : Code D α} (h : Twin L m d d') (h' : Twin L m e e') :
    Twin L m (if c then d else e) (if c then d' else e') := by split <;> assumption
theorem elim {γ : Type} (o : Option γ) {d : Any.Code D α} {d' : Code D α} {f : γ → Any.Code D α} {f' : γ → Code D α} (h : Twin L m d d')
    (h' : ∀ v, o = some v → Twin L m (f v) (f' v)) : Twin L m (o.elim d f) (o.elim d' f') := by
  cases o; exacts [h, h' _ rfl]

/-! ## Calls -/
/-- Calls at two points that hold the same value, and whose new values keep the relation. -/
theorem call {z : Spot₀ G} {z' : Spot G} {γ : Type} (p : PMF γ) (out : _ → γ) (out' : Val D z' → γ) (into : γ → _) (into' : γ → Val D z')
    (law : oracle₀ D z = p.map into) (law' : oracle D z' = p.map into') (back : ∀ v, out (into v) = v) (back' : ∀ v, out' (into' v) = v)
    (same : ∀ b T T', Near b T T' → Has L T → (T z).map out = (T' z').map out' ∧
      ∀ v, Near b (update T z (some (into v))) (update T' z' (some (into' v)))) :
    Twin L 0 (out <$> Common.call z) (out' <$> Common.call z') := fun b T T' N H F F' h1 hn hr => by
  obtain ⟨e, e'⟩ := same b T T' N H
  rw [run_map, mean_map, run₀, mean_lawWith_map, lawWith_call]
  refine le_trans ?_ le_self_add
  rcases c : T z with _ | v <;> rcases c' : T' z' with _ | v' <;> rw [c, c'] at e
  · rw [ro_none _ c, run_fresh c', law, law']
    simp only [mean_map, back, back']
    exact mean_mono _ fun v _ => hr _ _ _ (e' v) (H.update c _)
  · cases e
  · cases e
  · rw [ro_some _ c, run_known c', mean_pure, mean_pure, Option.some.inj e]
    exact hr _ _ _ N H
theorem hash (y : Bytes) : Twin L 0 (Any.Code.hash D y) (Code.hash D y) := by
  have := call (D := D) (L := L) (z := .inl y) (z' := .inl y) (unif Out) id id id id (PMF.map_id _).symm (PMF.map_id _).symm (fun _ => rfl)
    (fun _ => rfl) fun b T T' N _ => ⟨congrArg _ (N.hash y), N.put_hash y⟩
  rwa [id_map, id_map] at this
theorem cell {c : Cell G} (hc : ∀ L : Label G, c ≠ L.cell) : Twin L 0 (Any.Code.ask D c) (Code.ask D c) := by
  have := call (D := D) (L := L) (z := .inr (.inl c)) (z' := Middle.cell c) (c.law D) id id id id (PMF.map_id _).symm (PMF.map_id _).symm
    (fun _ => rfl) (fun _ => rfl) fun b T T' N _ => ⟨congrArg _ (N.cell c), N.put_cell hc⟩
  rwa [id_map, id_map] at this
theorem own (i : Party G) (d : Dig) : Twin L 0 (Any.Code.keyed D (.own i d)) (Code.seal D (.own i d)) := by
  have := call (D := D) (L := L) (z := .inr (.inr (.own i d))) (z' := sealed (.own i d)) (unif Dig) id id id id (PMF.map_id _).symm
    (PMF.map_id _).symm (fun _ => rfl) (fun _ => rfl) fun b T T' N _ => ⟨congrArg _ (N.own i d), N.put_own i d⟩
  rwa [id_map, id_map] at this
theorem tagAt (vw : Dig) (i l : Party G) (d : Dig) :
    Twin (some (.tag vw i l, d)) 0 (Any.Code.keyed D (.tag (min i l) (max i l) d)) (Code.seal D (.tag vw i l)) := by
  have := call (D := D) (L := some (.tag vw i l, d)) (z := .inr (.inr (.tag (min i l) (max i l) d))) (z' := sealed (.tag vw i l)) (unif Tag)
    id id id id (PMF.map_id _).symm (PMF.map_id _).symm (fun _ => rfl) (fun _ => rfl) fun b T T' N H =>
      ⟨congrArg _ (by have := N.tag vw i l; rw [H _ rfl] at this; exact this.symm), N.put_tag (H _ rfl)⟩
  rwa [id_map, id_map] at this
theorem maskAt (vw j ct c) (i l : Party G) (d : Dig) :
    Twin (some (.mask vw j ct c, d)) 0 (Any.Code.keyed D (.mask i l d)) (Code.seal D (.mask vw j ct c i l)) := by
  have := call (D := D) (L := some (.mask vw j ct c, d)) (z := .inr (.inr (.mask i l d))) (z' := sealed (.mask vw j ct c i l)) (unif Masked)
    id id id id (PMF.map_id _).symm (PMF.map_id _).symm (fun _ => rfl) (fun _ => rfl) fun b T T' N H =>
      ⟨congrArg _ (by have := N.mask vw j ct c i l; rw [H _ rfl] at this; exact this.symm), N.put_mask (H _ rfl) i l⟩
  rwa [id_map, id_map] at this
/-- The game reads a label, and the direct game draws it early. -/
theorem label (X : Label G) {f : Dig → Any.Code D α} {d' : Code D α} (h : ∀ d, Twin (some (X, d)) m (f d) d') :
    Twin none (1 + m) (X.ask₀ D >>= f) d' := fun b T T' N _ F F' h1 hn hr => by
  rw [mean_run₀_bind, span_add]
  rcases c : lab T X with _ | d
  · have e1 : mean (run₀ (X.ask₀ D) T) (fun r => mean (run₀ (f r.1) r.2) F) = mean (unif Dig) fun d => mean (run₀ (f d) (X.put₀ T d)) F := by
      rw [Label.run_fresh c, mean_map]
    have e2 : mean (run d' T') F' = mean (unif Dig) fun d => mean (run d' (X.put T' d)) F' := by
      cases X <;> exact (hn.run fun _ : Unit => d') () T' _ ((N.cell _).symm.trans c)
    rw [e1, e2]
    calc _ ≤ mean (unif Dig) fun d => (mean (run d' (X.put T' d)) F' + span (b + 1) m) + ind (∃ L, lab T L = some d) := mean_mono _ fun d _ => by
          by_cases q : ∃ L, lab T L = some d
          · rw [ind_pos q]; exact (mean_le_one _ h1).trans le_add_self
          · refine le_trans (h d _ _ _ (N.put_label c fun L e => q ⟨L, e⟩) ?_ F F' h1 hn fun v S S' c _ =>
              hr v S S' (by rwa [← Nat.add_assoc]) nofun) le_self_add
            rintro _ ⟨⟩; rw [lab_put, update_self]
      _ ≤ _ := by
          rw [mean_add, mean_add_const, add_assoc, add_comm (span b 1)]
          gcongr
          simpa [span] using N.mean_old
  · have e1 : mean (run₀ (X.ask₀ D) T) (fun r => mean (run₀ (f r.1) r.2) F) = mean (run₀ (f d) T) F := by
      rw [Label.run_known c, mean_pure]
    rw [e1]
    refine (h d (b + 1) T T' (N.mono le_self_add) (by rintro _ ⟨⟩; exact c) F F' h1 hn fun v S S' c _ =>
      hr v S S' (by rwa [← Nat.add_assoc]) nofun).trans ?_
    gcongr; exact le_add_self
theorem known (X : Label G) (d : Dig) : Twin (some (X, d)) 0 (Pure.pure d) (X.ask D) := fun b T T' N H F F' _ _ hr => by
  have e : run (X.ask D) T' = .pure (d, T') := by cases X <;> exact run_known ((N.cell _).symm.trans (H _ rfl))
  rw [e, mean_pure]; exact ((mean_lawWith_pure ..).trans_le (hr d T T' N H)).trans le_self_add
theorem ask (c : Cell G) : Twin none 1 (Any.Code.ask D c) (Code.ask D c) := by
  by_cases hc : ∀ L : Label G, c ≠ L.cell
  · exact (cell hc).mono zero_le_one
  obtain ⟨X, rfl⟩ : ∃ X : Label G, c = X.cell := by simpa using hc
  have := label X (known (D := D) X)
  rw [bind_pure] at this
  cases X <;> exact this
theorem tag (vw : Dig) (i l : Party G) : Twin none 1 (Any.Code.tag D vw i l) (Code.seal D (.tag vw i l)) := label (.tag vw i l) (tagAt vw i l)
theorem via (d : P α) : Twin L 0 (d.via (Any.Code.hash D)) (d.via (Code.hash D)) := by
  induction d with
  | ret v => exact pure v
  | draw p k ih => exact draw p fun v _ => ih v
  | ask y k ih => exact (hash y).bind₀ ih

/-! ## Steps that may fail -/
theorem need (o : Option α) : Twin L 0 (RimeCapped.need o : Any.Step D α).run (RimeCapped.need o : Step D α).run := pure o
theorem test (p : Prop) : Twin L 0 (RimeCapped.test p : Any.Step D Unit).run (RimeCapped.test p : Step D Unit).run := pure _
theorem opure (v : α) : Twin L 0 (Pure.pure v : Any.Step D α).run (Pure.pure v : Step D α).run := pure _
theorem fail : Twin L m (failure : Any.Step D α).run (failure : Step D α).run := (pure _).mono (Nat.zero_le _)
theorem obind {c : Any.Step D α} {d : Step D α} {k : α → Any.Step D β} {k' : α → Step D β} (h : Twin L m c.run d.run)
    (h' : ∀ v, Twin L m' (k v).run (k' v).run) : Twin L (m + m') (c >>= k).run (d >>= k').run := by
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM]
  exact h.bind fun o => by cases o; exacts [(pure _).mono (Nat.zero_le _), h' _]
theorem obind₀ {c : Any.Step D α} {d : Step D α} {k : α → Any.Step D β} {k' : α → Step D β} (h : Twin L 0 c.run d.run)
    (h' : ∀ v, Twin L m (k v).run (k' v).run) : Twin L m (c >>= k).run (d >>= k').run := (h.obind h').mono (Nat.zero_add m).le
theorem lift {c : Any.Code D α} {d : Code D α} (h : Twin L m c d) : Twin L m (liftM c : Any.Step D α).run (liftM d : Step D α).run :=
  h.bind (m' := 0) fun _ => pure _
theorem oeach {f : Fin n → Any.Step D α} {f' : Fin n → Step D α} (h : ∀ j, Twin L m (f j).run (f' j).run) :
    Twin L (n * m) (Common.each n f).run (Common.each n f').run := by
  induction n with
  | zero => exact (pure _).mono (Nat.zero_le _)
  | succ n ih => exact ((h 0).obind fun _ => (ih fun j => h j.succ).obind (m' := 0) fun _ => pure _).mono (by rw [Nat.succ_mul]; omega)
theorem odiscard {c : Any.Step D α} {d : Step D α} (h : Twin L m c.run d.run) : Twin L m (discard c).run (discard d).run := by
  show Twin L m ((fun _ => ()) <$> c).run ((fun _ => ()) <$> d).run
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.obind (m' := 0) fun _ => pure _
theorem oite (c : Prop) [Decidable c] {d e : Any.Step D α} {d' e' : Step D α} (h : Twin L m d.run d'.run) (h' : Twin L m e.run e'.run) :
    Twin L m (if c then d else e).run (if c then d' else e').run := by split <;> assumption
end Twin
end RimeCapped.Levers.Any.Middle
