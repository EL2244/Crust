import Graupel.Adaptive.Quantum.Proof.SpareCode
/-! # Gate values that are drawn at the end of a corruption may come from a private oracle -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Graupel.Falls.Signer (mean_swap avg_again upfront)
open scoped ENNReal
namespace Spare
variable {τ α : Type} {E : Evaluator} (P : Setting E)

theorem avg_then {β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem val_mapped {Q σ β : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : β → σ → ℝ≥0∞) (f : α → β) (p : Prog Q R α) (s) :
    val h fin (f <$> p) s = avg (lawWith h p s) fun r => fin (f r.1) r.2 := (congrArg (avg · _) (lawWith_map ..)).trans (avg_map ..)
/-- A host that draws its secrets as it goes, against a host that reads them from a table drawn from w and fitted to what was
drawn so far. -/
theorem val_le_fit {Q σ σ' γ W : Type} {R : Q → Type} (w : PMF W) {h : (x : Q) → σ → PMF (R x × σ)} {h' : W → (x : Q) → σ' → PMF (R x × σ')}
    {fin : α → σ → ℝ≥0∞} {fin' : W → α → σ' → ℝ≥0∞} (Rel : σ → σ' → γ → Prop) (fit : γ → W → W)
    (last : ∀ a s t d K, Rel s t d → fin a s ≤ fin' K a t)
    (step : ∀ x s t d (F : R x × σ → ℝ≥0∞) (F' : W → R x × σ' → ℝ≥0∞), Rel s t d →
      (∀ r s' t' d', Rel s' t' d' → F (r, s') ≤ avg w fun K => F' (fit d' K) (r, t')) →
      avg (h x s) F ≤ avg w fun K => avg (h' (fit d K) x t) (F' (fit d K))) (p : Prog Q R α) :
    ∀ s t d, Rel s t d → val h fin p s ≤ avg w fun K => val (h' (fit d K)) (fin' (fit d K)) p t := by
  induction p with
  | ret a => intro s t d r; simp only [val_ret]; exact (avg_const w _).ge.trans (avg_le_avg fun K _ => last a s t d _ r)
  | draw q k ih => intro s t d r; simp only [val_draw]; rw [mean_swap]; exact avg_le_avg fun b _ => ih b s t d r
  | ask x k ih =>
    intro s t d r; simp only [val_ask]
    exact step x s t d _ (fun K r => val (h' K) (fin' K) (k r.1) r.2) r fun y s' t' d' r' => ih y s' t' d' r'

/-! ## The tables -/
/-- The private tables of the layer imitate, and the values L over the table K. -/
def tab (K : Cache) (g : (z : Cell) → z.Ans) : (z : Gate.Edge ⊕ Cell) → Two (fun _ => Key) Cell.Ans z | .inl e => K e | .inr z => g z
def fit (L : Gate.Edge → Option Key) (K : Cache) : Cache := fun e => (L e).getD (K e)
theorem redraw {L : Gate.Edge → Option Key} {e} (h : L e = none) (Φ : Cache → ℝ≥0∞) : (avg (unif Cache) fun K => Φ (fit L K)) =
    avg (unif Key) fun w => avg (unif Cache) fun K => Φ (fit (update L e (some w)) K) := by
  refine (avg_again (dec := inferInstance) e (fun _ => Equiv.refl _) fun K => Φ (fit L K)).trans (congrArg _ (funext fun w => congrArg _ (funext fun K => ?_)))
  refine congrArg Φ (funext fun z => ?_)
  by_cases y : z = e
  · subst y; simp [fit, h]
  · simp [fit, update_of_ne y]
/-- The pairs whose key is shown. -/
abbrev shown (m : Memory E) (p : Party × Party) : Prop := (m.keys p).isSome
variable (g : (z : Cell) → z.Ans) (H : (x : Sums.Call) → τ → PMF (x.Reply × τ))
theorem law_right (K) (p : Below α) : ∀ t, lawWith (Up.beside (tab K g) H) (right p) t = lawWith (Up.beside g H) p t := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw d f ih => exact fun t => congrArg d.bind (funext fun b => ih b t)
  | ask y f ih => intro t; rcases y with x | z <;> exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
theorem law_fill (K) (m : Memory E) (t) (l : List Gate.Edge) : ∀ s : Store E, lawWith (Up.beside (tab K g) H) (fill m l s) t =
    .pure ({ s with gate := s.gate.load (shown m ·.1) K l }, t) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons e l ih =>
    intro s
    rw [Gate.load_cons, fill, List.foldlM_cons, lawWith_seq]
    by_cases u : shown m e.1 ∧ s.gate.value e = none
    · rw [if_pos u, if_pos u, lawWith_map, spare, lawWith_call]
      exact (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans ((PMF.pure_bind ..).trans (ih _))
    · rw [if_neg u, if_neg u]; exact (PMF.pure_bind ..).trans (ih _)
variable {L : Gate.Edge → Option Key} {sent : List (Digest × Party)} {c : Cache} {m : Memory E} {s : Store E} {b : Gate.State}
theorem still_right (K) {p p' : Below α} (e : p' = p) :
    (simJudge (Up.beside g H) (Up.beside (tab K g) H)).Still (fun _ w => w.1 = w.2) 0 p (right p') := fun _ w r F F' l => by
  rw [law_right, e, r]; exact avg_le_avg fun a _ => l _ _ ⟨rfl, rfl⟩
theorem agree (t : Gate.Paired (shown m) L sent c s.gate b) (K) :
    Agree (simJudge (Up.beside g H) (Up.beside (tab (fit L K) g) H)) (fun _ w => w.1 = w.2) 0 ((eagerExtra P).reads m s c)
      (reading P m { s with gate := b }) m.keys := by
  refine ⟨fun _ => still_right g H _ rfl, fun _ _ => still_right g H _ rfl, fun _ => still_right g H _ rfl,
    fun _ _ _ _ => still_right g H _ (t.ask ..), fun _ _ _ => still_right g H _ rfl, fun k x e => ?_⟩
  rcases x with _ | ⟨i, j, d, u⟩ | _
  · exact still_right g H _ rfl
  swap; · exact still_right g H _ rfl
  refine still_pure (c ((i, j), d, u)) (fun _ => rfl) fun w => ?_
  show lawWith _ ((b.value ((i, j), d, u)).elim _ _) w = _
  rcases (t.shown ((i, j), d, u) (Option.isSome_of_mem e)).2 with q | q
  · rw [q]; rfl
  · rw [q.1]; exact (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, w)) (by simp only [tab, fit, q.2]; rfl))

/-! ## The end of a corruption -/
theorem gather_le {a₀ : Gate.State} {L₀} (Φ : Cache → ℝ≥0∞) (F : (Store E × Cache) × τ → ℝ≥0∞) (t)
    (k : ∀ a c L, Gate.Reads (shown m) a₀ L₀ [] a c L → F (({ s with gate := a }, c), t) ≤ avg (unif Cache) fun K => Φ (fit L K))
    (l : List Gate.Edge) : ∀ a c L, Gate.Reads (shown m) a₀ L₀ l a c L →
      avg (lawWith (Up.beside g H) (gather (imitating P) m l ({ s with gate := a }, c)) t) F ≤ avg (unif Cache) fun K => Φ (fit L K) := by
  induction l with
  | nil => exact fun a c L r => (avg_pure ..).trans_le (k a c L r)
  | cons e l ih =>
    intro a c L r
    rw [gather, lawWith_seq]
    split_ifs with u
    swap
    · refine (congrArg (avg · F) (PMF.pure_bind ..)).trans_le (ih a c L { r with shown := fun z v n => r.shown z v fun q => ?_ })
      rcases List.mem_cons.1 q with rfl | q; exacts [u v, n q]
    have old (z) (v : shown m z.1) (n : z ∉ l) (q : z ≠ e) := r.shown z v fun w => (List.mem_cons.1 w).elim q n
    have law : lawWith (Up.beside g H) ((fun r => (r.2, update c e r.1)) <$> (imitating P).value e { s with gate := a }) t =
        (a.edge e).map fun r => (({ s with gate := r.2 }, update c e r.1), t) := by
      simp only [imitating, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    rw [law, avg_then, Gate.State.edge_eq]
    refine (avg_map ..).trans_le ?_
    cases q : a.value e with
    | some w =>
      refine (avg_pure ..).trans_le (ih a _ L { r with shown := fun z v n => ?_ })
      by_cases y : z = e
      · rw [y, update_self, q]
      · rw [update_of_ne y]; exact old z v n y
    | none =>
      have n₀ : a₀.value e = none := by cases w : a₀.value e; exacts [rfl, nomatch (r.fills.keeps e _ w).symm.trans q]
      have val (w) := Gate.enter_value (v := w) q
      rw [redraw ((r.new e n₀).trans q)]
      refine (avg_map ..).trans_le (avg_le_avg fun w _ => ih _ _ (update L e (some w)) ⟨r.fills.enter q w, fun z v n => ?_,
        fun z v => ?_, fun z v => ?_, fun z v => ?_⟩)
      · rw [val]
        by_cases y : z = e
        · rw [y, update_self, update_self]
        · rw [update_of_ne y, update_of_ne y]; exact old z v n y
      · rw [val, update_of_ne (by rintro rfl; exact v u)]; exact r.hidden z v
      · rw [update_of_ne (by rintro rfl; exact v n₀)]; exact r.old z v
      · rw [val, update_apply, update_apply, r.new z v]

/-! ## One request -/
theorem answering_message {x : Call E} (h : ¬ x.isOra) (m s) : answering P x (m, s) = before P m x s >>= fun s =>
    right ((imitating P).serve P x (m, s.1)) >>= fun r => (r.1, r.2.1, ·, s.2) <$> after P r.2.1 s.2 x r.2.2 := by
  cases x <;> first | rfl | exact absurd rfl h
/-- The step before a request reads values that the left gate holds. -/
theorem before_law (t : Gate.Paired (shown m) L sent c s.gate b) (x : Call E) : ∃ b' sent', Gate.Paired (shown m) L sent' c s.gate b' ∧
    (∀ K w, lawWith (Up.beside (tab (fit L K) g) H) (before P m x ({ s with gate := b }, sent)) w = .pure (({ s with gate := b' }, sent'), w)) ∧
    ∀ j W, x = .emit j W → (W.view P, j) ∈ sent' ∧ ∀ k ∈ W.t.signers.erase j,
      b'.value (Gate.edgeOf (W.view P) j k) = s.gate.value (Gate.edgeOf (W.view P) j k) ∧
      b'.value (Gate.edgeOf (W.view P) k j) = s.gate.value (Gate.edgeOf (W.view P) k j) := by
  by_cases e : ∀ j W, x ≠ .emit j W
  · exact ⟨b, sent, t, fun _ _ => by cases x <;> first | rfl | exact absurd rfl (e _ _), fun j W q => absurd q (e j W)⟩
  obtain ⟨j, W, rfl⟩ : ∃ j W, x = .emit j W := by simpa using e
  obtain ⟨t', same⟩ := t.load ((W.t.signers.erase j).sort.flatMap fun k => [Gate.edgeOf (W.view P) j k, Gate.edgeOf (W.view P) k j])
    (W.view P, j)
  refine ⟨_, _, t', fun K w => ?_, ?_⟩
  · rw [before, lawWith_map, law_fill, PMF.pure_map, Gate.load_congr (V' := c) _ _ fun z u n => ?_]
    simp only [fit, ((t.shown z u).2.resolve_left fun q => nomatch q.symm.trans n).2, Option.getD_some]
  · rintro _ _ ⟨⟩
    exact ⟨List.mem_cons_self, fun k u => ⟨same _ (List.mem_flatMap.2 ⟨k, (mem_sort _).2 u, by simp⟩),
      same _ (List.mem_flatMap.2 ⟨k, (mem_sort _).2 u, by simp⟩)⟩⟩
theorem step_le (t : Gate.Paired (shown m) L sent c s.gate b) (x : Call E) (w : τ) (F : (x.Reply × Memory E × Store E × Cache) × τ → ℝ≥0∞)
    (F' : Cache → (x.Reply × Memory E × Store E × List (Digest × Party)) × τ → ℝ≥0∞)
    (next : ∀ y (m' : Memory E) (s' : Store E) b' sent' c' L' w', Gate.Paired (shown m') L' sent' c' s'.gate b' →
      F ((y, m', s', c'), w') ≤ avg (unif Cache) fun K => F' (fit L' K) ((y, m', { s' with gate := b' }, sent'), w')) :
    avg (lawWith (Up.beside g H) (serve P (imitating P) (eagerExtra P) x (m, s, c)) w) F ≤ avg (unif Cache) fun K =>
      avg (lawWith (Up.beside (tab (fit L K) g) H) (answering P x (m, { s with gate := b }, sent)) w) (F' (fit L K)) := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    rename_i z
    simp only [serve, answering, lawWith_map, avg_map, comp_def]
    refine (avg_le_avg fun a _ => next a.1 m s b sent c L a.2 t).trans ((mean_swap ..).trans_le (avg_le_avg fun K _ => ?_))
    refine (agree P g H t K).oracle P m (fun _ _ _ _ r => r) z 0 (w, w) rfl _ _ ?_
    rintro ⟨a, u⟩ ⟨a', u'⟩ ⟨e, e'⟩; cases e; cases e'; exact le_rfl
  obtain ⟨b, sent, t, pre, near⟩ := before_law P g H t x
  simp only [serve_message _ _ _ hx, answering_message P hx, message, lawWith_seq, pre, PMF.pure_bind, law_right, avg_then]
  rw [show (eagerExtra P).before x m s = pure s from rfl, lawWith_pure, avg_pure, mean_swap]
  refine leaves_post (H := Up.beside g H) (w := (w, w)) (serve_sim P x hx m (s' := { s with gate := b }) ⟨rfl, rfl, t⟩ near)
    (keys_step P (imitating P) x m s) _ _ ?_
  rintro ⟨⟨y, m', s'⟩, u⟩ ⟨⟨_, _, s''⟩, u'⟩ ⟨keys, rfl, rfl, eu, e, t'⟩
  dsimp only at keys eu e t' ⊢
  generalize s''.gate = b' at e t'
  subst e eu
  by_cases fin : x = .finish
  · subst fin
    simp only [if_true, lawWith_map, avg_map, comp_def, after, law_fill, avg_pure]
    rw [show (eagerExtra P).after .finish m' s' = pure s' from rfl, lawWith_pure, avg_pure]
    refine gather_le P g H (a₀ := s'.gate) (L₀ := L) (s := s') (fun K => F' K ((y, m', { s' with gate := b'.load (shown m' ·.1) K _ }, sent), u))
      (fun r => F ((y, m', r.1), r.2)) u (fun a c' L' r => ?_) points s'.gate c L
      ⟨.refl _, fun z _ n => absurd (by unfold points; simp) n, fun _ _ => rfl, fun _ _ => rfl, fun z q => (t'.loaded z q).trans q.symm⟩
    obtain ⟨t'', gap⟩ := t'.gathered keys.2 r (l := sent.flatMap fun y => (List.finRange 128).map (Gate.edgeOf y.1 y.2))
      fun y q j => List.mem_flatMap.2 ⟨y, q, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
    refine (next y m' { s' with gate := a } _ sent c' L' u t'').trans_eq (congrArg _ (funext fun K => ?_))
    rw [Gate.load_congr (V := fit L' K) (V' := c') _ _ fun z q n => by simp only [fit, gap z q n, Option.getD_some]]
  have t' : Gate.Paired (shown m') L sent c s'.gate b' := by unfold shown; rwa [keys.1 fin]
  simp only [if_neg fin, lawWith_map, lawWith_pure, PMF.pure_map, avg_pure, avg_map, comp_def]
  by_cases opens : (∃ j z l, x = .reveal j z l) ∨ ∃ j z, x = .bare j z
  · have left : (eagerExtra P).after x m' s' = m'.listed.foldlM (fun s y => toss P m' y s) s' := by
      rcases opens with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have right' (s) : after P m' sent x s = right (m'.listed.foldlM (fun s y => toss P m' y s) s) := by
      rcases opens with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    simp only [left, right', law_right]
    rw [mean_swap]
    refine tosses P (H := Up.beside g H) m' _ s' { s' with gate := b' } (u, u) ⟨rfl, rfl, t'⟩ _ _ ?_
    rintro ⟨s₁, u₁⟩ ⟨s₂, u₂⟩ ⟨eu, e, t₁⟩
    cases eu
    exact (next y m' s₁ _ sent c L u₁ t₁).trans_eq (by rw [← show s₂ = _ from e])
  · have left : (eagerExtra P).after x m' s' = pure s' := by
      cases x <;> first | rfl | exact absurd (.inl ⟨_, _, _, rfl⟩) opens | exact absurd (.inr ⟨_, _, rfl⟩) opens
    have right' (s) : after P m' sent x s = pure s := by
      cases x <;> first | rfl | exact absurd rfl fin | exact absurd (.inl ⟨_, _, _, rfl⟩) opens | exact absurd (.inr ⟨_, _, rfl⟩) opens
    simp only [left, right', lawWith_pure, avg_pure]
    exact next y m' s' b' sent c L u t'

/-! ## The whole run -/
omit P g H
variable (F : Primitives E) (n N : ℕ)
theorem worth_le (M : Up.Fix (Public engine) Sums.Call.Reply Output) (g) (B) :
    (M.under (eager F n N) g).worth B ≤ avg (unif Cache) fun K => (M.under (imitate F n N) (tab K g)).worth B := by
  let Rel (s : (eager F n N).σ × M.σ) (t : (imitate F n N).σ × M.σ) (L : Gate.Edge → Option Key) : Prop :=
    ∃ T m s' c b sent w, s = ((T, m, s', c), w) ∧ t = ((T, m, { s' with gate := b }, sent), w) ∧ Gate.Paired (shown m) L sent c s'.gate b
  have run := val_le_fit (unif Cache) (h := (M.under (eager F n N) g).host) (h' := fun K => (M.under (imitate F n N) (tab K g)).host)
    (fin := (M.under (eager F n N) g).fin) (fin' := fun K => (M.under (imitate F n N) (tab K g)).fin) Rel fit
    (by rintro o _ _ L K ⟨T, m, s, c, b, sent, w, rfl, rfl, -⟩; exact le_rfl) (by
      rintro x _ _ L G G' ⟨T, m, s, c, b, sent, w, rfl, rfl, t⟩ next
      refine ((Up.avg_under ..).trans (val_mapped ..)).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun K =>
        ((Up.avg_under M (imitate F n N) (tab (fit L K) g) x _ w (G' (fit L K))).trans (val_mapped ..)).symm)))
      exact step_le ⟨F, n, N, T⟩ g M.host t x w (fun r => G (r.1.1, (T, r.1.2), r.2)) (fun K r => G' K (r.1.1, (T, r.1.2), r.2))
        fun y m' s' b' sent' c' L' w' t' => next y _ _ L' ⟨T, m', s', c', b', sent', w', rfl, rfl, t'⟩)
  refine (Up.first_under ..).trans_le (le_of_le_of_eq ?_ ((congrArg _ (funext fun K => Up.first_under M (imitate F n N) (tab K g) _)).trans
    (mean_swap ..)).symm)
  refine avg_le_avg fun y _ => (val_mapped ..).trans_le (le_of_le_of_eq ?_ ((congrArg _ (funext fun K =>
    (val_mapped ..).trans (congrArg (avg · _) (law_right g M.host K _ _)))).trans (mean_swap ..)).symm)
  refine avg_le_avg fun r u => ?_
  obtain ⟨⟨i, T, m, s⟩, w⟩ := r
  have start : Leaves (fun r : Public engine × Table × Memory E × Store E => r.2.2.1 = .start ∧ r.2.2.2.gate = .start)
      ((Wide.imitate F n N).first y.1) := fun _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨rfl, e⟩ := lawWith_leaves start _ _ u
  dsimp only at e
  exact run (B i) ((T, .start, s, 0), w) ((T, .start, s, []), w) (fun _ => none) ⟨T, .start, s, 0, s.gate, [], w, rfl, rfl,
    rfl, rfl, rfl, fun _ _ => rfl, nofun, fun _ _ => rfl, by rw [e]; nofun⟩
/-- The tables of the run with all gate values drawn first. -/
abbrev Rest := Cell ⊕ Sums.Cell
abbrev Rest.Ans : Rest → Type := Two Cell.Ans Sums.Cell.Ans
instance : ∀ z : Rest, Countable z.Ans
  | .inl (.seal z) => table_countable (.own z) | .inl (.gate z) => table_countable (.gate z) | .inl (.pad z) => table_countable (.pad z)
  | .inl (.coin z) => table_countable (.coin z) | .inl (.prf k x) => table_countable (.prf k x)
  | .inr (.inl z) => table_countable (.top z) | .inr (.inr z) => table_countable (.place z)
def spot : (Gate.Edge ⊕ Cell) ⊕ Sums.Cell → Rest ⊕ Gate.Edge | .inl (.inl e) => .inr e | .inl (.inr z) => .inl (.inl z) | .inr z => .inl (.inr z)
def same : (z : (Gate.Edge ⊕ Cell) ⊕ Sums.Cell) → Two Rest.Ans (fun _ => Key) (spot z) → Two (Two (fun _ => Key) Cell.Ans) Sums.Cell.Ans z
  | .inl (.inl _), v | .inl (.inr _), v | .inr _, v => v
end Spare
open Spare in
theorem spares : Spares := fun E F n N rel B _ _ _ => by
  beta_reduce
  rw [← chance_comp, ← chance_comp, chance_eq, chance_eq]
  let Γ := (eager F n N).comp (Sums.sums E n rel); let Γ' := (imitate F n N).comp (Sums.sums E n rel)
  let p (K : Cache) : Prog Rest Rest.Ans Bool := ((Game.play Γ' B).via fun z => same z <$> call (spot z)).via (Signer.fill K)
  have a := Moment.tables.1 _ _ _ _ _ Γ'.ν (laws (laws Cell.law Sums.Cell.law) fun _ => unif Key) spot same (Game.play Γ' B)
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
  have b := upfront (laws Cell.law Sums.Cell.law) ((Game.play Γ' B).via fun z => same z <$> call (spot z)) (fun _ => none) (fun _ => none)
    fun _ => rfl
  have c : lazy Γ'.ν (Game.play Γ' B) (fun _ => none) = lazy (laws Cell.law Sums.Cell.law) (sample (unif Cache) >>= p) fun _ => none := by
    refine a.symm.trans (b.trans ?_)
    simp only [Option.getD_none, lazy_sample]
    congr!
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (le_of_le_of_eq ?_ (congrArg (· true) c.symm))
  refine (Signer.lazy_add (d := 0) (laws Cell.law Sums.Cell.law) fun g => ?_).trans_eq (add_zero _)
  refine le_add_right ((Up.worth_on ..).symm.trans_le (((congrArg (·.worth B) (Up.fix_comp (eager F n N) (Sums.sums E n rel) g)).trans_le
    (Spare.worth_le F n N _ _ B)).trans_eq ?_))
  refine Eq.trans (congrArg _ (funext fun K => ?_)) (bind_true ..).symm
  let G : (z : (Gate.Edge ⊕ Cell) ⊕ Sums.Cell) → Two (Two (fun _ => Key) Cell.Ans) Sums.Cell.Ans z :=
    fun | .inl z => tab K (fun z => g (.inl z)) z | .inr z => g (.inr z)
  refine (congrArg (·.worth B) (Up.fix_comp (imitate F n N) (Sums.sums E n rel) G)).symm.trans ((Up.worth_on ..).trans ?_)
  show fixed G (Game.play Γ' B) true = fixed g (p K) true
  rw [show p K = _ from Common.via_via ..]
  exact congrArg (fun d : PMF Bool => d true) (Wait.fixed_route (by rintro ((_ | _) | _) <;> rfl) _).symm
end Graupel.Falls.Wide.Steady
