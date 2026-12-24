import Graupel.Adaptive.Quantum.Proof.After.Plan
import Graupel.Adaptive.Quantum.Proof.Spare
/-! # After influenced keys: gate values that are drawn at the end of a corruption may come from a private oracle -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Falls.Wide (Setting Memory Store)
open Graupel.Falls.Wide.Steady (Cache eagerExtra answering)
open Graupel.Falls.Wide.Steady.Spare (tab fit shown law_right step_le agree val_le_fit keys_step val_mapped)
open Graupel.Falls.Signer (mean_swap upfront)
open Graupel.Proof.Up (beside)
open scoped ENNReal
namespace Spare
variable {τ α : Type} {E : Evaluator}

/-- A simulation by a host that reads a table drawn from w, where a step may read the rest of the run. -/
theorem val_le_mean {Q σ σ' W : Type} {R : Q → Type} (w : PMF W) {h : (x : Q) → σ → PMF (R x × σ)} {h' : W → (x : Q) → σ' → PMF (R x × σ')}
    {fin : α → σ → ℝ≥0∞} {fin' : W → α → σ' → ℝ≥0∞} (Pre : σ → σ' → Prop) (last : ∀ a s t K, Pre s t → fin a s ≤ fin' K a t)
    (step : ∀ x s t (k : R x → Prog Q R α), Pre s t →
      (∀ r s' t', Pre s' t' → val h fin (k r) s' ≤ avg w fun K => val (h' K) (fin' K) (k r) t') →
      (avg (h x s) fun r => val h fin (k r.1) r.2) ≤ avg w fun K => avg (h' K x t) fun r => val (h' K) (fin' K) (k r.1) r.2)
    (p : Prog Q R α) : ∀ s t, Pre s t → val h fin p s ≤ avg w fun K => val (h' K) (fin' K) p t := by
  induction p with
  | ret a => intro s t r; simp only [val_ret]; exact (avg_const w _).ge.trans (avg_le_avg fun K _ => last a s t _ r)
  | draw q k ih => intro s t r; simp only [val_draw]; rw [mean_swap]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih => intro s t r; simp only [val_ask]; exact step x s t k r ih

/-! ## The tables after the change -/
section
variable (g : (z : Wide.Cell) → z.Ans) (K : Picked) (H : (x : Sums.Call) → τ → PMF (x.Reply × τ))
/-- The table with the pads of picked pairs, and the gate values of these pairs. -/
def covering : (z : Wide.Cell) → z.Ans
  | .pad ((k, x), i, j) => (K (i, j)).elim (g (.pad ((k, x), i, j))) fun key => whole k (g (.prf key (.pad i j k x)))
  | z => g z
def values (e : Falls.Gate.Edge) : Option Key := (K e.1).map fun key => g (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))
theorem route_one (y : Sums.Call ⊕ Wide.Cell) (t) : lawWith (beside g H) (After.route K y) t = beside (covering g K) H y t := by
  rcases y with x | (_ | _ | ⟨⟨k, x⟩, i, j⟩ | _ | _)
  case inr.pad =>
    simp only [After.route, Up.beside, covering]
    cases K (i, j)
    exacts [lawWith_call .., (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
  all_goals exact lawWith_call ..
theorem law_left (p : Wide.Below α) (t) : lawWith (beside g H) (p.via (After.route K)) t = lawWith (beside (covering g K) H) p t := by
  rw [lawWith_via]; congr 1; funext y t; exact route_one g K H y t
theorem law_routed (c : Cache) (p : Wide.Steady.Lower α) (t) :
    lawWith (beside (tab c g) H) (p.via (route K)) t = lawWith (beside (tab (fit (values g K) c) (covering g K)) H) p t := by
  rw [lawWith_via]
  congr 1; funext y t
  rcases y with x | e | z
  · exact lawWith_call ..
  · simp only [route, Up.beside, tab, fit, values]
    cases K e.1
    exacts [lawWith_call .., (law_right g H c _ t).trans (lawWith_call ..)]
  · exact (law_right g H c _ t).trans (route_one g K H _ t)
theorem law_values (t) : lawWith (beside g H) (valuesBelow K) t = .pure (values g K, t) := law_everywhere fun e => by
  unfold values; cases K e.1
  exacts [rfl, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..))]
/-- Gates that are paired, with equal memories and equal states below. -/
def Paired (u : (Memory E × Store E × Cache) × τ) (v : (Memory E × Store E × List (Digest × Party)) × τ) (L : Gate.Values) : Prop :=
  ∃ (m : Memory E) (s : Store E) (c : Cache) (b : Falls.Gate.State) (sent : List (Digest × Party)) (w : τ),
    u = ((m, s, c), w) ∧ v = ((m, { s with gate := b }, sent), w) ∧ Falls.Gate.Paired (shown m) L sent c s.gate b
/-- The last stage, from such states. -/
theorem rest_le (P : Setting E) (fin : Wide.Output → τ → ℝ≥0∞) (p) {L} (u v w) (t : Paired (u, w) (v, w) L) :
    rest (beside g H) fin (Wide.Steady.serve P (Wide.imitating P) (eagerExtra P)) (fun a _ => pure a) p u w ≤
      avg (unif Cache) fun c => rest (beside (tab (fit L c) g) H) fin (answering P) (fun a _ => pure a) p v w := by
  have run := val_le_fit (unif Cache) (h := fun x (s : (Memory E × Store E × Cache) × τ) =>
      (lawWith (beside g H) (Wide.Steady.serve P (Wide.imitating P) (eagerExtra P) x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin := fun a s => val (beside g H) fin (pure a) s.2) (h' := fun c x (s : (Memory E × Store E × List (Digest × Party)) × τ) =>
      (lawWith (beside (tab c g) H) (answering P x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2))
    (fin' := fun c a s => val (beside (tab c g) H) fin (pure a) s.2) Paired fit (by
      rintro o _ _ L v ⟨m, s, c, b, sent, w, rfl, rfl, -⟩
      exact ((val_ret _ _ o w).trans (val_ret (beside (tab v g) H) fin o w).symm).le) (by
      rintro x _ _ L G G' ⟨m, s, c, b, sent, w, rfl, rfl, t⟩ next
      simp only [avg_map]
      exact step_le P g H t x w (fun r => G (r.1.1, r.1.2, r.2)) (fun v r => G' v (r.1.1, r.1.2, r.2))
        fun y m' s' b' sent' c' L' w' t' => next y _ _ L' ⟨m', s', c', b', sent', w', rfl, rfl, t'⟩) p (u, w) (v, w) L t
  unfold rest
  exact run
theorem before_message (P : Setting E) {x : Wide.Call E} (hx : ¬ x.isOra) (s) :
    before P (Wide.imitating P) (eagerExtra P) x s = beforeChange P (Wide.imitating P) x s ∧
      early P x s = right (beforeChange P (Wide.imitating P) x s) := by
  cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl hx
/-- Before the change no key is shown and the gate is not used. -/
theorem before_keeps (P : Setting E) (x : Wide.Call E) {m : Memory E} {s : Store E} (k : m.keys = fun _ => none) (e : s.gate = .start) :
    Leaves (fun r => r.2.1.keys = (fun _ => none) ∧ r.2.2.gate = .start) (before P (Wide.imitating P) (eagerExtra P) x (m, s)) := by
  cases x
  case ora => exact leaves_map _ fun _ => ⟨k, e⟩
  case mark i =>
    simp only [before, beforeChange, Wide.Code.serve]
    split_ifs
    exacts [fun _ => ⟨k, e⟩, ⟨k, e⟩]
  all_goals exact ⟨k, e⟩
/-- A request before the change. -/
theorem early_le (P : Setting E) (x : Wide.Call E) {m : Memory E} {s : Store E} (k : m.keys = fun _ => none) (e : s.gate = .start) (c : Cache) (w) :
    (simJudge (beside g H) (beside (tab c g) H)).J (w, w) (before P (Wide.imitating P) (eagerExtra P) x (m, s)) (early P x (m, s))
      fun a b w => a = b ∧ w.1 = w.2 := by
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    have t : Falls.Gate.Paired (shown m) (fun _ => none) [] 0 s.gate s.gate :=
      ⟨rfl, rfl, rfl, fun _ _ => rfl, fun z (u : (m.keys z.1).isSome) => by simp [k] at u, fun _ _ => rfl, by rw [e]; nofun⟩
    exact Judge.map _ ((agree P g H t c).oracle P m (fun _ _ _ _ r => r) _ 0 (w, w) rfl) fun _ _ _ u => ⟨by rw [u.1], u.2⟩
  intro F F' u
  rw [(before_message P hx _).1, (before_message P hx _).2, law_right]
  exact avg_le_avg fun a _ => u a a ⟨rfl, rfl⟩
end

/-! ## The whole run -/
theorem law_widen {Q D C Z μ : Type} {R : Q → Type} {V : Z → Type} (H : (x : (Q ⊕ D) ⊕ C) → μ → PMF (Staged R D C x × μ))
    (g : (z : Z) → V z) (p : Prog (Q ⊕ Z) (Two R V) α) (t) :
    lawWith (beside g H) (p.via widen) t = lawWith (beside g fun x => H (.inl (.inl x))) p t := by
  rw [lawWith_via]; congr 1; funext y t; rcases y with x | z <;> exact lawWith_call ..
section
variable {C μ β : Type} (H : (x : (Sums.Call ⊕ Change) ⊕ C) → μ → PMF (Staged Sums.Call.Reply Change C x × μ)) (g : (z : Wide.Cell) → z.Ans)
theorem early_step (P : Setting E) (x : Wide.Call E) {m : Memory E} {s : Store E} (k : m.keys = fun _ => none) (e : s.gate = .start) (w)
    (Φ : (x.Reply × Table × Memory E × Store E) × μ → ℝ≥0∞) (Φ' : Cache → (x.Reply × Table × Memory E × Store E) × μ → ℝ≥0∞)
    (next : ∀ y (m' : Memory E) (s' : Store E) w', m'.keys = (fun _ => none) → s'.gate = .start →
      Φ ((y, P.T, m', s'), w') ≤ avg (unif Cache) fun c => Φ' c ((y, P.T, m', s'), w')) :
    avg (lawWith (beside g H) (((fun r => (r.1, P.T, r.2)) <$> before P (Wide.imitating P) (eagerExtra P) x (m, s)).via widen) w) Φ ≤
      avg (unif Cache) fun c => avg (lawWith (beside (tab c g) H) (((fun r => (r.1, P.T, r.2)) <$> early P x (m, s)).via widen) w) (Φ' c) := by
  simp only [law_widen, lawWith_map, avg_map, comp_def]
  refine (avg_le_avg fun a q => next a.1.1 a.1.2.1 a.1.2.2 a.2 (lawWith_leaves (before_keeps P x k e) _ _ q).1
    (lawWith_leaves (before_keeps P x k e) _ _ q).2).trans ((mean_swap ..).trans_le (avg_le_avg fun c _ => ?_))
  refine early_le g _ _ x k e c w _ _ ?_
  rintro ⟨a, u⟩ ⟨a', u'⟩ ⟨q, q'⟩; cases q; cases q'; exact le_rfl
theorem law_sent {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (x) (f : Staged Sums.Call.Reply Change C x → β) (w) (Φ : β × μ → ℝ≥0∞) :
    avg (lawWith (beside g H) (f <$> call (Sum.inl x)) w) Φ = avg (H x w) fun r => Φ (f r.1, r.2) := by
  rw [lawWith_map, lawWith_call, avg_map]; rfl
theorem law_loaded (x K) (f : Gate.Values → β) (w) (Φ : β × μ → ℝ≥0∞) :
    avg (lawWith (beside g H) (call (Sum.inl x) >>= fun _ => f <$> (valuesBelow K).via widen) w) Φ =
      avg (H x w) fun r => Φ (f (values g K), r.2) := by
  simp only [lawWith_seq, lawWith_call, lawWith_map, law_widen, law_values, PMF.pure_map, Wide.Steady.Spare.avg_then, avg_pure]
  rfl
end
variable (S : Source) (F : Primitives E) (n N : ℕ) (M : Up.Fix (Wide.Public engine) (Staged Sums.Call.Reply Change S.Choice) Wide.Output)
  (g : (z : Wide.Cell) → z.Ans)
theorem left_after (p) (P : Setting E) (K : Picked) (s w) :
    val (M.under (eager S F n N) g).host (M.under (eager S F n N) g).fin p (.inr (true, (P, K), s), w) =
      rest (beside (covering g K) fun x => M.host (.inl (.inl x))) M.fin (Wide.Steady.serve P (Wide.imitating P) (eagerExtra P))
        (fun a _ => pure a) (drop p) s w := by
  refine (under_after M g p true _ w).trans ?_
  simp only [Common.via_map, if_true]
  refine (rest_kept _ _ (fun (k : Setting E × Picked) x s => ((Wide.Steady.serve k.1 (Wide.imitating k.1) (eagerExtra k.1) x s).via
    (After.route k.2)).via widen) (fun _ a _ => pure a) (P, K) _ s w).trans ?_
  unfold rest
  simp only [law_widen, law_left]
  rfl
theorem right_after (c : Cache) (p) (P : Setting E) (K : Picked) (s w) :
    val (M.under (imitate S F n N) (tab c g)).host (M.under (imitate S F n N) (tab c g)).fin p (.inr (true, (P, K), s), w) =
      rest (beside (tab (fit (values g K) c) (covering g K)) fun x => M.host (.inl (.inl x))) M.fin (answering P)
        (fun a _ => pure a) (drop p) s w := by
  refine (under_after M (tab c g) p true _ w).trans ?_
  simp only [Common.via_map]
  refine (rest_kept _ _ (fun (k : Setting E × Picked) x s => ((answering k.1 x s).via (route k.2)).via widen)
    (fun _ a _ => pure a) (P, K) _ s w).trans ?_
  unfold rest
  simp only [law_widen, law_routed]
  rfl
theorem before_le (p b T) {m : Memory E} {s : Store E} (k : m.keys = fun _ => none) (e : s.gate = .start) (w) :
    val (M.under (eager S F n N) g).host (M.under (eager S F n N) g).fin p (.inl (b, T, m, s), w) ≤ avg (unif Cache) fun c =>
      val (M.under (imitate S F n N) (tab c g)).host (M.under (imitate S F n N) (tab c g)).fin p (.inl (b, T, m, s), w) := by
  refine val_le_mean (unif Cache) (h := (M.under (eager S F n N) g).host) (h' := fun c => (M.under (imitate S F n N) (tab c g)).host)
    (fin' := fun c => (M.under (imitate S F n N) (tab c g)).fin)
    (fun u v => ∃ b T, ∃ (m : Memory E) (s : Store E), ∃ w, u = (.inl (b, T, m, s), w) ∧ v = (.inl (b, T, m, s), w) ∧
      m.keys = (fun _ => none) ∧ s.gate = .start) ?_ ?_ p _ _ ⟨b, T, m, s, w, rfl, rfl, k, e⟩
  · rintro o _ _ c ⟨b, T, m, s, w, rfl, rfl, -⟩; exact le_rfl
  rintro x _ _ f ⟨b, T, m, s, w, rfl, rfl, k, e⟩ ih
  refine (Up.avg_under ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c =>
    (Up.avg_under M (imitate S F n N) (tab c g) x _ w _).symm)))
  have same {r} := ih r _ _ ⟨b, T, m, s, w, rfl, rfl, k, e⟩
  rcases x with (x | d) | y
  · refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c => (val_mapped ..).symm)))
    exact early_step M.host g ⟨F, n, N, T⟩ x k e w _ _ fun y m' s' w' k' e' => ih y _ _ ⟨b, T, m', s', w', rfl, rfl, k', e'⟩
  · cases b
    · exact (val_ret ..).trans_le (same.trans_eq (congrArg _ (funext fun _ => Eq.symm (val_ret ..))))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c => (val_mapped ..).symm)))
    refine (law_loaded M.host g ..).trans_le (le_of_le_of_eq ?_
      ((congrArg _ (funext fun c => law_sent M.host (tab c g) ..)).trans (mean_swap ..).symm).symm)
    refine avg_le_avg fun r _ => (left_after ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c => (right_after ..).symm)))
    let K := picked d m.book.marked
    refine rest_le _ _ _ _ _ (L := values g K) _ _ _ ⟨_, _, _, s.gate, [], _, rfl, rfl,
      rfl, rfl, rfl, fun z u => ?_, fun z u => ?_, fun _ => id, by rw [e]; nofun⟩
    · rw [e]
      exact (congrArg (Option.map _) (Option.not_isSome_iff_eq_none.1 u)).symm
    · obtain ⟨key, q⟩ := Option.isSome_iff_exists.1 (show (K z.1).isSome from u)
      have v : values g K z = some ((values g K z).getD 0) := by simp only [values, q, Option.map_some, Option.getD_some]
      exact ⟨v, .inr ⟨by rw [e]; rfl, v⟩⟩
  · cases b
    swap; · exact (val_ret ..).trans_le (same.trans_eq (congrArg _ (funext fun _ => Eq.symm (val_ret ..))))
    refine (val_mapped ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c => (val_mapped ..).symm)))
    refine (law_sent M.host g ..).trans_le (le_of_le_of_eq ?_
      ((congrArg _ (funext fun c => law_sent M.host (tab c g) ..)).trans (mean_swap ..).symm).symm)
    exact avg_le_avg fun r _ => ih _ _ _ ⟨true, _, m, s, r.2, rfl, rfl, k, e⟩
theorem first_step {C μ : Type} (H : (x : (Sums.Call ⊕ Change) ⊕ C) → μ → PMF (Staged Sums.Call.Reply Change C x × μ)) (i w)
    (Φ : (Wide.Public engine × Table × Memory E × Store E) × μ → ℝ≥0∞) (Φ' : Cache → (Wide.Public engine × Table × Memory E × Store E) × μ → ℝ≥0∞)
    (next : ∀ y T (s : Store E) w', s.gate = .start → Φ ((y, T, .start, s), w') ≤ avg (unif Cache) fun c => Φ' c ((y, T, .start, s), w')) :
    avg (lawWith (beside g H) (((Wide.imitate F n N).first i).via widen) w) Φ ≤
      avg (unif Cache) fun c => avg (lawWith (beside (tab c g) H) ((right ((Wide.imitate F n N).first i)).via widen) w) (Φ' c) := by
  refine (congrArg (avg · Φ) (law_widen H g _ w)).trans_le (le_of_le_of_eq ?_ ((congrArg _ (funext fun c =>
    congrArg (avg · (Φ' c)) ((law_widen H (tab c g) _ w).trans (law_right g _ c _ w)))).trans (mean_swap ..).symm).symm)
  refine avg_le_avg fun r u => ?_
  obtain ⟨⟨y, T, m, s⟩, w'⟩ := r
  have start : Leaves (fun r : Wide.Public engine × Table × Memory E × Store E => r.2.2.1 = .start ∧ r.2.2.2.gate = .start)
      ((Wide.imitate F n N).first i) := fun _ _ _ => ⟨rfl, rfl⟩
  obtain ⟨rfl, e⟩ := lawWith_leaves start _ _ u
  exact next y T s w' e
theorem worth_le (B) : (M.under (eager S F n N) g).worth B ≤ avg (unif Cache) fun c => (M.under (imitate S F n N) (tab c g)).worth B := by
  refine (Up.first_under ..).trans_le (le_of_le_of_eq ?_ ((congrArg _ (funext fun c => Up.first_under M (imitate S F n N) (tab c g) _)).trans
    (mean_swap ..)).symm)
  refine avg_le_avg fun y _ => (val_mapped ..).trans_le (le_of_le_of_eq ?_ (congrArg _ (funext fun c => (val_mapped ..).symm)))
  exact first_step F n N g M.host _ _ _ _ fun i T s w e => before_le S F n N M g (B i) false T rfl e w
/-- The tables of the run with the private oracle on gate values. -/
def joined (g : (z : Wide.Steady.Spare.Rest) → z.Ans) (c : Cache) :
    (z : (Falls.Gate.Edge ⊕ Wide.Cell) ⊕ Sums.Cell) → Two (Two (fun _ => Key) Wide.Cell.Ans) Sums.Cell.Ans z
  | .inl z => tab c (fun z => g (.inl z)) z
  | .inr z => g (.inr z)
open Graupel.Falls.Wide.Steady.Spare (spot same) in
/-- From fixed tables to random oracles. -/
theorem lazy_le' {p : Prog Wide.Steady.Spare.Rest Wide.Steady.Spare.Rest.Ans Bool}
    {p' : Prog ((Falls.Gate.Edge ⊕ Wide.Cell) ⊕ Sums.Cell) (Two (Two (fun _ => Key) Wide.Cell.Ans) Sums.Cell.Ans) Bool}
    (h : ∀ g, fixed g p true ≤ avg (unif Cache) fun c => fixed (joined g c) p' true) :
    lazy (laws Wide.Cell.law Sums.Cell.law) p (fun _ => none) true ≤
      lazy (laws (laws (fun _ => unif Key) Wide.Cell.law) Sums.Cell.law) p' (fun _ => none) true := by
  let q (K : Cache) : Prog Wide.Steady.Spare.Rest Wide.Steady.Spare.Rest.Ans Bool :=
    (p'.via fun z => same z <$> call (spot z)).via (Signer.fill K)
  have a := Moment.tables.1 _ _ _ _ _ (laws (laws (fun _ => unif Key) Wide.Cell.law) Sums.Cell.law)
    (laws (laws Wide.Cell.law Sums.Cell.law) fun _ => unif Key) spot same p'
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _)
  have b := upfront (laws Wide.Cell.law Sums.Cell.law) (p'.via fun z => same z <$> call (spot z)) (fun _ => none) (fun _ => none)
    fun _ => rfl
  have c : lazy (laws (laws (fun _ => unif Key) Wide.Cell.law) Sums.Cell.law) p' (fun _ => none) =
      lazy (laws Wide.Cell.law Sums.Cell.law) (sample (unif Cache) >>= q) fun _ => none := by
    refine a.symm.trans (b.trans ?_)
    simp only [Option.getD_none, lazy_sample]
    congr!
  refine le_of_le_of_eq ?_ (congrArg (· true) c.symm)
  refine (Signer.lazy_add (d := 0) (laws Wide.Cell.law Sums.Cell.law) fun g => ?_).trans_eq (add_zero _)
  refine le_add_right ((h g).trans_eq ?_)
  refine Eq.trans (congrArg _ (funext fun K => ?_)) (bind_true ..).symm
  show fixed (joined g K) p' true = fixed g (q K) true
  rw [show q K = _ from Common.via_via ..]
  exact congrArg (fun d : PMF Bool => d true) (Wide.Wait.fixed_route (by rintro ((_ | _) | _) <;> rfl) _).symm
theorem worth_play {I Q : Type} {R : Q → Type} (Γ : Game I R α) (g) (A) : (Γ.fix g).worth A = fixed g (Game.play Γ A) true := Up.worth_on ..
variable (rel : Bool) (B : Asker S E) (t : (z : Wide.Steady.Spare.Rest) → z.Ans)
theorem play_left : fixed t (Game.play ((eager S F n N).comp (sums S E n rel)) B) true =
    (((sums S E n rel).fix fun z => t (.inr z)).under (eager S F n N) fun z => t (.inl z)).worth B :=
  (worth_play ((eager S F n N).comp (sums S E n rel)) t B).symm.trans (congrArg (·.worth B) (Up.fix_comp (eager S F n N) (sums S E n rel) t))
theorem play_right (c : Cache) : fixed (joined t c) (Game.play ((imitate S F n N).comp (sums S E n rel)) B) true =
    (((sums S E n rel).fix fun z => t (.inr z)).under (imitate S F n N) (tab c fun z => t (.inl z))).worth B :=
  (worth_play ((imitate S F n N).comp (sums S E n rel)) (joined t c) B).symm.trans
    (congrArg (·.worth B) (Up.fix_comp (imitate S F n N) (sums S E n rel) (joined t c)))
end Spare
theorem spares : Spares := fun S E F n N rel B _ _ _ => by
  beta_reduce
  rw [← chance_comp, ← chance_comp, chance_eq, chance_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Spare.lazy_le' fun g => ?_)
  simp only [Spare.play_left, Spare.play_right]
  exact Spare.worth_le S F n N ((sums S E n rel).fix fun z => g (.inr z)) (fun z => g (.inl z)) B
end Graupel.Adaptive.After.Steady
