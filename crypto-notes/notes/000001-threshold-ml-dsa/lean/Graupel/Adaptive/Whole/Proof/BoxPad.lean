import Graupel.Adaptive.Whole.Proof.BoxPadLift
import Graupel.Proof.UpTool
/-! # Pairwise pads show nothing but a sum of 0 -/
noncomputable section
namespace Graupel.Falls.Pad
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Proof.Up
open scoped ENNReal
variable {S : Setup} (g : Cell S → S.G) {s : State S} {x : S.X} {K K' : Written S → ℝ≥0∞}

abbrev State.H (s : State S) (x : S.X) : Finset Party := s.book.honest S.set x
abbrev State.w (s : State S) (x : S.X) : Mat S → ℝ≥0∞ := weight (s.H x) (s.book.sent x) (s.inner x)
def State.worth (s : State S) (K : Written S → ℝ≥0∞) : ℝ≥0∞ := lift s.H s.w s.book.seen K s.edge
/-- The part of the mean that does not read the input x. -/
def State.rest (s : State S) (x : S.X) (K : Written S → ℝ≥0∞) : Written S → ℝ≥0∞ := lift s.H s.w (s.book.seen.erase x) K
structure Good (b : Book S.X) : Prop where
  (named : Named b.seen) (unsent : ∀ x ∉ b.seen, b.sent x = ∅) (out : ∀ x, b.out x ⊆ b.marked ∧ b.out x ⊆ S.set x)
theorem front (h : Named s.book.seen) (m : x ∈ s.book.seen) :
    s.worth K = mean (unif (Mat S)) fun E => s.w x E * s.rest x K (glue (S.name x) (s.H x) E s.edge) :=
  lift_perm (List.perm_cons_erase m) h _
theorem rest_congr {s' : State S} (h : Named s.book.seen) (m : x ∈ s.book.seen) (e : s'.book.seen = s.book.seen)
    (same : ∀ y ≠ x, s'.book.out y = s.book.out y ∧ s'.book.sent y = s.book.sent y ∧ s'.inner y = s.inner y) :
    s'.rest x K = s.rest x K := funext fun W => by
  unfold State.rest; rw [e]
  refine lift_congr (fun y u => ?_) W
  obtain ⟨a, b, c⟩ := same y fun v => h.erase m y u (v ▸ rfl)
  simp only [State.H, State.w, Book.honest, a, b, c, and_self]
theorem rest_le (h : Named s.book.seen) (m : x ∈ s.book.seen) {W}
    (le : ∀ W', (∀ z : Cell S, z.1 = S.name x → W' z = W z) → K W' ≤ K' W') : s.rest x K W ≤ s.rest x K' W :=
  lift_le fun W' u => le W' fun z e => u z fun y v c => h.erase m y v (c.1.symm.trans e)

/-- The state once the input x is in use. -/
abbrev State.touch (s : State S) (x : S.X) : State S := { s with book := s.book.touch S.name S.set x }
theorem Good.touch {b : Book S.X} (h : Good b) (ok : ¬ (b.touch S.name S.set x).bad) : Good (b.touch S.name S.set x) := by
  unfold Book.touch at ok ⊢
  split_ifs at ok ⊢ with m; · exact h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_exists, not_and] at ok
  refine ⟨List.pairwise_cons.2 ⟨fun y u e => ok.2 y u e.symm, h.named⟩, fun y u => h.unsent y fun v => u (by simp [v]), fun y => ?_⟩
  by_cases c : y = x
  · subst c; simp only [update_self]; exact ⟨inter_subset_left, inter_subset_right⟩
  · simp only [update_of_ne c]; exact h.out y
theorem touch_seen (b : Book S.X) (x) : x ∈ (b.touch S.name S.set x).seen := (step_grows (.pad x 0) b).2.2 x rfl
theorem worth_touch (h : Good s.book) (ok : ¬ (s.touch x).book.bad) (ne : ((s.touch x).H x).Nonempty) :
    s.worth (fun W => mean (fresh (.all x) s.book W) K) = (s.touch x).worth K := by
  have h' := h.touch ok
  by_cases m : x ∈ s.book.seen
  · simp only [fresh, Call.input, Option.elim, if_pos m, mean_pure, State.touch, Book.touch]
  have e : (s.touch x).book.seen = x :: s.book.seen := by simp only [Book.touch, if_neg m]
  have n : ∀ y ∈ s.book.seen, S.name y ≠ S.name x := fun y u => ((List.pairwise_cons.1 (e ▸ h'.named)).1 y u).symm
  have w : (s.touch x).w x = fun _ => 1 := funext fun E => by
    rw [State.w, show (s.touch x).book.sent x = ∅ by simp only [Book.touch, if_neg m, h.unsent x m], weight_empty ne]
  rw [State.worth, State.worth, e, lift, w]
  simp only [fresh, Call.input, Option.elim, if_neg m, mean_map, lift_mean, one_mul]
  refine congrArg _ (funext fun E => (lift_glue _ _ _ n).trans (lift_congr (fun y u => ?_) _))
  have : y ≠ x := fun c => m (c ▸ u)
  simp only [State.H, State.w, Book.honest, Book.touch, if_neg m, update_of_ne this, and_self]

theorem eval_toward (s : State S) (n P j) : Hop.eval g (among (s.read call) n P j) = total (above g s.edge) n P j :=
  (eval_among ..).trans (congrArg (total · n P j) (funext (eval_reads g s.edge)))
theorem fixed_toward (s : State S) (n P j) : fixed g (among (s.read call) n P j) = .pure (total (above g s.edge) n P j) := by
  rw [fixed_eval g (draw_among (s.read call) _ _ _ (draw_reads s.edge)), eval_toward]
theorem fixed_sample {β : Type} (p : PMF β) : fixed g (sample p) = p := PMF.bind_pure p
theorem total_call (G : Cell S → S.G) (n P j) : Hop.eval G (among call n P j) = total G n P j := eval_among ..

/-- One call: Φ is the value of the rest of the real run, and Ψ that of the ideal one. -/
theorem step_le (c : Call S) (h : Good s.book) (ok : ¬ (c.step S s.book).bad) (Φ : c.Reply → Written S → ℝ≥0∞)
    (Ψ : c.Reply × State S → ℝ≥0∞) (ih : ∀ r s', s'.book = c.step S s.book → Good s'.book → s'.worth (Φ r) ≤ Ψ (r, s')) :
    s.worth (fun W => mean (fresh c s.book W) fun W' => Φ (Hop.eval (above g W') (answer c s.book)) W') ≤
      mean (fixed g (idealHost S call c s)) Ψ := by
  cases c with
  | mark i =>
    simp only [fresh, Call.input, Option.elim, mean_pure]
    exact (ih () { s with book := s.book.mark i } rfl ⟨h.named, h.unsent, fun y =>
      ⟨(h.out y).1.trans (subset_insert ..), (h.out y).2⟩⟩).trans_eq (mean_pure ..).symm
  | edge n i k =>
    simp only [fresh, Call.input, Option.elim, mean_pure, idealHost, fixed_map, mean_map]
    rw [show fixed g (s.read call (n, i, k)) = .pure (above g s.edge (n, i, k)) from
      (fixed_eval g (draw_reads s.edge _)).trans (congrArg _ (eval_reads ..)), mean_pure]
    refine le_trans (lift_le fun W' u => le_of_eq ?_) (le_of_eq_of_le (by rfl) (ih _ _ (by rfl) ⟨h.named, h.unsent, h.out⟩))
    simp only [Call.step, Book.edge, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at ok
    show Φ (above g W' (n, i, k)) W' = _
    rw [above, u _ fun y m ⟨a, b, c, d⟩ => d.ne (ok.2.2 y m a.symm b c)]; rfl
  | pad x j =>
    simp only [Call.step, Book.send, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at ok
    obtain ⟨ok, js, jm, jn, -⟩ := ok
    have h' := h.touch ok; have m := touch_seen s.book x
    have hj : j ∈ (s.touch x).H x := mem_sdiff.2 ⟨js, fun c => jm ((h'.out x).1 c)⟩
    refine (worth_touch h ok ⟨j, hj⟩).trans_le ?_
    let t := total (above g s.edge) (S.name x) (insert j ((s.touch x).book.out x)) j
    let s' (y : S.G) : State S := { s with book := (Call.pad x j).step S s.book, inner := update s.inner x (update (s.inner x) j y) }
    let rest (y) (E) := (s.touch x).rest x (Φ (y + t)) (glue (S.name x) ((s.touch x).H x) E s.edge)
    have next (y) : mean (unif (Mat S)) (fun E => weight ((s.touch x).H x) (insert j ((s.touch x).book.sent x))
        (update (s.inner x) j y) E * rest y E) ≤ Ψ (y + t, s' y) := by
      refine le_trans (le_of_eq ?_) (ih _ (s' y) rfl ⟨h'.named, fun z u => ?_, h'.out⟩)
      · rw [front (s := s' y) h'.named m, rest_congr (s := s.touch x) (s' := s' y) h'.named m rfl fun z u => by
          simp only [s', Call.step, Book.send, update_of_ne u, and_self]]
        simp only [s', State.w, Call.step, Book.send, update_self]; rfl
      · simp only [s', Call.step, Book.send] at u ⊢
        rw [update_of_ne fun (c : z = x) => u (c ▸ m)]; exact h'.unsent z u
    have now : (s.touch x).worth (fun W' => Φ (Hop.eval (above g W') (answer (.pad x j) s.book)) W') ≤
        mean (unif (Mat S)) fun E => (s.touch x).w x E * rest (ins E ((s.touch x).H x) j) E := by
      rw [front h'.named m]
      refine mean_mono _ fun E _ => mul_le_mul_right (rest_le h'.named m fun W' u => le_of_eq ?_) _
      rw [answer, total_call, total_split g (h'.out x).2 hj u]; rfl
    refine now.trans ?_
    simp only [idealHost]
    split_ifs with l
    · simp only [fixed_bind, fixed_pure, fixed_map, fixed_toward, mean_bind, mean_pure, mean_map]
      exact (mean_mono _ fun E _ => weight_last hj jn l (rest · E)).trans (next _)
    · simp only [fixed_bind, fixed_sample, fixed_map, fixed_toward, mean_bind, mean_pure, mean_map]
      refine le_trans (le_of_eq ?_) (mean_mono _ fun y _ => next y)
      rw [mean_comm]
      exact congrArg _ (funext fun E => weight_next hj jn l (rest · E))
  | all x =>
    simp only [Call.step, Book.all, Bool.or_eq_true, decide_eq_true_eq, not_or] at ok
    obtain ⟨ok, new, ne⟩ := ok
    have ne := nonempty_iff_ne_empty.2 ne
    have h' := h.touch ok; have m := touch_seen s.book x
    refine (worth_touch h ok ne).trans_le ?_
    obtain ⟨j, e⟩ := min_of_nonempty ne
    have hj := mem_of_min e
    let P := (s.touch x).H x
    let t (k) := total (above g s.edge) (S.name x) (insert k ((s.touch x).book.out x)) k
    let rest (y : Party → S.G) (E) := (s.touch x).rest x (Φ fun k => if k ∈ P then y k + (if k ∈ P then t k else 0) else 0)
      (glue (S.name x) P E s.edge)
    have now : (s.touch x).worth (fun W' => Φ (Hop.eval (above g W') (answer (.all x) s.book)) W') ≤
        mean (unif (Mat S)) fun E => rest (ins E P) E := by
      rw [front h'.named m]
      refine mean_mono _ fun E _ => ?_
      rw [State.w, show (s.touch x).book.sent x = ∅ by simp only [Book.touch, if_neg new, h.unsent x new], weight_empty ne, one_mul]
      refine rest_le h'.named m fun W' u => le_of_eq (congrArg (Φ · W') (funext fun k => ?_))
      simp only [answer, eval_each]
      split_ifs with c
      · rw [total_call, total_split g (h'.out x).2 c u]; rfl
      · rfl
    refine now.trans ?_
    have tw : fixed g (each 128 fun k => if k ∈ P then among (s.read call) (S.name x) (insert k ((s.touch x).book.out x)) k else pure 0) =
        .pure fun k => if k ∈ P then t k else 0 := by
      rw [fixed_eval g (noDraw_each fun k => by split_ifs; exacts [draw_among (s.read call) _ _ _ (draw_reads s.edge), trivial]), eval_each]
      simp only [apply_ite (Hop.eval g), eval_toward, eval_pure, t]
    simp only [idealHost, fixed_bind, fixed_sample, mean_bind]
    simp only [P, State.H] at tw
    simp only [tw, mean_pure, fixed_pure, e, show (↑j : WithTop Party).getD 0 = j from rfl]
    refine (mean_mono _ fun E _ => weight_all (E := E) hj (rest · E) fun y y' u => ?_).trans ?_
    · refine congrArg (fun r => (s.touch x).rest x (Φ r) _) (funext fun k => ?_)
      split_ifs with c; exacts [by rw [u k c], rfl]
    rw [mean_comm]
    let s' (y : Party → S.G) : State S := { s with book := (Call.all x).step S s.book, inner := update s.inner x y }
    refine mean_mono _ fun u _ => le_trans (le_of_eq ?_) (ih _ (s' _) rfl ⟨h'.named, fun z v => ?_, h'.out⟩)
    · rw [front (s := s' _) h'.named m, rest_congr (s := s.touch x) (s' := s' _) h'.named m rfl fun z u => by
        simp only [s', Call.step, Book.all, update_of_ne u, and_self]]
      simp only [s', State.w, Call.step, Book.all, update_self]; rfl
    · simp only [s', Call.step, Book.all] at v ⊢
      rw [update_of_ne fun (c : z = x) => v (c ▸ m)]; exact h'.unsent z v
  | drop x i =>
    simp only [Call.step, Book.drop, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at ok
    obtain ⟨-, m, im, hi, ne⟩ := ok
    obtain ⟨j, e⟩ := min_of_nonempty ne
    have hj := mem_of_min e
    let P := (s.H x).erase i
    let s' (e : Party → S.G) : State S :=
      { book := s.book.drop S.set x i
        edge := fun z => if z.1 = S.name x ∧ z.2.1 = i ∧ z.2.2 ∈ P ∧ i < z.2.2 then some (e z.2.2)
          else if z.1 = S.name x ∧ z.2.2 = i ∧ z.2.1 ∈ P ∧ z.2.1 < i then some (e z.2.1) else s.edge z
        inner := update s.inner x fun k => s.inner x k + signed i k (e k) }
    have hP (e) : (s' e).H x = P := by
      simp only [s', P, State.H, Book.honest, Book.drop, update_self, sdiff_insert]
    have next (e) : mean (unif (Mat S)) (fun E => weight P (s.book.sent x) (fun k => s.inner x k + signed i k (e k)) E *
        s.rest x (Φ ()) (glue (S.name x) (s.H x) (merge i P e E) s.edge)) ≤ Ψ ((), s' e) := by
      refine le_trans (le_of_eq ?_) (ih _ (s' e) rfl ⟨h.named, h.unsent, fun y => ?_⟩)
      · rw [front (s := s' e) h.named m, rest_congr (s := s) (s' := s' e) h.named m rfl fun z u => by
          simp only [s', Book.drop, update_of_ne u, and_self]]
        refine congrArg _ (funext fun E => congrArg₂ _ ?_ (congrArg _ (funext fun ⟨n, a, b⟩ => ?_)))
        · rw [State.w, hP]; simp only [s', update_self]; rfl
        · rw [hP]
          simp only [glue, Inside, merge, s', P, mem_erase]
          by_cases c : n = S.name x
          swap; · simp [c]
          by_cases c1 : a = i
          · subst c1
            by_cases l : a < b
            · by_cases d : b ∈ s.H x <;> simp [c, l, hi, l.ne', d]
            · by_cases d : b = a <;> simp [c, l, d]
          by_cases c2 : b = i
          · subst c2; by_cases l : a < b <;> by_cases d : a ∈ s.H x <;> simp [c, c1, l, hi, d]
          · simp [c, c1, c2]
      · by_cases c : y = x
        · subst c; simp only [s', Book.drop, update_self]
          exact ⟨insert_subset im (h.out y).1, insert_subset (mem_sdiff.1 hi).1 (h.out y).2⟩
        · simp only [s', Book.drop, update_of_ne c]; exact h.out y
    simp only [fresh, Call.input, Option.elim, mean_pure]
    have law : mean (fixed g (idealHost S call (.drop x i) s)) Ψ = mean (if i ∈ s.book.sent x then .pure (s.inner x i)
        else if P ⊆ s.book.sent x then .pure (-∑ k ∈ P, s.inner x k) else unif S.G) fun u => mean (unif (Party → S.G)) fun e =>
          Ψ ((), s' (update e j (signed i j (u - ∑ k ∈ P.erase j, signed i k (e k))))) := by
      simp only [idealHost, e, show (↑j : WithTop Party).getD 0 = j from rfl, Book.Last, P, State.H]
      split_ifs <;> simp only [fixed_bind, fixed_map, fixed_sample, mean_bind, mean_map, fixed_pure, mean_pure] <;> rfl
    rw [law, front h.named m, mean_merge (notMem_erase i (s.H x))]
    refine le_trans ?_ (mean_mono _ fun u _ => (solve hj u fun e => Ψ ((), s' e)).ge)
    refine le_trans ?_ (mean_comm ..).le
    refine mean_mono _ fun e _ => le_trans ?_ (mean_mono _ fun u _ => mul_le_mul_right (next e) _)
    simp only [← mean_mul]
    refine le_trans (mean_mono _ fun E _ => ?_) (mean_comm ..).le
    simp only [← mul_assoc, mean_mul_const]
    exact mul_le_mul_left ((weight_drop hi ne e).trans_eq (mean_mul_const ..)) _

abbrev verdict {σ : Type} (bad : σ → Bool) (a : Bool) (s : σ) : ℝ≥0∞ :=
  fixed g (pure (a && @decide (¬ bad s) (propDecidable _)) : Prog (Cell S) (fun _ => S.G) Bool) true
theorem run_le (p : Prog (Call S) (Call.Reply S) Bool) : ∀ s : State S, Good s.book →
    s.worth (fun W => val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1.bad)) p (s.book, W)) ≤
      val (fun x t => fixed g (idealHost S call x t)) (verdict g (·.book.bad)) p s := by
  have law (c : Call S) (b W) : fixed g (drawnHost c (b, W)) =
      (fresh c b W).map fun W' => (Hop.eval (above g W') (answer c b), c.step S b, W') := by
    refine congrArg _ (funext fun W' => ?_)
    rw [fixed_map, fixed_eval g (noDraw_via (draw_answer c b) (draw_reads W')), eval_via, PMF.pure_map, funext (eval_reads g W')]
    rfl
  induction p with
  | ret a =>
    intro s _
    simp only [val_ret]
    exact le_of_eq_of_le (by rfl) (lift_const _ _ fun y _ => weight_le ..)
  | draw d k ih =>
    intro s h
    simp only [val_draw]
    exact (lift_mean ..).trans_le (mean_mono _ fun a _ => ih a s h)
  | ask c k ih =>
    intro s h
    have ask (W) : val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1.bad)) (.ask c k) (s.book, W) =
        mean (fresh c s.book W) fun W' => val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1.bad))
          (k (Hop.eval (above g W') (answer c s.book))) (c.step S s.book, W') := by
      rw [val_ask, law, avg_eq_mean, mean_map]
    rw [funext ask, val_ask]
    by_cases ok : (c.step S s.book).bad
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← lift_zero (H := s.H) (w := s.w) s.book.seen s.edge]
      refine congrArg s.worth (funext fun W => (mean_congr _ fun W' _ => ?_).trans (mean_const ..))
      refine val_lost (·.1.bad) (fun y t d r m => ?_) (fun a t d => by simp [verdict, d, fixed_pure]) _ _ ok
      rw [law y t.1 t.2, PMF.mem_support_map_iff] at m
      obtain ⟨_, -, rfl⟩ := m
      exact step_bad y d
    exact step_le g c h ok (fun r W => val _ _ (k r) (c.step S s.book, W)) _ fun r s' e h' => e ▸ ih r s' h'
theorem uniform : Uniform := fun S B => by
  refine (real_le_drawn B).trans ?_
  rw [drawn, ideal, Hop.box, Hop.box, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + lazy (V := fun _ : Cell S => S.G) (fun _ => unif S.G) (pure false) (fun _ => none) true + 0) :
      a ≤ b := by simpa [lazy_pure] using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  rw [one_mul, add_zero]
  refine le_add_right ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_pure, fixed_pure, avg_pure, avg_pure]
  refine (fixed_run g drawnHost (fun b s => pure (b && @decide (¬ s.1.bad) (propDecidable _))) (B ()) _).trans_le (le_of_le_of_eq ?_
    (fixed_run g (idealHost S call) (fun b s => pure (b && @decide (¬ s.book.bad) (propDecidable _))) (B ()) _).symm)
  exact run_le g (B ()) ⟨.start, fun _ => none, 0⟩ ⟨.nil, fun _ _ => rfl, fun _ => ⟨empty_subset _, empty_subset _⟩⟩
end Graupel.Falls.Pad
