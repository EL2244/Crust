import Graupel.Adaptive.Whole.Proof.HopTools
import Graupel.Moves.Proof.PadEarly
/-! # Pairwise pads show nothing but a sum of 0, in each committee -/
noncomputable section
namespace Graupel.Reshare.Moves.Pads
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Pad Graupel.Proof Graupel.Proof.Up
open scoped ENNReal
variable {S : Setup} {C : Type}

/-! ## Means over the open pads of one committee -/
section
variable {H H' : S.X → Finset Party} {w w' : S.X → Mat S → ℝ≥0∞}
theorem lift_mul (a : ℝ≥0∞) (K : Written S → ℝ≥0∞) : ∀ (l : List S.X) V, lift H w l (fun V => a * K V) V = a * lift H w l K V
  | [], _ => rfl
  | x :: l, V => by simp only [lift, lift_mul a K l, ← mean_mul, mul_left_comm a]
theorem lift_comm (F : Written S → Written S → ℝ≥0∞) (l' : List S.X) (V') : ∀ (l : List S.X) V,
    lift H w l (fun U => lift H' w' l' (F U) V') V = lift H' w' l' (fun U' => lift H w l (F · U') V) V'
  | [], _ => rfl
  | x :: l, V => by simp only [lift, lift_comm F l' V' l, lift_mean, lift_mul]
theorem lift_update {K : Written S → ℝ≥0∞} {z : Pad.Cell S} (v) : ∀ {l : List S.X} (V), (∀ y ∈ l, ¬ Inside (S.name y) (H y) z) →
    lift H w l (fun V => K (update V z v)) V = lift H w l K (update V z v)
  | [], _, _ => rfl
  | x :: l, V, h => by
    have e (E) : update (glue (S.name x) (H x) E V) z v = glue (S.name x) (H x) E (update V z v) := funext fun y => by
      by_cases d : y = z
      · subst d; rw [update_self, glue, if_neg (h x (by simp)), update_self]
      · rw [update_of_ne d, glue, glue, update_of_ne d]
    simp only [lift, lift_update v (l := l) _ fun y m => h y (by simp [m]), e]
end

/-! ## Means over the open pads of a list of committees -/
def nest (s : C → Pad.State S) : List C → (Sheet S C → ℝ≥0∞) → Sheet S C → ℝ≥0∞
  | [], K, W => K W
  | c :: l, K, W => (s c).worth fun V => nest s l K (put W c V)
variable {s s' : C → Pad.State S} {K : Sheet S C → ℝ≥0∞} {c : C}
theorem nest_congr : ∀ {l : List C}, (∀ d ∈ l, s d = s' d) → ∀ W, nest s l K W = nest s' l K W
  | [], _, _ => rfl
  | d :: l, h, W => by simp only [nest, h d (by simp), nest_congr (l := l) fun y m => h y (by simp [m])]
theorem nest_mean {β : Type} (q : PMF β) (K : β → Sheet S C → ℝ≥0∞) : ∀ (l : List C) W,
    nest s l (fun W => mean q fun a => K a W) W = mean q fun a => nest s l (K a) W
  | [], _ => rfl
  | d :: l, W => by simp only [nest, nest_mean q K l]; exact lift_mean ..
theorem nest_const (a : ℝ≥0∞) : ∀ (l : List C) W, nest s l (fun _ => a) W ≤ a
  | [], _ => le_rfl
  | _ :: l, _ => (lift_le fun _ _ => nest_const a l _).trans (lift_const _ _ fun _ _ => weight_le ..)
theorem nest_perm {l l' : List C} (p : l.Perm l') (h : l.Nodup) : ∀ W, nest s l K W = nest s l' K W := by
  induction p with
  | nil => exact fun _ => rfl
  | cons x _ ih => intro W; simp only [nest, ih (List.nodup_cons.1 h).2]
  | swap x y l =>
    intro W
    have n : y ≠ x := fun e => (List.nodup_cons.1 h).1 (by simp [e])
    simp only [nest, put_comm W n]
    exact lift_comm ..
  | trans p _ ih ih' => exact fun W => (ih h W).trans (ih' (p.nodup_iff.1 h) W)
theorem nest_row (F : Written S → Sheet S C → ℝ≥0∞) : ∀ {l : List C} (W), c ∉ l →
    nest s l (fun W => F (row W c) W) W = nest s l (F (row W c)) W
  | [], _, _ => rfl
  | d :: l, W, h => by
    have n : c ≠ d := fun e => h (by simp [e])
    simp only [nest, nest_row F (l := l) _ fun m => h (by simp [m]), row_ne W n]
theorem nest_put (V) : ∀ {l : List C} (W), c ∉ l → nest s l (fun W => K (put W c V)) W = nest s l K (put W c V)
  | [], _, _ => rfl
  | d :: l, W, h => by
    have n : d ≠ c := fun e => h (by simp [e])
    simp only [nest, nest_put V (l := l) _ fun m => h (by simp [m]), put_comm W n]
theorem nest_step (q : Written S → PMF (Written S)) (K : Written S → Sheet S C → ℝ≥0∞) {l : List C} (h : c ∉ l) (W V) :
    nest s l (fun W => mean (q (row W c)) fun U => K U (put W c U)) (put W c V) = mean (q V) fun U => nest s l (K U) (put W c U) := by
  rw [nest_row (fun V W => mean (q V) fun U => K U (put W c U)) _ h, nest_mean, row_put]
  exact congrArg _ (funext fun U => by rw [nest_put _ _ h, put_put])
theorem nest_start : ∀ l : List C, nest (fun _ => ⟨.start, fun _ => none, 0⟩) l K (fun _ => none) = K fun _ => none
  | [] => rfl
  | d :: l => (congrArg _ (put_row _ d)).trans (nest_start l)

/-! ## The run -/
variable [Fintype C] (g : C × Pad.Cell S → S.G)
/-- The state of one committee. -/
abbrev part (s : Ideal S C) (c : C) : Pad.State S := ⟨s.1 c, row s.2.1 c, s.2.2 c⟩
abbrev others (c : C) : List C := univ.toList.erase c
theorem not_others (c : C) : c ∉ others c := (nodup_toList _).not_mem_erase
theorem nest_front (c : C) (W) : nest s univ.toList K W = (s c).worth fun V => nest s (others c) K (put W c V) :=
  nest_perm (List.perm_cons_erase (by simp)) (nodup_toList _) W
/-- The mean after committee c has moved to the state t. -/
theorem nest_moved (s : Ideal S C) (c : C) (t : Pad.State S) (W) :
    nest (part (update s.1 c t.book, put s.2.1 c t.edge, update s.2.2 c t.inner)) univ.toList K W =
      t.worth fun V => nest (part s) (others c) K (put W c V) := by
  rw [nest_front c]
  refine congrArg₂ Pad.State.worth (by simp only [part, update_self, row_put]) (funext fun V => nest_congr (fun d m => ?_) _)
  have n : d ≠ c := fun e => not_others c (e ▸ m)
  simp only [part, update_of_ne n, row_ne _ n]
omit [Fintype C] in
theorem put_update (W : Sheet S C) (c z v) : update W (c, z) v = put W c (update (row W c) z v) := funext fun ⟨d, y⟩ => by
  by_cases e : d = c
  · subst e
    by_cases u : y = z
    · subst u; simp only [put, update_self, if_true]
    · rw [update_of_ne (by simpa using u)]; simp only [put, update_of_ne u, if_true]
  · rw [update_of_ne (by simp [e])]; exact (if_neg e).symm
abbrev verdict {σ : Type} (book : σ → C → Book S.X) (a : Bool) (s : σ) : ℝ≥0∞ :=
  fixed g (pure (a && @decide (∀ c, ¬ (book s c).bad) (propDecidable _)) : Prog (C × Pad.Cell S) (fun _ => S.G) Bool) true
theorem run_le (W₀ : Sheet S C) (p : Prog (Call S C) (Call.Reply S C) Bool) : ∀ s : Ideal S C, (∀ c, Good (s.1 c)) →
    nest (part s) univ.toList (fun W => val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1)) p (s.1, W)) W₀ ≤
      val (fun x t => fixed g (idealHost S cells x t)) (verdict g (·.1)) p s := by
  have law (c : C) (x : Pad.Call S) (b W) : fixed g (drawnHost (.run c x) (b, W)) = (Pad.fresh x (b c) (row W c)).map fun V =>
      (Hop.eval (above (fun z => g (c, z)) V) (Pad.answer x (b c)), (Call.run c x).step b, put W c V) := by
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun V => ?_))
    have e (z) : Hop.eval g (Pad.reads (put W c V) (c, z)) = above (fun z => g (c, z)) V z := by
      simp only [Pad.reads, above, put, if_true]; cases V z <;> rfl
    have n (z) : NoDraw (Pad.reads (put W c V) z) := by
      unfold Pad.reads; cases put W c V z; exacts [noDraw_call _, trivial]
    show fixed g (realHost S cells (.run c x) (b, put W c V)) = _
    rw [real_run, fixed_map, fixed_eval g (noDraw_via (draw_answer x _) fun z => n _), eval_via, PMF.pure_map, funext e]
    rfl
  induction p with
  | ret a => intro s _; simp only [val_ret]; exact nest_const (verdict g (fun x => x.1) a s) ..
  | draw d k ih =>
    intro s h
    simp only [val_draw]
    exact (nest_mean ..).trans_le (mean_mono _ fun a _ => ih a s h)
  | ask x k ih =>
    intro s h
    have leaves (y : Call S C) (t) : ∀ r ∈ (fixed g (drawnHost y t)).support, r.2.1 = y.step t.1 := fun r m => by
      cases y with
      | run c y => rw [law c y t.1 t.2, PMF.mem_support_map_iff] at m; obtain ⟨_, -, rfl⟩ := m; rfl
      | give c z v =>
        obtain rfl := (PMF.mem_support_pure_iff ..).1 ((PMF.pure_bind ..).subst (motive := (r ∈ ·.support)) m); rfl
    by_cases ok : ∀ c, ¬ (x.step s.1 c).bad
    swap
    · refine le_trans (le_of_eq (congrArg (nest _ _ · _) (funext fun W => ?_))) ((nest_const 0 ..).trans zero_le)
      rw [val_ask]
      refine (mean_congr _ fun r m => ?_).trans (mean_const ..)
      exact val_lost (fun t => ¬ ∀ c, ¬ (t.1 c).bad) (fun y t d r m => leaves y t r m ▸ step_bad y d)
        (fun a t d => by rw [verdict, @decide_eq_false _ (propDecidable _) d, Bool.and_false, fixed_pure]; simp) _ _ (leaves x _ r m ▸ ok)
    have ok' : ¬ (x.own.step S (s.1 x.place)).bad := by simpa only [Call.step, update_self] using ok x.place
    let Φ (r) (W : Sheet S C) := val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1)) (k r) (x.step s.1, W)
    let Ψ (r : x.Reply × Pad.State S) := val (fun x t => fixed g (idealHost S cells x t)) (verdict g (·.1)) (k r.1)
      (update s.1 x.place r.2.book, put s.2.1 x.place r.2.edge, update s.2.2 x.place r.2.inner)
    have next (r) (t : Pad.State S) (e : t.book = x.own.step S (s.1 x.place)) (u : Good t.book) :
        t.worth (fun V => nest (part s) (others x.place) (Φ r) (put W₀ x.place V)) ≤ Ψ (r, t) := by
      rw [← nest_moved]
      simp only [Φ, Call.step, ← e]
      refine ih r _ fun d => ?_
      by_cases n : d = x.place
      · subst n; simpa only [update_self] using u
      · simpa only [update_of_ne n] using h d
    rw [nest_front x.place, val_ask]
    cases x with
    | give c z v =>
      have e (W) : val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1)) (.ask (.give c z v) k) (s.1, W) =
          mean (.pure (update (row W c) z (some v))) fun U => Φ () (put W c U) := by
        rw [val_ask, mean_pure, ← put_update]; exact (congrArg (avg · _) (PMF.pure_bind ..)).trans (avg_pure ..)
      refine le_of_le_of_eq (le_trans (le_of_eq ?_) (next () ⟨_, update (row s.2.1 c) z (some v), s.2.2 c⟩ rfl
        ⟨(h c).named, (h c).unsent, (h c).out⟩)) ?_
      · simp only [Call.own, Call.place, Pad.Call.step, Book.edge, Bool.or_eq_true, decide_eq_true_eq, not_or, not_not] at ok'
        refine Eq.trans ?_ (lift_update (some v) _ fun y m ⟨a, b, c, d⟩ => d.ne (ok'.2.2 y m a.symm b c))
        refine congrArg (Pad.State.worth _) (funext fun V => ?_)
        rw [funext e]
        exact (nest_step (fun V => .pure (update V z (some v))) (fun _ => Φ ()) (not_others c) ..).trans (mean_pure ..)
      · refine Eq.symm ((avg_pure ..).trans ?_)
        simp only [Ψ, Call.place, update_eq_self, ← put_update]; rfl
    | run c x =>
      let r (V) := Hop.eval (above (fun z => g (c, z)) V) (Pad.answer x (s.1 c))
      have e (W) : val (fun x t => fixed g (drawnHost x t)) (verdict g (·.1)) (.ask (.run c x) k) (s.1, W) =
          mean (Pad.fresh x (s.1 c) (row W c)) fun V => Φ (r V) (put W c V) := by
        rw [val_ask, law, Common.avg_eq_mean, mean_map]
      refine le_trans (le_trans (le_of_eq ?_) (step_le (fun z => g (c, z)) (s := part s c) x (h c) ok'
        (fun r V => nest (part s) (others c) (Φ r) (put W₀ c V)) Ψ next)) ?_
      · rw [funext e]
        exact congrArg (Pad.State.worth _) (funext fun V => nest_step _ (fun V => Φ (r V)) (not_others c) ..)
      · have u := Judge.Still.padIdeal (j := simJudge (flat fun z => g (c, z)) (flat g)) (T := fun _ _ => True) (fun _ _ _ _ r => r)
          (cell := call) (cell' := cells c) (fun z => still_pure (g (c, z)) (fun _ => lawWith_call ..) fun _ => lawWith_call ..)
          x (part s c) 0 ((), ()) trivial (fun a => Ψ a.1) (fun a => Ψ a.1) fun a b r => le_of_eq (by rw [r.1])
        rw [lawWith_flat, lawWith_flat, avg_map, avg_map] at u
        exact u.trans_eq (Eq.symm ((congrArg (avg · _) (fixed_map ..)).trans (avg_map ..)))
theorem uniform : Uniform := fun S C _ B => by
  have := Fintype.ofFinite C
  refine (real_le_drawn B).trans ?_
  rw [drawn, ideal, Hop.box, Hop.box, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have key {a b : ℝ≥0∞} (h : a ≤ 1 * b + lazy (V := fun _ : C × Pad.Cell S => S.G) (fun _ => unif S.G) (pure false) (fun _ => none) true + 0) :
      a ≤ b := by simpa [lazy_pure] using h
  refine key (lazy_le _ _ _ (pure false) 1 0 fun g => ?_)
  rw [one_mul, add_zero]
  refine le_add_right ?_
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true, fixed_pure, fixed_pure, avg_pure, avg_pure]
  refine (fixed_run g drawnHost (fun b s => pure (b && @decide (∀ c, ¬ (s.1 c).bad) (propDecidable _))) (B ()) _).trans_le (le_of_le_of_eq ?_
    (fixed_run g (idealHost S cells) (fun b s => pure (b && @decide (∀ c, ¬ (s.1 c).bad) (propDecidable _))) (B ()) _).symm)
  exact (nest_start _).ge.trans (run_le g _ (B ()) (fun _ => .start, fun _ => none, 0)
    fun _ => ⟨.nil, fun _ _ => rfl, fun _ => ⟨empty_subset _, empty_subset _⟩⟩)
end Graupel.Reshare.Moves.Pads
