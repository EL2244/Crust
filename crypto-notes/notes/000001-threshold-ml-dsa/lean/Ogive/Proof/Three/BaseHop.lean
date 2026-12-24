import Ogive.Proof.Three.BaseLaw
/-! # Principles for steps between games of vaults

A failed check freezes the game. Outside the plain mode such a state is lost, and in the plain mode a state with odd is won. -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {Q α β σ τ : Type} {R : Q → Type}

/-! ## On hosts -/
section
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_const {c : ℝ≥0∞} (D : σ → Prop) (stay : ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2) (last : ∀ a s, D s → fin a s = c) (p : Prog Q R α) :
    ∀ s, D s → val h fin p s = c := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (last a s d)
  | draw q k ih => intro s d; rw [val_draw]; simp only [ih _ s d]; exact avg_const ..
  | ask x k ih =>
    intro s d; rw [val_ask]
    exact (le_antisymm (avg_le_avg fun r hr => (ih r.1 r.2 (stay x s d r hr)).le) (avg_le_avg fun r hr => (ih r.1 r.2 (stay x s d r hr)).ge)).trans (avg_const ..)
theorem val_le_one (b : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 := val_le_falls (fun _ => 1) b (fun _ _ => (avg_const ..).le) p s
/-- What a step may use of the values F and F' of the states after it. -/
structure Worth (D : σ → Prop) (W : τ → Prop) (Rel : σ → τ → Prop) {ρ : Type} (F : ρ × σ → ℝ≥0∞) (F' : ρ × τ → ℝ≥0∞) : Prop where
  (le_one : ∀ y, F y ≤ 1) (lost : ∀ r s, D s → F (r, s) = 0) (won : ∀ r t, W t → F' (r, t) = 1) (rel : ∀ r s t, Rel s t → F (r, s) ≤ F' (r, t))
/-- A simulation, where the left side loses on D and the right side wins on W. -/
theorem val_sim (D : σ → Prop) (W : τ → Prop) (Rel : σ → τ → Prop) (b : ∀ a s, fin a s ≤ 1)
    (stay : ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2) (zero : ∀ a s, D s → fin a s = 0)
    (stay' : ∀ x t, W t → ∀ r ∈ (h' x t).support, W r.2) (one : ∀ a t, W t → fin' a t = 1)
    (last : ∀ a s t, Rel s t → ¬ D s → ¬ W t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ D s → ¬ W t → Worth D W Rel F F' → avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) :
    ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have out (p : Prog Q R α) (s t) (e : D s ∨ W t) : val h fin p s ≤ val h' fin' p t := by
    rcases e with e | e
    · rw [val_const D stay zero p s e]; exact zero_le
    · rw [val_const W stay' one p t e]; exact val_le_one b p s
  induction p with
  | ret a =>
    intro s t e; by_cases o : D s ∨ W t
    · exact out _ s t o
    · rw [val_ret, val_ret]; exact last a s t e (not_or.1 o).1 (not_or.1 o).2
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; by_cases o : D s ∨ W t
    · exact out _ s t o
    · rw [val_ask, val_ask]
      exact step x s t _ _ e (not_or.1 o).1 (not_or.1 o).2 ⟨fun y => val_le_one b _ _, fun r s d => val_const D stay zero _ s d,
        fun r t d => val_const W stay' one _ t d, fun r s t e => ih r s t e⟩
end

/-! ## Frozen states -/
/-- The state from its parts, and the first state. -/
def first (a : Rho × Mat) (x : Option Pair) : All Γ := (a, x, .start, .start, fun _ => none)
/-- The state is lost, or it is won. -/
def Lost (v : Way) (s : All Γ) : Prop := if s.2.2.2.1.odd then v.mode ≠ .plain else s.2.2.2.1.lost
def Won (v : Way) (s : All Γ) : Prop := s.2.2.2.1.odd ∧ v.mode = .plain
theorem fine_iff (v : Way) (s : All Γ) : s.2.2.2.1.Fine ↔ ¬ Lost v s ∧ ¬ Won v s := by
  unfold Extra.Fine Lost Won; by_cases o : s.2.2.2.1.odd <;> by_cases m : v.mode = .plain <;> simp [o, m]
theorem lost_iff {v : Way} (m : v.mode ≠ .plain) (s : All Γ) : Lost v s ↔ ¬ s.2.2.2.1.Fine := by simp [fine_iff v, Won, m]
theorem host_dead (v : Way) (x : Op Γ) {s : All Γ} (d : ¬ s.2.2.2.1.Fine) : host v x s = pure (junk x, s) := by
  rw [host, answer, if_pos (by unfold Extra.Fine at d; tauto)]; rfl
theorem answer_fine (v : Way) (a x₀) (x : Op Γ) (β : Books Γ) {e : Extra Γ} (f : e.Fine) :
    answer v a x₀ x β e = if Allowed β e v.level x then step v a x₀ x β e else pure (junk x, β, { e with lost := True }) := if_neg (not_or.2 f)
theorem final_lost (v : Way) (o : Forgery) {s : All Γ} (d : Lost v s) : final v o s = pure false := by
  unfold Lost at d; rw [final, verdict]
  split_ifs at d ⊢ with a <;> first | rfl | contradiction | exact congrArg (fun b => (pure b : L Γ Bool)) (decide_eq_false d)
theorem final_won (v : Way) (o : Forgery) {s : All Γ} (d : Won v s) : final v o s = pure true := by
  rw [final, verdict, if_pos d.1]; exact congrArg (fun b => (pure b : L Γ Bool)) (decide_eq_true d.2)
theorem not_fine_of_lost {v : Way} {s : All Γ} (d : Lost v s) : ¬ s.2.2.2.1.Fine := fun f => ((fine_iff v s).1 f).1 d
theorem not_fine_of_won {v : Way} {s : All Γ} (d : Won v s) : ¬ s.2.2.2.1.Fine := fun f => ((fine_iff v s).1 f).2 d

/-! ## The first draws -/
/-- The run after the first draws. -/
def after (v : Way) (B : Caller Γ) (a : Rho × Mat) (x : Option Pair) : L Γ Bool := (B a).serve (host v) (first a x) >>= fun r => final v r.1 r.2
theorem chance_after (v : Way) (B : Caller Γ) : (vaultGame Γ v).chance B =
    (avg (unif (Rho × Mat)) fun a => avg Γ.D.piece fun x => lazy (Cell.law v.even) (after v B a x) (fun _ => none) true).toReal := by
  rw [vaultGame, chance_on]
  refine congrArg _ ((bind_true _ _).trans (congrArg _ (funext fun a => bind_true _ _)))
theorem avg_le_one {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a, F a ≤ 1) : avg p F ≤ 1 := (avg_le_avg fun a _ => h a).trans (avg_const ..).le
/-- **A bound after each pair of first draws is a bound.** -/
theorem hop_after {v v' : Way} {B : Caller Γ}
    (h : ∀ a x, lazy (Cell.law v.even) (after v B a x) (fun _ => none) true ≤ lazy (Cell.law v'.even) (after v' B a x) (fun _ => none) true) :
    (vaultGame Γ v).chance B ≤ (vaultGame Γ v').chance B := by
  rw [chance_after, chance_after]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one fun _ => avg_le_one fun _ => PMF.coe_le_one _ _))
    (avg_le_avg fun a _ => avg_le_avg fun x _ => h a x)
theorem lazy_le_of_fixed {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add

/-! ## On fixed tables -/
/-- **A simulation on each fixed table.** In a step both states are fine on the side that matters: the left one is not lost, and the right one is not won. -/
theorem hop_fixed {v v' : Way} (ev : v.even = v'.even) (B : Caller Γ) (Rel : Table Γ → All Γ → All Γ → Prop) (start : ∀ g a x, Rel g (first a x) (first a x))
    (last : ∀ g o s t, Rel g s t → ¬ Lost v s → ¬ Won v' t → fixed g (final v o s) true ≤ fixed g (final v' o t) true)
    (step : ∀ g x s t F F', Rel g s t → ¬ Lost v s → ¬ Won v' t → Worth (Lost v) (Won v') (Rel g) F F' → avg (fixed g (host v x s)) F ≤ avg (fixed g (host v' x t)) F') :
    (vaultGame Γ v).chance B ≤ (vaultGame Γ v').chance B := by
  refine hop_after fun a x => ?_
  rw [← ev]
  refine lazy_le_of_fixed _ fun g => ?_
  rw [after, after, fixed_run, fixed_run]
  refine val_sim (Lost v) (Won v') (Rel g) (fun _ _ => PMF.coe_le_one _ _) (fun y s d r hr => ?_) (fun o s d => ?_) (fun y s d r hr => ?_) (fun o s d => ?_)
    (last g) (step g) _ _ _ (start g a x)
  · rw [host_dead v y (not_fine_of_lost d), fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · rw [final_lost v o d, fixed_pure]; simp
  · rw [host_dead v' y (not_fine_of_won d), fixed_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · rw [final_won v' o d, fixed_pure]; simp
/-- The law of a step on a fixed table, from the law of the code. -/
theorem fixed_host (g : Table Γ) (v : Way) (x : Op Γ) (s : All Γ) (F : x.Reply × All Γ → ℝ≥0∞) : avg (fixed g (host v x s)) F =
    avg (onG v.mode s.1.2 g s.2.2.2.2 (answer v s.1 s.2.1 x s.2.2.1 s.2.2.2.1)) fun y => F (y.1.1, s.1, s.2.1, y.1.2.1, y.1.2.2, y.2) := by
  rw [host_eq, fixed_map, avg_map]; rfl
theorem fixed_final (g : Table Γ) (v : Way) (o : Forgery) (s : All Γ) : fixed g (final v o s) =
    (onG v.mode s.1.2 g s.2.2.2.2 (verdict v s.1 s.2.1 o s.2.2.1 s.2.2.2.1)).map Prod.fst := by rw [final_eq, fixed_map]; rfl
theorem leaves_fixed {Z : Type} {V : Z → Type} {P : α → Prop} (g : (z : Z) → V z) {p : Prog Z V α} (h : Leaves P p) : ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret a => intro r hr; rw [show fixed g (.ret a) = PMF.pure a from rfl, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_serve {Z : Type} {V : Z → Type} {P : α → Prop} (h : (x : Q) → σ → Prog Z V (R x × σ)) {p : Prog Q R α} (l : Leaves P p) (s : σ) :
    Leaves (fun y => P y.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_bind (leaves_true (h x s)) fun r _ => ih r.1 (l r.1) r.2
theorem leaves_via {Z : Type} {V : Z → Type} {P : α → Prop} (h : (x : Q) → Prog Z V (R x)) {p : Prog Q R α} (l : Leaves P p) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (leaves_true (h x)) fun r _ => ih r (l r)
theorem leaves_onG {P : α → Prop} (m A) (g : Table Γ) (w) {p : C Γ α} (l : Leaves P p) : ∀ r ∈ (onG m A g w p).support, P r.1 :=
  leaves_fixed g (leaves_serve _ l w)
/-- The books stay tidy in a step of the game. -/
theorem tidy_host (h : Tidies) {v : Way} (l : 1 ≤ v.level) (x : Op Γ) {s : All Γ} (t : Tidy v s.2.2.1 s.2.2.2.1) :
    Leaves (fun y => y.2.2.2.2.1.Fine → Tidy v y.2.2.2.1 y.2.2.2.2.1) (host v x s) :=
  leaves_bind (leaves_serve _ (((h Γ v).2 s.1 s.2.1 x _ _).2 l t) _) fun _ hy => hy
end Ogive.Three.Proof
