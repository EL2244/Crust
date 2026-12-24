import HelpedWhiteout.Proof.PlanSessions
import HelpedWhiteout.Proof.LogInv
/-! # Means at a fixed table, simulations with lost runs, and what an Answer finds at its openings -/
noncomputable section
namespace HelpedWhiteout.Sessions.Store
open Common Common.Hop Classical Finset Function
open scoped ENNReal
section General
variable {I Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z)

theorem av_bind (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind, avg_bind]; rfl
theorem av_map (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) : avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by
  rw [fixed_map, avg_map]; rfl
theorem av_pure (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : Prog Z V α)) F = F a := avg_pure ..
theorem av_sample (p : PMF α) (F : α → ℝ≥0∞) : avg (fixed g (sample p : Prog Z V α)) F = avg p F :=
  congrArg (avg · F) (PMF.bind_pure p)
theorem av_eval {p : Prog Z V α} (h : NoDraw p) (F : α → ℝ≥0∞) : avg (fixed g p) F = F (eval g p) := by rw [fixed_eval g h, avg_pure]
theorem avg_swap (p : PMF α) (p' : PMF β) (F : α → β → ℝ≥0∞) :
    avg p (fun a => avg p' fun b => F a b) = avg p' fun b => avg p fun a => F a b := by
  unfold avg
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm ..
theorem avg_zero {p : PMF α} {F : α → ℝ≥0∞} (h : ∀ a, F a = 0) : avg p F = 0 := by simp [avg, h]
theorem leaves_fixed {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rw [show fixed g (Prog.ret a : Prog Z V α) = PMF.pure a from rfl, PMF.mem_support_pure_iff] at m; exact m ▸ h
  | draw q k ih =>
    intro b m
    obtain ⟨c, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih c (h c) b m₂
  | ask z k ih => exact ih _ (h _)
/-- A simulation at each fixed table, with an invariant on the left, whose runs may be lost. -/
theorem on_le_dead [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Inv Dead : σ → Prop) (Rel : ((z : Z) → V z) → σ → τ → Prop) (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s))
    (stay : ∀ g x s F, Dead s → (∀ r s', Dead s' → F (r, s') = 0) → avg (fixed g (h x s)) F = 0)
    (first : ∀ g F F', (∀ i s t, Inv s → Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t F F', Inv s → Rel g s t → (∀ r s', Dead s' → F (r, s') = 0) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (lost : ∀ g a s, Dead s → fixed g (l a s) true = 0)
    (last : ∀ g a s t, Inv s → Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  have none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun b _ => ih b
    | ask x k ih => exact ⟨le_rfl, ih⟩
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    refine (first g _ _ fun i s t v r => ?_).trans le_self_add
    refine val_le_dead (o := fun _ => false) (fun _ s t => Inv s ∧ Rel g s t) Dead (fun x s d r m => ?_) (lost g)
      (fun _ a s t r => last g a s t r.1 r.2) (fun _ x s t F F' _ r d e => ?_) (A i) 0 s t (none _) ⟨v, r⟩
    · have z := stay g x s (fun r => if Dead r.2 then 0 else 1) d fun _ _ d => if_pos d
      have := ENNReal.tsum_eq_zero.1 z r
      by_contra n
      simp only [if_neg n, mul_one] at this
      exact m this
    · refine (avg_le_avg (F' := fun r => if Inv r.2 then F r else 0) fun a m => ?_).trans (step g x s t _ _ r.1 r.2 (fun y s' b => ?_) fun y s' t' b => ?_)
      · rw [if_pos (leaves_fixed g (keep x s r.1) a m)]
      · simp only [d y s' b, ite_self]
      · split_ifs with v
        exacts [e y s' t' ⟨v, b⟩, zero_le]
  simpa [lazy_pure] using this
end General

variable {G : Setting} (g : (z : Pt G) → Pt.Ans z)
def hAt (y : Bytes) : Out := g (.inl (.inl y))
def padAt (x : Label G) (d : Dig) : Pad G.b := g (.inr (.inr (x, d)))
def comAt (cells : Label G × Seed → Option (Dig × Pad G.b)) (x : Label G) (sd : Seed) : Dig × Pad G.b := eval g (onCom cells x sd)
theorem noDraw_onCom (cells : Label G × Seed → Option (Dig × Pad G.b)) (x sd) : NoDraw (onCom cells x sd) := by
  unfold onCom
  cases cells (x, sd)
  exacts [fun _ _ => trivial, trivial]
theorem noDraw_onH (y) : NoDraw (onH (G := G) y) := fun _ => trivial
theorem comAt_none {cells : Label G × Seed → Option (Dig × Pad G.b)} {x sd} (h : cells (x, sd) = none) :
    (comAt g cells x sd).2 = padAt g x (comAt g cells x sd).1 := by
  unfold comAt onCom; rw [h]; rfl
/-- The test on which a look loses the run. -/
def Hit (K : Mid G) (x : Label G) (v : Dig × Pad G.b) : Prop := K.shut x = some v.1 ∨ ∃ e ∈ K.known x, e.1 = v.1 ∧ e.2 ≠ v.2
theorem each_look (n : ℕ) (act : Fin n → Prop) [DecidablePred act] (x : Fin n → Label G) (sd : Fin n → Seed) (K : Mid G) :
    ∃ s l, (∀ F, avg (fixed g ((each n fun j => if act j then look (x j) (sd j) else pure 0).run K)) F =
      F (fun j => if act j then comAt g K.cells (x j) (sd j) else 0, { K with seen := s, lost := l })) ∧
      (∀ e, e ∈ s ↔ e ∈ K.seen ∨ ∃ j, act j ∧ e = (x j, (comAt g K.cells (x j) (sd j)).1)) ∧
      (l ↔ K.lost ∨ ∃ j, act j ∧ Hit K (x j) (comAt g K.cells (x j) (sd j))) := by
  induction n generalizing K with
  | zero => exact ⟨K.seen, K.lost, fun F => (av_pure ..).trans (congrArg F (Prod.ext (funext fun j => j.elim0) rfl)), by simp, by simp⟩
  | succ n ih =>
    by_cases a : act 0
    · let v := comAt g K.cells (x 0) (sd 0)
      obtain ⟨s, l, e, hs, hl⟩ := ih (fun j => act j.succ) (fun j => x j.succ) (fun j => sd j.succ)
        { K with seen := (x 0, v.1) :: K.seen, lost := K.lost ∨ Hit K (x 0) v }
      refine ⟨s, l, fun F => ?_, fun y => ?_, ?_⟩
      · simp only [each, st_bind, av_bind, if_pos a, st_pure, av_pure]
        refine ((av_map ..).trans (av_eval g (noDraw_onCom ..) _)).trans ((e _).trans (congrArg F (Prod.ext (funext fun j => ?_) rfl)))
        cases j using Fin.cases
        exacts [(if_pos a).symm, rfl]
      · rw [hs, Fin.exists_fin_succ]; simp only [List.mem_cons, a, true_and, v]; tauto
      · rw [hl, Fin.exists_fin_succ]; simp only [a, true_and, v, or_assoc]; rfl
    · obtain ⟨s, l, e, hs, hl⟩ := ih (fun j => act j.succ) (fun j => x j.succ) (fun j => sd j.succ) K
      refine ⟨s, l, fun F => ?_, fun y => ?_, ?_⟩
      · simp only [each, st_bind, av_bind, if_neg a, st_pure, av_pure]
        refine (e _).trans (congrArg F (Prod.ext (funext fun j => ?_) rfl))
        cases j using Fin.cases
        exacts [(if_neg a).symm, rfl]
      · rw [hs, Fin.exists_fin_succ]; simp only [a, false_and, false_or]
      · rw [hl, Fin.exists_fin_succ]; simp only [a, false_and, false_or]
/-- An Answer finds the challenge of the table, and changes only the seen digests and the mark. -/
theorem looked_at (A : Mat) (β : Shape G) (rq : Request G) (sd : Party G → Seed) (K : Mid G) :
    ∃ s l, (∀ F, avg (fixed g ((looked A β rq sd).run K)) F =
      F (challengeAt A (hAt g) (comAt g K.cells) β.S rq sd, { K with seen := s, lost := l })) ∧
      (∀ e, e ∈ s ↔ e ∈ K.seen ∨ ∃ j ∈ β.S, e = ((rq.rid, rq.k, j), (comAt g K.cells (rq.rid, rq.k, j) (sd j)).1)) ∧
      (l ↔ K.lost ∨ ∃ j ∈ β.S, Hit K (rq.rid, rq.k, j) (comAt g K.cells (rq.rid, rq.k, j) (sd j))) := by
  obtain ⟨s, l, e, h⟩ := each_look g G.N (· ∈ β.S) (fun j => (rq.rid, rq.k, j)) sd K
  refine ⟨s, l, fun F => ?_, h⟩
  simp only [looked, challenged, row, st_bind, av_bind]
  rw [e]
  have e' : (∀ j ∈ β.S, (if j ∈ β.S then comAt g K.cells (rq.rid, rq.k, j) (sd j) else 0).1 = rq.L j) ↔
      ∀ j ∈ β.S, (comAt g K.cells (rq.rid, rq.k, j) (sd j)).1 = rq.L j := forall₂_congr fun j h => by rw [if_pos h]
  unfold challengeAt
  by_cases c : ∀ j ∈ β.S, (comAt g K.cells (rq.rid, rq.k, j) (sd j)).1 = rq.L j
  · rw [if_pos (e'.2 c), if_pos c, w1Of_congr A (v := fun j => (comAt g K.cells (rq.rid, rq.k, j) (sd j)).2) fun j h => by simp only [if_pos h]]
    exact avg_pure _ _
  · rw [if_neg (mt e'.1 c), if_neg c]; exact av_pure ..
end HelpedWhiteout.Sessions.Store
