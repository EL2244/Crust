import Graupel.Proof.LastMessage.EndSplit
import Graupel.Proof.OneMore.EndDefs
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: the simulator is the game with two tables and one write -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (G : (z : Inner) → z.Ans) {k : Plain}

theorem pmf_ext {α : Type} {p q : PMF α} (h : ∀ F, avg p F = avg q F) : p = q := PMF.ext fun a => by
  have one (r : PMF α) : avg r (fun b => if b = a then 1 else 0) = r a := by
    simp only [avg, mul_ite, mul_one, mul_zero]; exact tsum_ite_eq a _
  exact (one p).symm.trans ((h _).trans (one q))
/-- The first table after an attempt that was not rejected in advance. -/
def first (v : Bytes → Out) (T : Cover) (y : Fin 16 → Bytes) (o u : Fin 16 → Out) : Cover :=
  match firstGood (ballsOf v o), firstGood (ballsOf v u) with
  | some j, some j' => update (erase T y) (y j') (some (o j))
  | _, _ => T.put y o
theorem first_both {v T y o u j j'} (h : firstGood (ballsOf v o) = some j) (h' : firstGood (ballsOf v u) = some j') :
    first v T y o u = update (erase T y) (y j') (some (o j)) := by simp only [first, h, h']
theorem first_else {v T y o u} (h : firstGood (ballsOf v o) = none ∨ firstGood (ballsOf v u) = none) : first v T y o u = T.put y o := by
  unfold first
  rcases h with h | h <;> rw [h]
  cases firstGood (ballsOf v o) <;> rfl
theorem vis_first (v) (s : Covers) {y} (inj : Injective y) (o u) :
    vis (first v s.1 y o u, s.2.put y u) = (vis s).put y (swap v o u) := by
  have other (h : firstGood (ballsOf v o) = none ∨ firstGood (ballsOf v u) = none) :
      vis (first v s.1 y o u, s.2.put y u) = (vis s).put y (swap v o u) := by
    rw [first_else h, swap_else h]
    refine cover_ext (y := y) (fun j => ?_) fun z n => ?_
    · simp only [vis, put_at inj, Option.some_or]
    · simp only [vis, put_off n]
  rcases h : firstGood (ballsOf v o) with _ | j
  · exact other (.inl h)
  rcases h' : firstGood (ballsOf v u) with _ | j'
  · exact other (.inr h')
  rw [first_both h h', (swap_both h h').1]
  refine cover_ext (y := y) (fun i => ?_) fun z n => ?_
  · by_cases e : i = j'
    · subst e; simp only [vis, put_at inj, update_self, Option.some_or]
    · simp only [vis, put_at inj, update_of_ne e, update_of_ne (inj.ne e), erase_at, Option.none_or]
  · simp only [vis, put_off n, update_of_ne (fun e : z = y j' => n ⟨j', e.symm⟩), erase_off n]
theorem after_swap (good : Apart k.pk.A) (v) (x : Open) (mu) (s : Covers) (out o u) (F : Vec 6 Fq × Option Held × Covers → ℝ≥0∞) :
    avg (after k.pk.A k.T o (ballsOf v o) out) (fun r => F (placed true s (x.cells k.pk.A mu r.1) o u r (firstGood (ballsOf v u)))) =
      avg (after k.pk.A k.T (swap v o u) (ballsOf v (swap v o u)) out) fun r =>
        F (r.1, r.2, first v s.1 (x.cells k.pk.A mu r.1) o u, s.2.put (x.cells k.pk.A mu r.1) u) := by
  rcases h : firstGood (ballsOf v o) with _ | j
  · rw [swap_else (.inl h)]
    simp only [after, h, Option.elim, Core.avg_map, first_else (.inl h)]
    rfl
  rcases h' : firstGood (ballsOf v u) with _ | j'
  · rw [swap_else (.inr h')]
    simp only [after, h, Option.elim, Core.avg_map, avg_bind', first_else (.inr h')]
    rfl
  obtain ⟨a, b⟩ := swap_both h h'
  have c : ballsOf v (update u j' (o j)) j' = ballsOf v o j := by simp only [ballsOf, update_self]
  rw [a]
  simp only [after, h, b, c, Option.elim, Core.avg_map, avg_bind', first_both h h']
  refine congrArg _ (funext fun q => congrArg _ (funext fun w => congrArg F ?_))
  simp only [placed, mend, Sign.kept, if_true, put_at (cells_inj good x mu w), Option.elim, update_self]
/-- The mean over a moment with one content, for each value of the advance coin. -/
theorem avg_opening (good : Apart k.pk.A) (x mu b) (s : Covers) (F) : let v := seen G (vis s); let y := x.cells k.pk.A mu
    (avg (opening E G k x mu b s true) F = avg values fun o => avg values fun u =>
      avg (after k.pk.A k.T (swap v o u) (ballsOf v (swap v o u)) (outcome E k x b true)) fun r =>
        F (r.1, r.2, first v s.1 (y r.1) o u, s.2.put (y r.1) u)) ∧
    avg (opening E G k x mu b s false) F = avg values fun o =>
      avg (after k.pk.A k.T o (ballsOf v o) (outcome E k x b false)) fun r => F (r.1, r.2, erase s.1 (y r.1), s.2.put (y r.1) o) := by
  intro v y
  constructor
  · simp only [opening, avg_bind', Core.avg_map]
    exact congrArg _ (funext fun o => (Hyb.avg_comm ..).trans (congrArg _ (funext fun u => after_swap good _ x mu s _ o u F)))
  · simp only [opening, avg_bind', Core.avg_map, placed, Bool.false_eq_true, if_false, avg_const]
    rfl
variable (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : End.Fine k)
include cap fine
theorem opens_split (x mu b) (s : Covers) : fixed G ((simulated C E call k).opens x mu b (vis s)) =
    (fixed G ((twin C E true k).opens x mu b s)).map fun r => (r.1, r.2.1, vis r.2.2) := by
  rw [End.opens_split C E G cap fine, End.fixed_twin, fixed_twin]
  refine pmf_ext fun F => ?_
  rw [Core.avg_map, Core.avg_map, avg_bind', avg_bind']
  refine congrArg _ (funext fun d => ?_)
  have inj := cells_inj fine.1.2 x mu
  cases d
  · rw [(avg_opening E G fine.1.2 x mu b s _).2]
    simp only [End.opening, avg_bind', Core.avg_map]; rfl
  · rw [(avg_opening E G fine.1.2 x mu b s _).1]
    simp only [End.opening, avg_bind', Core.avg_map, vis_moved, vis_first _ _ (inj _)]
    exact (avg_swap _ fun f => avg (after k.pk.A k.T f (ballsOf (seen G (vis s)) f) (outcome E k x b true)) fun r =>
      F (r.1, r.2, (vis s).put (x.cells k.pk.A mu r.1) f)).symm
theorem serve_split' (x) (s : Board E) : fixed G ((simulated C E call k).serve C k.pk x (s.1, vis s.2)) =
    (answers C E G k true x s).map fun r => (r.1, r.2.1, vis r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (vis s)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E true k).hash s) (yields_vis _ _),
        yields_digest (hash := (simulated C E call k).hash (vis s)) (yields_vis _ _), fixed_bind, fixed_bind,
        opens_split C E G cap fine, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
end Graupel.Proof.Sign.Once
