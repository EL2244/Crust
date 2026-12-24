import Graupel.Adaptive.Quantum.Proof.MirrorReply
/-! # The simulation by the layer front at fixed tables, with oracle calls that keep the state -/
noncomputable section
namespace Graupel.Falls.Mirror.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory Dealt)
open Graupel.Falls.Wide.Steady (Cache)
open Graupel.Falls.Mirror.World
open scoped ENNReal
variable {E : Evaluator}
section
variable (F : Primitives E) (T N : ℕ) (rel : Bool) (D : Data) (κ : Dealt)
/-- The layer front over the answers below, and its verdict. -/
def right (x : Move (Adaptive.scheme F T N)) (s : Holding F T N × Floor E) : PMF (x.Reply × Holding F T N × Floor E) :=
  (lawWith (fun y t => .pure (reply F T N rel D κ y t)) (fronting F T N x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
def ending (f : Forgery types) (s : Holding F T N × Floor E) : ℝ≥0∞ := rightEnd F T N rel D κ f (s.1, s.2.1, s.2.2.1)
end
variable {G : World E} {m : Memory E} {γ : Gate.Record} {v : Cache} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}

attribute [local irreducible] go ans in
/-- The requests of a corruption under both hosts. They end with the same memory. -/
theorem falling_run (r : G.Rel s h m γ) (apart : Apart G.F s.hashed) {i : Party} (room : m.Free i ∧ #m.book.marked + 1 < G.T) :
    ∃ m' γ' γ'' v', go G.below (falling G.F h.notes (h.state i).secrets) (m, γ) = (s.g.state i, m', γ') ∧
      go (below G) (falling G.F h.notes (h.state i).secrets) (m, γ, v) = (s.g.state i, m', γ'', v') ∧
      G.Low s.hashed (Adaptive.attempts G.F G.T G.N h.log) m' γ'' ∧ Cached G m' v' := by
  have l₁ := keeps E G _ _ m γ (.mark i) apart r.low trivial
  have e₁ := ans_mark G.D G.κ G.P m γ i room
  rw [World.ask, e₁] at l₁
  obtain ⟨t₂, e₂, l₂, s₂, o₂, c₂⟩ := bare_all keeps apart l₁ rfl r.tidy.2 fun z u => (r.strings i z u).2
  obtain ⟨t₃, e₃, l₃, s₃', o₃, c₃⟩ := unseal_all keeps apart l₂ s₂.falling o₂ fun B a u => r.tries i B a (by rwa [s₂.tries] at u)
  have s₃ := s₂.trans s₃'
  have bare : t₃.1.Bare i := ⟨fun z y u k v => s₃'.grows.opened _ (c₂ z y (s₃.slot ▸ u) k v), fun B a u v => c₃ B a u (s₃'.at' .. ▸ v)⟩
  obtain ⟨t₄, e₄, l₄, s₄', tidy₄⟩ := views_all keeps apart l₃ s₃.falling r.cap o₃ bare fun j B a W e => r.views j B a W (by
    rwa [s₃.took] at e)
  have s₄ := s₃.trans s₄'
  obtain ⟨⟨m₅, γ₅⟩, e₅, l₅, s₅', c₅, c₅'⟩ := sync_all keeps apart l₄ s₄.falling fun j B a u => r.tries j B a (by rwa [s₄.tries] at u)
  have s₅ := s₄.trans s₅'
  have tidy₅ : Tidy m₅ := ⟨tidy₄.1.still s₅', tidy₄.2.keep s₅' c₅⟩
  have e₆ := ans_finish G.D G.κ G.P m₅ γ₅ s₅.falling ⟨(s₄'.trans s₅').bare bare, c₅'⟩ l₅.keys
  have l₆ := keeps E G _ _ m₅ γ₅ .finish apart l₅ trivial
  have g₆ := l₅.good.grows (G.ask_step m₅ γ₅ .finish)
  have n₆ := go_message (G := G) (m := m₅) (γ := γ₅) (v := v) (x := .finish) nofun
  simp only [eq_self, if_true] at n₆
  rw [World.ask, e₆] at l₆ g₆ n₆
  have tidy₆ := tidy₅.keep l₅.good g₆ rfl rfl fun _ _ _ => rfl
  have quiet : NoDraw ((history (G.sec i) (h.notes.past i)).via (answers G.F (G.sec i).keys)) :=
    noDraw_via (noDraw_history ..) fun x => by cases x <;> first | exact noDraw_call _ | trivial
  obtain ⟨γ₇, run, -⟩ := World.ora_run keeps reads apart rfl tidy₆ quiet l₆
  obtain ⟨l₇, c₇⟩ := gather_run apart rfl tidy₆ Wide.Steady.points (v := v) l₆
  replace c₇ : Cached G _ _ := fun e u => c₇ e u (.inl (mem_points e))
  have run' := ora_run l₇ c₇ quiet
  rw [via_twice, eval_via] at run run'
  have a₁ : go G.below ((·.getD 0) <$> wide (.mark i)) (m, γ) = (G.κ.2 i, { m with book := m.book.mark i, falling := some i }, γ) := by
    refine (go_map ..).trans ?_
    rw [go_wide, World.ask]; erw [e₁]; rfl
  refine ⟨_, γ₇, _, _, ?_, ?_, l₇, c₇⟩ <;> rw [r.open' i, r.past i]
  · refine (go_step a₁).trans ((go_step e₂).trans ((go_step e₃).trans ((go_step e₄).trans
      ((go_step e₅).trans ((go_step (a := (G.sec i).keys) ((go_map ..).trans ?_)).trans run)))))
    rw [go_wide, World.ask, e₆]; rfl
  · refine (go_step (go_mild (mild_map _ (mild_wide _)) a₁).1).trans
      ((go_step (go_mild (mild_forM (fun _ => mild_wide _) _) e₂).1).trans
      ((go_step (go_mild (mild_forM (fun _ => mild_wide _) _) e₃).1).trans ((go_step (go_mild (mild_forM mild_tidy _) e₄).1).trans
      ((go_step (go_mild (mild_forM (fun _ => mild_forM (fun _ => mild_wide _) _) _) e₅).1).trans
      ((go_step (a := (G.sec i).keys) ((go_map ..).trans ?_)).trans run')))))
    rw [show go (below G) (wide .finish) (m₅, γ₅, v) = _ from (go_call ..).trans n₆]; rfl
theorem right_pure {x} {t : Holding G.F G.T G.N × Floor E} (n : NoDraw (fronting G.F G.T G.N x t.1)) (F') :
    avg (right G.F G.T G.N G.rel G.D G.κ x t) F' = let r := go (below G) (fronting G.F G.T G.N x t.1) t.2; F' (r.1.1, r.1.2, r.2) := by
  rw [right, lawWith_go _ n, PMF.pure_map, avg_pure]
/-- One move of the adversary. -/
theorem move (r : G.Rel s h m γ) (held : Cached G m v) (steps : Stepped fun _ _ => True) (fits : G.Fits) (good : ¬ Spoiled s) (x) (F F')
    (dead : ∀ y s', Spoiled s' → F (y, s') = 0)
    (next : ∀ y s' (t' : Holding G.F G.T G.N × Floor E), G.Rel s' t'.1 t'.2.1 t'.2.2.1 ∧ Cached G t'.2.1 t'.2.2.2 → F (y, s') ≤ F' (y, t')) :
    avg (fixed G.D.query (host G.F G.T G.N x s)) F ≤ avg (right G.F G.T G.N G.rel G.D G.κ x (h, m, γ, v)) F' := by
  have apart := (not_not.1 good).1
  cases x with
  | oracle z =>
    rw [right_pure (noDraw_map _ (noDraw_call _))]
    simp only [fronting, go_map, show go (below G) (wide (.ora z)) (m, γ, v) = _ from go_ora r.low held z]
    exact (avg_pure ..).trans_le (next _ s (h, m, γ, v) ⟨r, held⟩)
  | corrupt i =>
    by_cases c : (Adaptive.model G.F G.T G.N).corruptible h.log i ∧ ¬ h.log.Corrupt i
    · obtain ⟨m', γ', γ'', v', old, new, low, held'⟩ := falling_run (v := v) r apart (i := i) ⟨⟨r.calm, fun u => c.2 ((r.marked i).1 u)⟩, by
        rw [show m.book.marked = univ.filter fun j => h.log.Corrupt j from Finset.ext fun j => by simp [r.marked]]; exact c.1⟩
      have r' := (r.fall keeps reads apart c.1 c.2).2
      rw [old] at r'
      rw [right_pure (by simp only [fronting, if_pos c]; exact noDraw_map _ (noDraw_falling _ _))]
      simp only [fronting, if_pos c]
      erw [go_map, new]
      rw [← r.log] at c
      simp only [host, Falls.hosting, Model.answer, if_pos c]
      exact (avg_pure ..).trans_le (next _ _ (_, m', γ'', v')
        ⟨{ r' with low := low.mono (List.Subset.refl _) (attempts_mono (List.subset_cons_self ..)) }, held'⟩)
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, host, Falls.hosting, Model.answer, r.log]
      exact (avg_pure ..).trans_le (next _ s (h, m, γ, v) ⟨r, held⟩)
  | ideal _ x => exact x.elim
  | step i run x =>
    revert F F' dead next
    change Command types ⊕ Input at x
    intro F F' dead next
    by_cases c : Steps G.F G.T G.N h.log i run x
    swap
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, host, Falls.hosting, r.log]
      refine (avg_pure ..).trans_le ?_
      dsimp only
      erw [(entries_none ..).1, drawn_same s.g s.g.log]
      exact next _ s (h, m, γ, v) ⟨r, held⟩
    have same : input (s.g.state i).1.secrets x = input (h.state i).secrets x := by
      rw [r.state, r.open']; unfold input; split <;> rfl
    have c' : Steps G.F G.T G.N s.g.log i run x := r.log ▸ c
    cases e : input (h.state i).secrets x with
    | none =>
      rw [right_pure (by simp only [fronting, if_pos c, e]; trivial)]
      simp only [fronting, if_pos c, if_pos c', host, Falls.hosting, same, e, Option.elim]
      refine (avg_pure ..).trans_le ?_
      dsimp only
      erw [(entries_none ..).2, update_eq_self, drawn_same s.g, go_map, go_pure, update_eq_self]
      exact next _ _ (_, m, γ, v) ⟨r.skip c, held⟩
    | some y =>
      have keys : (s.g.state i).1.secrets.keys = (G.sec i).keys := by rw [r.state]; rfl
      have left : fixed G.D.query (host G.F G.T G.N (.step i run x) s) = (unif Seed).map fun z =>
          (some ((G.after s i run x y z).1, notes (G.after s i run x y z).1), (G.after s i run x y z).2) := by
        simp only [host, Falls.hosting, if_pos c', same, e, Option.elim, keys]
        erw [fixed_map, fixed_map, fixed_map, G.fixed_step, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        rfl
      rw [left, right]
      refine (avg_map _ _ _).trans_le (le_of_le_of_eq ?_ (avg_map _ _ _).symm)
      simp only [fronting, if_pos c, e, Option.elim, r.pub]
      refine le_of_le_of_eq (avg_le_avg fun z _ => ?_) (avg_bind ..).symm
      by_cases b : Spoiled (G.after s i run x y z).2
      · exact (dead _ _ b).trans_le zero_le
      obtain ⟨o, r'⟩ := steps E G s h m γ i run x y z ⟨keeps, fits, r, c, e, (not_not.1 b).1, (not_not.1 b).2⟩ trivial
      obtain ⟨new, stay⟩ := go_mild (G := G) (v := v) (mild_thin G.P (h.state i) (noting h.notes i run y z) run y z) (m := m) (γ := γ)
        (Prod.eta _).symm
      refine le_of_le_of_eq ?_ (avg_go (below G) (noDraw_map _ (noDraw_thin G.P (h.state i) (noting h.notes i run y z) run y z))
        (m, γ, v) _).symm
      rw [go_map, new]
      refine le_of_eq_of_le (congrArg (fun v => F (some (v, notes v), _)) o.symm) ?_
      exact next _ _ (_, _, _, v) ⟨r', fun e u => held e (stay ▸ u)⟩
theorem run_le (fits : G.Fits) (p : Prog (Move (Adaptive.scheme G.F G.T G.N)) (Moves G.F G.T G.N) (Forgery types)) :
    val (fun x s => fixed G.D.query (host G.F G.T G.N x s)) (fun f s => fixed G.D.query (Mirror.last G.F G.T G.N G.rel f s) true) p
      (realStart G.F G.T G.N G.D G.κ) ≤ val (right G.F G.T G.N G.rel G.D G.κ) (ending G.F G.T G.N G.rel G.D G.κ) p
      (thinStart G.F G.T G.N G.D G.κ, .start, .start, 0) := by
  have steps : Stepped fun _ _ => True := fun E G s h m γ i run x₀ x z S _ =>
    (Classical.em (Signing ((h.state i).run run) x)).elim (sign_steps E G s h m γ i run x₀ x z S) (batch_steps E G s h m γ i run x₀ x z S)
  refine val_le_spoiled (fun s t => G.Rel s t.1 t.2.1 t.2.2.1 ∧ Cached G t.2.1 t.2.2.2) Spoiled (fun x _ => spoiled_stays _ x)
    (fun f _ => spoiled_lost _ f) ?_ ?_ p _ _ ⟨rel_start fits, nofun⟩
  · exact fun f _ ⟨_, _, _, _⟩ r => r.1.last f
  · exact fun x _ ⟨_, _, _, _⟩ F F' r good => move r.1 r.2 steps fits good x F F'
end Graupel.Falls.Mirror.Steady
