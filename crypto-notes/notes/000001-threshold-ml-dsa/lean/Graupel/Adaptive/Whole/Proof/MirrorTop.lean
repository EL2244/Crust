import Graupel.Adaptive.Whole.Proof.MirrorCellsQuiet
import Graupel.Adaptive.Whole.Proof.MirrorLast
import Graupel.Adaptive.Whole.Proof.MirrorLowBase
/-! # The simulation at fixed tables, move by move -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Memory)
open scoped ENNReal
variable {E : Evaluator} {Q α σ τ : Type} {R : Q → Type}

/-- A simulation by a relation, where the left host has lost once bad holds. -/
theorem val_le_spoiled {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (bad : σ → Prop) (stay : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) (lost : ∀ a s, bad s → fin a s = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ bad s → (∀ r s', bad s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) →
      avg (h x s) F ≤ avg (h' x t) F') (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, bad s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e
    by_cases b : bad s
    · rw [zero _ s b]; exact zero_le
    rw [val_ask, val_ask]
    exact step x s t _ _ e b (fun r s' c => zero _ s' c) fun r s' t' e' => ih r s' t' e'
theorem avg_go (h : (x : Q) → σ → R x × σ) {p : Prog Q R α} (n : NoDraw p) (s : σ) (φ) :
    avg (lawWith (fun x t => .pure (h x t)) p s) φ = φ (go h p s) := by rw [lawWith_go h n, avg_pure]
theorem noDraw_thin (P : Wide.Setting E) (s : State E) (g r x z) : NoDraw (thin P s g r x z) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Lower E α} (h : NoDraw a) (h' : NoDraw b) : NoDraw (ite c a b) := by
    split_ifs <;> assumption
  have ask (y) : NoDraw (wide (E := E) y) := noDraw_call _
  have all {β γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (h : ∀ a v, NoDraw (f a v)) : NoDraw (along L f) :=
    noDraw_each fun a => by cases L a; exacts [trivial, h a _]
  have elim {β γ : Type} {o : Option β} {a : Lower E γ} {f : β → Lower E γ} (h : NoDraw a) (h' : ∀ b, NoDraw (f b)) : NoDraw (o.elim a f) := by
    cases o; exacts [h, h' _]
  unfold thin
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine elim ?_ fun _ => ?_
    | with_reducible exact World.noDraw_tidy _
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine all fun _ _ => ?_
    | with_reducible exact ask _
    | split
    | exact trivial
namespace World
variable {G : World E} {m : Memory E} {γ : Gate.Record} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N}
/-- Two hashed inputs collide, or a string came twice. -/
def Spoiled (s : Real G.F G.T G.N) : Prop := ¬ (Apart G.F s.hashed ∧ s.strings.Nodup)
theorem spoiled_stays (g) (x) (b : Spoiled s) : ∀ r ∈ (fixed g (host G.F G.T G.N x s)).support, Spoiled r.2 := by
  have grow {α : Type} (keys) (p : Code E α) : ∀ l, Leaves (fun r => l ⊆ r.2) (p.serve (listing G.F keys) l) := by
    induction p with
    | ret a => exact fun l => List.Subset.refl l
    | draw q k ih => exact fun l b => ih b l
    | ask x k ih =>
      refine fun l => leaves_bind (P := fun r => l ⊆ r.2) (leaves_map _ fun _ => ?_) fun r u => Wide.leaves_weak (ih r.1 r.2) fun _ v =>
        List.Subset.trans u v
      cases x; exacts [List.Subset.refl _, List.subset_cons_self .., List.Subset.refl _]
  have : Leaves (fun r => s.hashed ⊆ r.2.2) (Falls.hosting G.F G.T G.N x (s.g, s.hashed)) := by
    cases x with
    | step i run x =>
      simp only [Falls.hosting]; split_ifs
      · refine leaves_fmap (P := fun y => s.hashed ⊆ y.2) ?_ fun _ => id
        cases input (s.g.state i).1.secrets x
        exacts [List.Subset.refl _, leaves_fmap (grow ..) fun _ => id]
      · exact List.Subset.refl _
    | _ => exact leaves_map _ fun _ => List.Subset.refl _
  exact leaves_fixed g (leaves_fmap this fun r u c => b ⟨fun x v y w => c.1 x (u v) y (u w), c.2.of_append_right⟩)
theorem spoiled_lost (g) (f) (b : Spoiled s) : fixed g (Mirror.last G.F G.T G.N G.rel f s) true = 0 :=
  (PMF.apply_eq_zero_iff ..).2 fun u => by
    have : Leaves (· = false) (Mirror.last G.F G.T G.N G.rel f s) := leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ =>
      leaves_bind (leaves_true _) fun _ _ => decide_eq_false fun c => b ⟨c.2.1, c.2.2.1⟩
    exact nomatch leaves_fixed g this _ u
theorem drawn_same (g : Config (Adaptive.scheme G.F G.T G.N)) (w) (x) : drawn G.F G.T G.N g { g with log := w } x = [] := by
  cases x with
  | step i run x => simp only [drawn]; cases (g.state i).1.run run <;> rfl
  | _ => rfl
/-- A command that gives no input is refused. -/
theorem Rel.skip (r : G.Rel s h m γ) {i run x} (ok : Steps G.F G.T G.N h.log i run x) :
    G.Rel { s with g := { s.g with log := s.g.log.add (.step i run x Output.refused []) } }
      { h with log := h.log.add (.step i run x Output.refused []) } m γ := by
  have sub : h.log.events ⊆ (h.log.add (.step i run x Output.refused [])).events := List.subset_cons_self ..
  have bad (j) : (h.log.add (.step i run x Output.refused [])).Corrupt j ↔ h.log.Corrupt j := by simp [Log.Corrupt, Log.add]
  refine ⟨congrArg (Log.add · _) r.log, r.pub, r.low.mono (List.Subset.refl _) (attempts_mono sub), r.tidy, r.calm,
    fun j => (r.marked j).trans (bad j).symm, r.state, r.open', r.past, r.next.trans (Nat.le_add_left ..), ok.2.1.2, r.strings, r.tries, r.views,
    fun j n => (r.link j fun c => n ((bad j).2 c)).frame sub (List.Subset.refl _) rfl rfl rfl,
    fun j B a y u => (r.logged.asked j B a y u).imp id (Exists.imp fun _ e => e.mono sub), fun j B a v u y q => ?_,
    fun j n y o k e d q => ?_, fun j n t t' ⟨_, _, a⟩ ⟨_, _, b⟩ => ?_⟩
  · obtain ⟨n, msg, e1, e2, ⟨x1, e3⟩, ⟨x2, e4⟩, e5⟩ := r.logged.closed j B a v u y q
    exact ⟨n, msg, e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, sub e4⟩, e5⟩
  · rcases List.mem_cons.1 e with e | e
    · cases e; exact nomatch q
    · exact r.logged.noted j n y o k e d q
  · rcases List.mem_cons.1 a with a' | a' <;> rcases List.mem_cons.1 b with b' | b'
    · cases a'; cases b'; rfl
    · cases a'; exact (ok.2.2 rfl t' ⟨_, _, b'⟩).elim
    · cases b'; exact (ok.2.2 rfl t ⟨_, _, a'⟩).elim
    · exact r.logged.once j n t t' ⟨_, _, a'⟩ ⟨_, _, b'⟩
theorem right_pure {x} {t : Holding G.F G.T G.N × Floor E} (n : NoDraw (fronting G.F G.T G.N x t.1)) (F') :
    avg (right G.F G.T G.N G.rel G.D G.κ x t) F' = let r := go G.below (fronting G.F G.T G.N x t.1) t.2; F' (r.1.1, r.1.2, r.2) := by
  rw [right, lawWith_go _ n, PMF.pure_map, avg_pure]
theorem entries_none (g) (i run x) : Adaptive.entries G.F G.T G.N g (.step i run x) none = [] ∧
    Adaptive.entries G.F G.T G.N g (.step i run x) (some (Output.refused, [])) = [] := by
  rcases x with _ | x
  · exact ⟨rfl, rfl⟩
  · cases x <;> exact ⟨rfl, rfl⟩
/-- One move of the adversary. -/
theorem Rel.move (r : G.Rel s h m γ) (keeps : Keeps) (reads : Reads) (steps : Stepped fun _ _ => True) (fits : G.Fits)
    (good : ¬ Spoiled s) (x) (F F') (dead : ∀ y s', Spoiled s' → F (y, s') = 0)
    (next : ∀ y s' (t' : Holding G.F G.T G.N × Floor E), G.Rel s' t'.1 t'.2.1 t'.2.2 → F (y, s') ≤ F' (y, t')) :
    avg (fixed G.D.query (host G.F G.T G.N x s)) F ≤ avg (right G.F G.T G.N G.rel G.D G.κ x (h, m, γ)) F' := by
  have apart := (not_not.1 good).1
  cases x with
  | oracle z =>
    obtain ⟨γ', e, low⟩ := ora_run keeps reads apart r.calm r.tidy (p := call z) (noDraw_call z) r.low
    have e' : go G.below (wide (.ora z)) (m, γ) = (G.D.query z, m, γ') := ((go_bind _ (wide (.ora z)) pure _).trans rfl).symm.trans e
    rw [right_pure (noDraw_map _ (noDraw_call _))]
    simp only [fronting, go_map, e']
    exact (avg_pure ..).trans_le (next _ s (h, m, γ') { r with low := low })
  | corrupt i =>
    by_cases c : (Adaptive.model G.F G.T G.N).corruptible h.log i ∧ ¬ h.log.Corrupt i
    · obtain ⟨e, r'⟩ := r.fall keeps reads apart c.1 c.2
      rw [right_pure (by simp only [fronting, if_pos c]; exact noDraw_map _ (noDraw_falling _ _))]
      simp only [fronting, if_pos c]
      erw [go_map, e]
      rw [← r.log] at c
      simp only [host, Falls.hosting, Model.answer, if_pos c]
      exact (avg_pure ..).trans_le (next _ _ (_, _) r')
    · rw [right_pure (by simp only [fronting, if_neg c]; trivial)]
      simp only [fronting, if_neg c, host, Falls.hosting, Model.answer, r.log]
      exact (avg_pure ..).trans_le (next _ s (h, m, γ) r)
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
      exact next _ s (h, m, γ) r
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
      exact next _ _ (_, m, γ) (r.skip c)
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
      refine le_of_le_of_eq ?_ (avg_go G.below (noDraw_map _ (noDraw_thin G.P (h.state i) (noting h.notes i run y z) run y z)) (m, γ) _).symm
      rw [go_map]
      refine le_of_eq_of_le (congrArg (fun v => F (some (v, notes v), _)) o.symm) ?_
      exact next _ _ (_, _) r'
theorem rel_start (fits : G.Fits) : G.Rel (realStart G.F G.T G.N G.D G.κ) (thinStart G.F G.T G.N G.D G.κ) .start .start :=
  ⟨rfl, rfl, low_start fits.one, ⟨fun _ _ ⟨_, _, e⟩ => (nomatch e), nofun⟩, rfl, fun _ => ⟨nofun, nofun⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    Nat.zero_le _, ((congrArg Set.ncard (Set.eq_empty_of_forall_notMem (s := Adaptive.attempts G.F G.T G.N ⟨table G.κ, []⟩)
      fun _ ⟨_, _, _, _, ⟨_, _, e⟩, _⟩ => nomatch e)).trans (Set.ncard_empty _)).trans_le (Nat.zero_le _), nofun, nofun, nofun, fun _ _ => ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩,
    nofun, nofun, nofun, fun _ _ _ _ ⟨_, _, e⟩ => nomatch e⟩
theorem run_le (keeps : Keeps) (reads : Reads) (steps : Stepped fun _ _ => True) (fits : G.Fits)
    (p : Prog (Move (Adaptive.scheme G.F G.T G.N)) (Moves G.F G.T G.N) (Forgery types)) :
    val (fun x s => fixed G.D.query (host G.F G.T G.N x s)) (fun f s => fixed G.D.query (Mirror.last G.F G.T G.N G.rel f s) true) p
      (realStart G.F G.T G.N G.D G.κ) ≤ val (right G.F G.T G.N G.rel G.D G.κ) (rightEnd G.F G.T G.N G.rel G.D G.κ) p
      (thinStart G.F G.T G.N G.D G.κ, .start, .start) :=
 by
  refine val_le_spoiled (fun s t => G.Rel s t.1 t.2.1 t.2.2) Spoiled (fun x _ => spoiled_stays _ x) (fun f _ => spoiled_lost _ f)
    ?_ ?_ p _ _ (rel_start fits)
  · exact fun f _ ⟨_, _, _⟩ r => r.last f
  · exact fun x _ ⟨_, _, _⟩ F F' r good => r.move keeps reads steps fits good x F F'
end World
theorem simulated_of (keeps : Keeps) (reads : Reads) (steps : Stepped fun _ _ => True) : Simulated := fun _ F T N rel D k a p one room most =>
  World.run_le (G := ⟨F, T, N, rel, D, k, shares T (ringElement k.x') a⟩) keeps reads steps ⟨one, room, most, a, rfl⟩ p
end Graupel.Falls.Mirror
