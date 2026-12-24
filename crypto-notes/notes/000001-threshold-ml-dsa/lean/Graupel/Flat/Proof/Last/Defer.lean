import Graupel.Flat.Proof.Last.Algebra
/-! # The last lock secret: the part b of a sample is drawn at its use -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
open Graupel.Lock (fill fill_const fill_avg fill_append fill_first fill_keep avg_then avg_congr told_bind told_map told_pure
  told_sample told_call told_each each_pmf_pure with_map)
section
variable {Q α β σ τ K H : Type} {R : Q → Type} (μ : PMF H) (π : τ → (K → H) → σ)
/-- A step leaves the hidden values alone, writes a fresh one, or uses one that waits. -/
def Delays (waits : τ → K → Prop) (h : σ → PMF (β × σ)) (h' : τ → PMF (β × τ)) (t : τ) : Prop :=
  ((∀ g, h (π t g) = (h' t).map fun r => (r.1, π r.2 g)) ∧ ∀ r ∈ (h' t).support, ∀ k, waits r.2 k → waits t k) ∨
  (∃ k, (∀ g, h (π t g) = (h' t).bind fun r => μ.map fun y => (r.1, π r.2 (update g k y))) ∧
    ∀ r ∈ (h' t).support, ∀ j, waits r.2 j → waits t j ∨ j = k) ∨
  ∃ (k : K) (use : H → PMF (β × τ)), waits t k ∧ h' t = μ.bind use ∧
    (∀ g, h (π t g) = (use (g k)).map fun r => (r.1, π r.2 g)) ∧
    ∀ y, ∀ r ∈ (use y).support, ∀ j, waits r.2 j → waits t j ∧ j ≠ k
theorem val_delay (waits : τ → K → Prop) {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (fin : α → ℝ≥0∞) (step : ∀ x t, Delays μ π waits (h x) (h' x) t) (p : Prog Q R α)
    (t : τ) (L : List K) (g : K → H) (covers : ∀ k, waits t k → k ∈ L) :
    fill μ L (fun g => val h (fun a _ => fin a) p (π t g)) g = val h' (fun a _ => fin a) p t := by
  induction p generalizing t L g with
  | ret a => simp only [val_ret, fill_const]
  | draw q k ih => simp only [val_draw, fill_avg]; exact congrArg _ (funext fun b => ih b t L g covers)
  | ask x c ih =>
    simp only [val_ask]
    obtain ⟨e, w⟩ | ⟨k, e, w⟩ | ⟨k, use, wk, e', e, w⟩ := step x t
    · simp only [e, avg_map, comp_def, fill_avg]
      exact avg_congr fun r hr => ih r.1 r.2 L g fun k hk => covers k (w r hr k hk)
    · simp only [e, avg_then, avg_map, comp_def]
      rw [fill_avg]
      refine avg_congr fun r hr => (fill_append μ L k (fun g => val h (fun a _ => fin a) (c r.1) (π r.2 g)) g).symm.trans
        (ih r.1 r.2 _ g fun j hj => ?_)
      exact (w r hr j hj).elim (fun a => List.mem_append_left _ (covers j a)) fun a => by simp [a]
    · simp only [e, e', avg_then, avg_map, comp_def]
      rw [fill_first μ (covers k wk)]
      refine congrArg _ (funext fun y => ?_)
      rw [fill_keep μ (k := k) (by simp) (fun y g => avg (use y) fun r => val h (fun a _ => fin a) (c r.1) (π r.2 g)),
        update_self, fill_avg]
      exact avg_congr fun r hr => ih r.1 r.2 _ _ fun j hj =>
        List.mem_filter.2 ⟨covers j (w y r hr j hj).1, by simpa using (w y r hr j hj).2⟩
theorem put_self (g : K → H) (k : K) (y : H) : update g k y k = y := update_self ..
theorem put_other (g : K → H) (y : H) {j k : K} (c : j ≠ k) : update g k y j = g j := update_of_ne c ..
theorem with_still {h : (x : Q) → σ → PMF (R x × σ)} {a : (x : Q) → PMF (R x)} {s : σ}
    (keep : ∀ x, h x s = (a x).map (·, s)) (p : Prog Q R α) : lawWith h p s = (told a p).map (·, s) := by
  induction p with
  | ret c => exact (PMF.pure_map (·, s) c).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [lawWith, keep, PMF.bind_map]
    exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
end
variable (C : Caps) (k : Holder) (G : Values)
theorem worth_acts {σ : Type} (a : Host σ) (p : Prog (Call Inner (Fin 8)) InReply Output) (t : Trials) (s : σ) :
    worth C k G a p t s = val a (fun r _ => verdict k G r.1 r.2) (p.serve (outline C k G) t) s :=
  (mean_lawWith_serve a (outline C k G) p t s fun r => verdict k G r.1.1 r.1.2).symm
variable (b : Bool) (D : LockSecret)
def reply : (y : Unit ⊕ Inner) → PMF (Two (fun _ => GridSample (2 ^ C.bits)) Inner.Ans y)
  | .inl _ => gridSample (2 ^ C.bits) b D
  | .inr z => .pure (G z)
theorem with_world {α : Type} (p : Solving C α) : lawWith (solverWorld C G b) p D = (told (reply C G b D) p).map (·, D) :=
  with_still (fun | .inl _ => rfl | .inr z => (PMF.pure_map (·, D) (G z)).symm) p
def wear (y : LastStream × Option Halves) (w : Rest C) : LastStream × Option (Pairs C) :=
  (y.1, y.2.map fun a => paired C b D a w)
def dress (t : Late) (g : Point → Rest C) : Streamed C := ⟨t.keys, fun z => (t.read z).map fun y => wear C b D y (g z)⟩
theorem look_old {s : Streamed C} {z y} (e : s.read z = some y) : told (reply C G b D) (s.look C z) = .pure (y, s) := by
  simp only [Streamed.look, e, Option.elim_some, told_pure]
theorem look_new {s : Streamed C} {z} (e : s.read z = none) : told (reply C G b D) (s.look C z) =
    (first (s.keys z.1) z).bind fun y => (rests C b).map fun w =>
      (wear C b D y w, { s with read := update s.read z (some (wear C b D y w)) }) := by
  simp only [Streamed.look, e, Option.elim_none, told_map, told_bind, told_sample, first, PMF.bind_bind, PMF.map_bind]
  refine congrArg _ (funext fun U => ?_)
  have plain : (told (reply C G b D) (pure (U, none))).map
      (fun y => (y, ({ s with read := update s.read z (some y) } : Streamed C))) =
      (PMF.pure (U, none)).bind fun y => (rests C b).map fun w =>
        (wear C b D y w, { s with read := update s.read z (some (wear C b D y w)) }) := by
    rw [told_pure, PMF.pure_map, PMF.pure_bind]; exact (PMF.bind_const ..).symm
  cases s.keys z.1 with
  | none => exact plain
  | some gk =>
    by_cases f : z.2.2.Formed
    · simp only [if_pos f, told_map, told_each, told_bind, told_call, told_pure, reply, PMF.bind_map]
      refine (congrArg (fun p => PMF.map _ (PMF.map _ p)) (samples_eq C D b)).trans ?_
      simp only [PMF.map_bind, PMF.map_comp]
      rfl
    · simp only [if_neg f]; exact plain
theorem solver_last (z : Point) (s : Streamed C) : solver C k G b (.last z) (s, D) =
    (told (reply C G b D) (s.look C z)).map fun y => (y.1.1, y.2, D) := by
  show (lawWith _ ((fun y => (y.1.1, y.2)) <$> s.look C z) D).map _ = _
  rw [with_world, told_map, PMF.map_comp, PMF.map_comp]; rfl
theorem solver_lock (x : Close) (d : Try) (h : Held) (s : Streamed C) : solver C k G b (.lock x d h) (s, D) =
    if Shut x d h then (told (reply C G b D) (s.look C (spot d))).bind fun y =>
      (y.1.2.elim (unif _) (symbols C x d h (firstTerms k G x d h))).map
        (·, { y.2 with read := update y.2.read (spot d) (some (y.1.1, none)) }, D)
    else (placed C (x.ask d.uk) (firstTerms k G x d h)).map (·, s, D) := by
  show (lawWith _ (solverLock C k x d s h) D).map _ = _
  simp only [with_world, solverLock, told_bind, told_each, told_call, reply, each_pmf_pure, PMF.pure_bind]
  split_ifs
  · simp only [told_bind, told_map, told_sample, PMF.map_bind, PMF.map_comp]; rfl
  · simp only [told_map, told_sample, PMF.map_comp]; rfl
theorem dress_put (t : Late) (z : Point) (y) {g g' : Point → Rest C} (e : ∀ j, j ≠ z → g' j = g j) :
    dress C b D { t with read := update t.read z (some y) } g' =
      { dress C b D t g with read := update (dress C b D t g).read z (some (wear C b D y (g' z))) } := by
  refine congrArg (Streamed.mk _) (funext fun j => ?_)
  by_cases c : j = z
  · subst c; simp only [update_self, Option.map_some]
  · simp only [update_of_ne c, dress, e j c]
def Waits (t : Late) (z : Point) : Prop := ∃ X a, t.read z = some (X, some a)
theorem waits_put {t : Late} {z j : Point} {y} (w : Waits { t with read := update t.read z (some y) } j) (c : j ≠ z) :
    Waits t j := by simpa only [Waits, update_of_ne c] using w
theorem waits_spend {t : Late} {z j : Point} {X} (w : Waits (t.spend z X) j) : Waits t j ∧ j ≠ z := by
  have c : j ≠ z := by rintro rfl; obtain ⟨_, _, e⟩ := w; simp [Late.spend] at e
  exact ⟨waits_put w c, c⟩
theorem delays (x : Act) (t : Late) :
    Delays (rests C b) (fun t g => (dress C b D t g, D)) Waits (solver C k G b x) (deferred C k G b D x) t := by
  have old {z y} (e : t.read z = some y) (g) : (dress C b D t g).read z = some (wear C b D y (g z)) := by
    simp only [dress, e, Option.map_some]
  have new {z} (e : t.read z = none) (g) : (dress C b D t g).read z = none := by simp only [dress, e, Option.map_none]
  cases x with
  | note l => exact .inl ⟨fun g => by simp only [deferred, PMF.pure_map]; rfl, fun r hr j w => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact w⟩
  | last z =>
    cases e : t.read z with
    | some y =>
      have late : deferred C k G b D (.last z) t = .pure (y.1, t) := by
        simp only [deferred, Late.look, e, Option.elim_some, PMF.pure_map]
      refine .inl ⟨fun g => ?_, fun r hr j w => ?_⟩
      · rw [late, solver_last, look_old C G b D (old e g), PMF.pure_map, PMF.pure_map]; rfl
      · rw [late] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact w
    | none =>
      have late : deferred C k G b D (.last z) t =
          (first (t.keys z.1) z).map fun y => (y.1, { t with read := update t.read z (some y) }) := by
        simp only [deferred, Late.look, e, Option.elim_none, PMF.map_comp]; rfl
      refine .inr (.inl ⟨z, fun g => ?_, fun r hr j w => ?_⟩)
      · rw [late, solver_last, look_new C G b D (new e g), PMF.map_bind, PMF.bind_map]
        refine congrArg _ (funext fun y => (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun w => ?_)))
        simp only [comp_def]
        rw [dress_put C b D t z y (g := g) fun j c => put_other g w c, put_self]; rfl
      · rw [late] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact or_iff_not_imp_right.2 (waits_put w)
  | lock x d h =>
    by_cases shut : Shut x d h
    swap
    · have late : deferred C k G b D (.lock x d h) t = (placed C (x.ask d.uk) (firstTerms k G x d h)).map (·, t) := if_neg shut
      refine .inl ⟨fun g => ?_, fun r hr j w => ?_⟩
      · rw [late, solver_lock, if_neg shut, PMF.map_comp]; rfl
      · rw [late] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact w
    have spent (X) (g) : dress C b D (t.spend (spot d) X) g =
        { dress C b D t g with read := update (dress C b D t g).read (spot d) (some (X, none)) } :=
      dress_put C b D t _ _ fun _ _ => rfl
    rcases e : t.read (spot d) with _ | ⟨X, _ | a⟩
    · have late : deferred C k G b D (.lock x d h) t = (first (t.keys d.id) (spot d)).bind fun y =>
          (y.2.elim (unif _) fun a => (rests C b).bind fun w =>
            symbols C x d h (firstTerms k G x d h) (paired C b D a w)).map (·, t.spend (spot d) y.1) := by
        simp only [deferred, if_pos shut, Late.look, e, Option.elim_none, PMF.bind_map, comp_def, Late.spend, update_idem]
        rfl
      refine .inl ⟨fun g => ?_, fun r hr j w => ?_⟩
      · rw [late, solver_lock, if_pos shut, look_new C G b D (new e g), PMF.bind_bind, PMF.map_bind]
        refine congrArg _ (funext fun y => ?_)
        simp only [PMF.bind_map, PMF.map_comp, comp_def, update_idem, spent]
        obtain ⟨X, _ | a⟩ := y
        · simp only [wear, Option.map_none, Option.elim_none, PMF.bind_const]
        · simp only [wear, Option.map_some, Option.elim_some, PMF.map_bind]
      · rw [late] at hr
        obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
        obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact (waits_spend w).1
    · have late : deferred C k G b D (.lock x d h) t = (unif _).map (·, t.spend (spot d) X) := by
        simp only [deferred, if_pos shut, Late.look, e, Option.elim_some, PMF.pure_bind, Option.elim_none]
      refine .inl ⟨fun g => ?_, fun r hr j w => ?_⟩
      · rw [late, solver_lock, if_pos shut, look_old C G b D (old e g), PMF.pure_bind, PMF.map_comp]
        simp only [comp_def, spent]; rfl
      · rw [late] at hr; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact (waits_spend w).1
    · refine .inr (.inr ⟨spot d, fun w => (symbols C x d h (firstTerms k G x d h) (paired C b D a w)).map
        (·, t.spend (spot d) X), ⟨X, a, e⟩, ?_, fun g => ?_, fun y r hr j w => ?_⟩)
      · simp only [deferred, if_pos shut, Late.look, e, Option.elim_some, PMF.pure_bind, PMF.map_bind]
      · rw [solver_lock, if_pos shut, look_old C G b D (old e g), PMF.pure_bind, PMF.map_comp]
        simp only [comp_def, spent]; rfl
      · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact waits_spend w
theorem solver_eq (p : Prog (Call Inner (Fin 8)) InReply Output) (t : Trials) :
    worth C k G (solver C k G b) p t (⟨fun _ => none, fun _ => none⟩, D) =
      worth C k G (deferred C k G b D) p t ⟨fun _ => none, fun _ => none⟩ := by
  rw [worth_acts, worth_acts]
  exact val_delay (rests C b) (fun t g => (dress C b D t g, D)) Waits (fun r : Output × Trials => verdict k G r.1 r.2)
    (delays C k G b D) _ ⟨fun _ => none, fun _ => none⟩ [] (fun _ => (rests C b).support_nonempty.some)
    fun _ ⟨_, _, e⟩ => by cases e
end Graupel.Flat.Signer.Fifth
