import RimeEarned.Proof.Until
import RimeCapped.Proof.Front.Top
/-! # Values on one table of random oracles, code that a table fixes, and unions over sets -/
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common RimeCapped.Counts
open scoped ENNReal
variable {Q Z Z' W α β γ σ τ ι : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type} {U : W → Type}

/-! ## The value of a program on a table -/
def worth (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T : Tab V) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => ind r.1
section
variable {ν : (z : Z) → PMF (V z)} {T T' : Tab V}
theorem worth_bind (d : Prog Z V α) (f : α → Prog Z V Prop) (T : Tab V) :
    worth ν (d >>= f) T = mean (lawWith (ro ν) d T) fun r => worth ν (f r.1) r.2 := mean_lawWith_seq ..
theorem worth_sample (l : PMF α) (f : α → Prog Z V Prop) (T : Tab V) : worth ν (sample l >>= f) T = mean l fun a => worth ν (f a) T :=
  mean_lawWith_sample_seq ..
theorem _root_.Common.Prog.Below.worth {p p' : Prog Z V Prop} (h : p.Below p') (ν : (z : Z) → PMF (V z)) (T : Tab V) : worth ν p T ≤ worth ν p' T := h _ _ T
theorem worth_le_one (p : Prog Z V Prop) (T : Tab V) : worth ν p T ≤ 1 := mean_ind_le_one ..
theorem worth_dead {p : Prog Z V Prop} (h : Leaves (fun b => ¬ b) p) (T : Tab V) : worth ν p T = 0 :=
  (mean_ind_eq_zero ..).2 fun r hr => lawWith_leaves h T r hr
/-- Calls whose answers are dropped change nothing. -/
theorem worth_idle (d : Prog Z V α) (p : Prog Z V Prop) (T : Tab V) : worth ν p T = mean (lawWith (ro ν) d T) fun r => worth ν p r.2 := by
  induction d generalizing T with
  | ret a => exact (mean_pure (a, T) fun r => worth ν p r.2).symm
  | draw l k ih => simp only [lawWith, mean_bind, ← ih, mean_const]
  | ask x k ih =>
    simp only [lawWith, mean_bind, ← ih]
    rcases hT : T x with _ | w
    · rw [ro_none _ hT, mean_map]; exact ro_early ν x p T hT fun _ _ _ => rfl
    · rw [ro_some _ hT, mean_pure]

/-! ## Code that the table fixes -/
def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.refl (T : Tab V) : Grows T T := fun _ _ h => h
theorem Grows.trans {T'' : Tab V} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
theorem mem_ro_grows {z : Z} {r : V z × Tab V} (h : r ∈ (ro ν z T).support) : Grows T r.2 ∧ r.2 z = some r.1 := by
  obtain ⟨e, e'⟩ := mem_ro _ h
  refine ⟨fun y o c => ?_, by rw [e, update_self]⟩
  by_cases c' : y = z
  · subst c'; rw [e, update_self, e' o c]
  · rwa [e, update_of_ne c']
theorem run_grows (d : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) d T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun _ _ h _ hr => h.trans (mem_ro_grows hr).1) d (Grows.refl T)
/-- The result of code that draws nothing and finds all its answers in the table. -/
def ev (T : Tab V) : Prog Z V α → Option α
  | .ret a => some a
  | .draw .. => none
  | .ask z k => (T z).bind fun v => ev T (k v)
@[simp] theorem ev_pure (a : α) : ev T (pure a) = some a := rfl
@[simp] theorem ev_call (z : Z) : ev T (call z) = T z := by simp [call, ev]
@[simp] theorem ev_bind (p : Prog Z V α) (f : α → Prog Z V β) : ev T (p >>= f) = (ev T p).bind fun a => ev T (f a) := by
  induction p with
  | ret a => rfl
  | draw => rfl
  | ask z k ih => simp only [Prog.ask_seq, ev, Option.bind_assoc, ih]
@[simp] theorem ev_map (f : α → β) (p : Prog Z V α) : ev T (f <$> p) = (ev T p).map f := by
  rw [← bind_pure_comp, ev_bind]; cases ev T p <;> rfl
theorem ev_run {p : Prog Z V α} {a : α} (h : ev T p = some a) : lawWith (ro ν) p T = .pure (a, T) := by
  induction p with
  | ret b => cases h; rfl
  | draw => cases h
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := Option.bind_eq_some_iff.1 h
    rw [lawWith, ro_some _ e, PMF.pure_bind, ih v h]
theorem ev_grows (g : Grows T T') {p : Prog Z V α} {a : α} (h : ev T p = some a) : ev T' p = some a := by
  induction p with
  | ret b => exact h
  | draw => cases h
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨v, g z v e, ih v h⟩
theorem ev_of_mem {p : Prog Z V α} (n : NoDraw p) : ∀ r ∈ (lawWith (ro ν) p T).support, ev r.2 p = some r.1 := by
  induction p generalizing T with
  | ret b => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw => exact n.elim
  | ask z k ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact Option.bind_eq_some_iff.2 ⟨x.1, run_grows _ _ r hr _ _ (mem_ro_grows hx).2, ih x.1 (n x.1) r hr⟩
theorem ev_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} : ev T (each n f) = some v ↔ ∀ j, ev T (f j) = some (v j) := by
  induction n with
  | zero => exact ⟨fun _ j => j.elim0, fun _ => congrArg some (Subsingleton.elim _ _)⟩
  | succ n ih =>
    simp only [each_succ, ev_bind, ev_pure, Option.bind_eq_some_iff, Option.some.injEq, Fin.forall_fin_succ]
    constructor
    · rintro ⟨a, ha, w, hw, rfl⟩; exact ⟨ha, ih.1 hw⟩
    · rintro ⟨ha, hw⟩; exact ⟨_, ha, fun j => v j.succ, ih.2 hw, Fin.cons_self_tail v⟩
theorem ev_via {ν' : Type} {Z' : Type} {V' : Z' → Type} {T' : Tab V'} {g : (z : Z) → Prog Z' V' (V z)} (h : ∀ z, ev T' (g z) = T z) (p : Prog Z V ν') :
    ev T' (p.via g) = ev T p := by
  induction p with
  | ret a => rfl
  | draw => rfl
  | ask z k ih => simp only [Prog.ask_eq, via_bind, via_call, ev_bind, ev_call, h, ih]
@[simp] theorem ev_obind (x : OptionT (Prog Z V) α) (f : α → OptionT (Prog Z V) β) :
    ev T (x >>= f).run = (ev T x.run).bind fun o => o.elim (some none) fun a => ev T (f a).run := by
  rw [OptionT.run_bind, Option.elimM, ev_bind]
  congr 1; funext o; cases o <;> rfl
@[simp] theorem ev_opure (a : α) : ev T (pure a : OptionT (Prog Z V) α).run = some (some a) := rfl
@[simp] theorem ev_fail : ev T (failure : OptionT (Prog Z V) α).run = some none := rfl
@[simp] theorem ev_need (o : Option α) : ev T (RimeCapped.need o : OptionT (Prog Z V) α).run = some o := rfl
@[simp] theorem ev_test (p : Prop) : ev T (RimeCapped.test p : OptionT (Prog Z V) Unit).run = some (if p then some () else none) := rfl
@[simp] theorem ev_lift (p : Prog Z V α) : ev T (liftM p : OptionT (Prog Z V) α).run = (ev T p).map some := by
  show ev T (p >>= fun a => pure (some a)) = _
  rw [ev_bind]; cases ev T p <;> rfl
@[simp] theorem ev_discard (x : OptionT (Prog Z V) α) : ev T (discard x).run = (ev T x.run).map (·.map fun _ => ()) := by
  show ev T ((fun _ => ()) <$> x).run = _
  rw [← bind_pure_comp, ev_obind]
  rcases ev T x.run with _ | _ | _ <;> rfl
theorem ev_each_congr {Z' : Type} {V' : Z' → Type} {T' : Tab V'} {n : ℕ} {f : Fin n → Prog Z V α} {f' : Fin n → Prog Z' V' α}
    (h : ∀ j, ev T (f j) = ev T' (f' j)) : ev T (each n f) = ev T' (each n f') := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, ev_bind, ev_pure, h 0, ih fun j => h j.succ]
theorem ev_oeach_congr {Z' : Type} {V' : Z' → Type} {T' : Tab V'} {n : ℕ} {f : Fin n → OptionT (Prog Z V) α} {f' : Fin n → OptionT (Prog Z' V') α}
    (h : ∀ j, ev T (f j).run = ev T' (f' j).run) : ev T (each n f).run = ev T' (each n f').run := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, ev_obind, ev_opure, h 0, ih fun j => h j.succ]
theorem ev_oeach {n : ℕ} {f : Fin n → OptionT (Prog Z V) α} {v : Fin n → α} :
    ev T (each n f).run = some (some v) ↔ ∀ j, ev T (f j).run = some (some (v j)) := by
  induction n with
  | zero => exact ⟨fun _ j => j.elim0, fun _ => congrArg (fun w => some (some w)) (Subsingleton.elim _ _)⟩
  | succ n ih =>
    simp only [each_succ, ev_obind, ev_opure, Fin.forall_fin_succ]
    constructor
    · intro h
      rcases e : ev T (f 0).run with _ | _ | a <;> rw [e] at h <;> try cases h
      rcases e' : ev T (each n fun i => f i.succ).run with _ | _ | w <;> simp only [e', Option.bind_some, Option.elim_some, Option.bind_none, Option.elim_none] at h <;>
        cases h
      exact ⟨rfl, ih.1 e'⟩
    · rintro ⟨ha, hw⟩
      simp only [ha, ih.2 hw, Option.bind_some, Option.elim_some]
      exact congrArg (fun w => some (some w)) (Fin.cons_self_tail v)
/-- A loop of tests that the table fixes passes or fails. -/
theorem ev_oeach_some {n : ℕ} {f : Fin n → OptionT (Prog Z V) α} (h : ∀ j, (ev T (f j).run).isSome) : (ev T (each n f).run).isSome := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_ | a, e⟩ := Option.isSome_iff_exists.1 (h 0)
    · simp only [each_succ, ev_obind, e, Option.bind_some, Option.elim_none, Option.isSome_some]
    obtain ⟨_ | w, e'⟩ := Option.isSome_iff_exists.1 (ih fun j => h j.succ) <;>
      simp only [each_succ, ev_obind, e, e', Option.bind_some, Option.elim_none, Option.elim_some, ev_opure, Option.isSome_some]
theorem ev_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) {a : α} (e : ev T p = some a) : P a := by
  induction p with
  | ret b => cases e; exact h
  | draw => cases e
  | ask z k ih => obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 e; exact ih v (h v) e
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw => exact h
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_map {p : Prog Z V α} (f : α → β) (h : NoDraw p) : NoDraw (f <$> p) := noDraw_bind (f := fun a => pure (f a)) h fun _ => trivial
theorem noDraw_via {p : Prog Z V α} {g : (z : Z) → Prog Z' V' (V z)} (h : NoDraw p) (h' : ∀ z, NoDraw (g z)) : NoDraw (p.via g) := by
  induction p with
  | ret a => trivial
  | draw => exact h
  | ask z k ih => exact noDraw_bind (h' z) fun v => ih v (h v)
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ j, NoDraw (f j)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun j => h j.succ) fun _ => trivial

theorem noDraw_obind {p : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : NoDraw p.run) (h' : ∀ a, NoDraw (f a).run) : NoDraw (p >>= f).run := by
  rw [OptionT.run_bind, Option.elimM]
  exact noDraw_bind h fun o => by cases o; exacts [trivial, h' _]
theorem noDraw_need (o : Option α) : NoDraw (RimeCapped.need o : OptionT (Prog Z V) α).run := trivial
theorem noDraw_lift {p : Prog Z V α} (h : NoDraw p) : NoDraw (liftM p : OptionT (Prog Z V) α).run := noDraw_bind h fun _ => trivial
theorem noDraw_oeach {n : ℕ} {f : Fin n → OptionT (Prog Z V) α} (h : ∀ j, NoDraw (f j).run) : NoDraw (each n f).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_obind (h 0) fun _ => noDraw_obind (ih fun j => h j.succ) fun _ => trivial
theorem noDraw_discard {p : OptionT (Prog Z V) α} (h : NoDraw p.run) : NoDraw (discard p).run := by
  show NoDraw ((fun _ => ()) <$> p).run
  rw [← bind_pure_comp]; exact noDraw_obind h fun _ => trivial
theorem noDraw_gives {f : γ → StateT σ (OptionT (Prog Z V)) β} (h : ∀ j s, NoDraw (f j s).run) : ∀ (js : List γ) s, NoDraw ((js.mapM f).run s).run
  | [], _ => trivial
  | j :: js, s => by
    simp only [List.mapM_cons, StateT.run_bind]
    exact noDraw_obind (h j s) fun r => noDraw_obind (noDraw_gives h js r.2) fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {p p' : Prog Z V α} (h : NoDraw p) (h' : NoDraw p') : NoDraw (if c then p else p') := by split <;> assumption

/-! ## One step beside another -/
variable (ν) in
/-- After d and d' on the table T, the results are related or the left one is lost. -/
def Follows (d : Prog Z V α) (d' : Prog Z V β) (T : Tab V) (post : α → β → Tab V → Prop) (dead : α → Prop) : Prop :=
  ∀ (F : α → Prog Z V Prop) (F' : β → Prog Z V Prop), (∀ a b T', post a b T' → worth ν (F a) T' ≤ worth ν (F' b) T') →
    (∀ a T', dead a → worth ν (F a) T' = 0) → worth ν (d >>= F) T ≤ worth ν (d' >>= F') T
variable {d : Prog Z V α} {d' : Prog Z V β} {post : α → β → Tab V → Prop} {dead : α → Prop}
theorem Follows.replay (n : NoDraw d) (h : ∀ a T', Grows T T' → ev T' d = some a → dead a ∨ ∃ b, ev T' d' = some b ∧ post a b T') :
    Follows ν d d' T post dead := fun F F' h1 h2 => by
  rw [worth_bind, worth_idle d (d' >>= F')]
  refine mean_mono _ fun r hr => ?_
  rcases h r.1 r.2 (run_grows _ _ r hr) (ev_of_mem n r hr) with e | ⟨b, e, p⟩
  · rw [h2 _ _ e]; exact zero_le
  · rw [worth_bind, ev_run e, mean_pure]; exact h1 _ _ _ p
theorem Follows.same (c : Prog Z V γ) {f : γ → α} {g : γ → β} {P : γ → Prop} (l : Leaves P c)
    (h : ∀ v T', Grows T T' → P v → dead (f v) ∨ post (f v) (g v) T') : Follows ν (f <$> c) (g <$> c) T post dead := fun F F' h1 h2 => by
  rw [bind_map_left, bind_map_left, worth_bind, worth_bind]
  refine mean_mono _ fun r hr => ?_
  rcases h r.1 r.2 (run_grows _ _ r hr) (lawWith_leaves l _ r hr) with e | p
  · rw [h2 _ _ e]; exact zero_le
  · exact h1 _ _ _ p
/-- Further calls may be made first. -/
theorem Follows.early {e : Prog Z V γ} (n : NoDraw e) (h : ∀ c T', Grows T T' → ev T' e = some c → Follows ν d d' T' post dead) :
    Follows ν d d' T post dead := fun F F' h1 h2 => by
  rw [worth_idle e, worth_idle e (d' >>= F')]
  exact mean_mono _ fun r hr => h r.1 r.2 (run_grows _ _ r hr) (ev_of_mem n r hr) F F' h1 h2
theorem Follows.pure {a : α} {b : β} (h : post a b T) : Follows ν (pure a) (pure b) T post dead := fun F F' h1 _ => h1 a b T h
theorem Follows.lost (l : Leaves dead d) : Follows ν d d' T post dead := fun F F' _ h2 => by
  rw [worth_bind]
  exact (mean_le _ fun r hr => (h2 _ _ (lawWith_leaves l _ r hr)).le).trans zero_le
/-- A whole run. -/
theorem serve_follows {hA : (x : Q) → σ → Prog Z V (R x × σ)} {hB : (x : Q) → τ → Prog Z V (R x × τ)} {Rel : σ → τ → Tab V → Prop} {Bad : σ → Prop}
    (stay : ∀ x s, Bad s → Leaves (fun r => Bad r.2) (hA x s))
    (step : ∀ x s t T, Rel s t T → ¬ Bad s → Follows ν (hA x s) (hB x t) T (fun r r' T' => r.1 = r'.1 ∧ Rel r.2 r'.2 T') fun r => Bad r.2)
    {fin : α × σ → Prog Z V Prop} {fin' : α × τ → Prog Z V Prop} (lost : ∀ a s, Bad s → Leaves (fun b => ¬ b) (fin (a, s)))
    (last : ∀ a s t T, Rel s t T → worth ν (fin (a, s)) T ≤ worth ν (fin' (a, t)) T) (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t T) :
    worth ν (p.serve hA s >>= fin) T ≤ worth ν (p.serve hB t >>= fin') T := by
  have gone (p : Prog Q R α) {s : σ} (b : Bad s) (T : Tab V) : worth ν (p.serve hA s >>= fin) T = 0 :=
    worth_dead (leaves_bind (leaves_mono (leaves_serve (I := Bad) stay p b) fun r hr => lost r.1 r.2 hr)) T
  induction p using Prog.induction_do generalizing s t T with
  | hp a => exact last a s t T hs
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, bind_assoc, worth_sample]
    exact mean_mono _ fun b _ => ih b hs
  | hc x k ih =>
    by_cases b : Bad s
    · rw [gone _ b]; exact zero_le
    simp only [serve_seq, serve_call, bind_assoc]
    exact step x s t T hs b _ _ (fun r r' T' ⟨e, h⟩ => e ▸ ih r.1 h) fun r T' h => gone _ h T'
end

/-! ## Tables that are split or renamed -/
theorem worth_via {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {g : (z : Z) → Prog Z' V' (V z)} (abs : Tab V' → Tab V)
    (e : ∀ z T, (lawWith (ro ν') (g z) T).map (fun r => (r.1, abs r.2)) = ro ν z (abs T)) (p : Prog Z V Prop) (T : Tab V') :
    worth ν' (p.via g) T = worth ν p (abs T) := by
  rw [worth, worth, lawWith_via, ← lawWith_abs abs e, mean_map]
theorem ro_abs {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {abs : Tab V' → Tab V} {z : Z} {z' : Z'} (f : V' z' → V z) (T : Tab V')
    (h1 : abs T z = (T z').map f) (h2 : ∀ v, abs (update T z' (some v)) = update (abs T) z (some (f v))) (h3 : ν z = (ν' z').map f) :
    (lawWith (ro ν') (f <$> call z') T).map (fun r => (r.1, abs r.2)) = ro ν z (abs T) := by
  rw [lawWith_map, lawWith_call]
  rcases c : T z' with _ | v <;> rw [c] at h1
  · rw [ro_none ν' c, ro_none ν h1, h3]
    simp only [PMF.map_comp, comp_def, h2]
  · rw [ro_some ν' c, ro_some ν h1]
    simp only [PMF.pure_map]
/-- The first family of calls inside two. -/
abbrev left (U : W → Type) (z : Z) : Prog (Z ⊕ W) (Two V U) (V z) := call (Sum.inl z)
/-- A host that passes the second family of calls on. -/
def beside (h : (x : Q) → σ → Prog Z V (R x × σ)) : (c : Q ⊕ W) → σ → Prog (Z ⊕ W) (Two V U) (Two R U c × σ)
  | .inl x, s => (h x s).via (left U)
  | .inr w, s => (·, s) <$> call (Sum.inr w)
theorem aside_serve (ω : (w : W) → PMF (U w)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ W) (Two R U) α) (s : σ)
    (fin : α × σ → Prog Z V β) : (aside ω p).serve h s >>= fin = aside ω (p.serve (beside h) s >>= fun r => (fin r).via (left U)) := by
  have still {γ : Type} (d : Prog Z V γ) (T : Tab U) : (d.via (left U)).serve (keeps ω) T = (·, T) <$> d := by
    rw [serve_via]
    conv_rhs => rw [← via_self d]
    rw [← serve_still]
    congr 1
  unfold aside
  generalize (fun _ => none : Tab U) = T
  induction p using Prog.induction_do generalizing s T with
  | hp a => simp [still]
  | hs β l k ih => simpa only [serve_seq, serve_sample, bind_map_left, bind_assoc, map_bind] using congrArg _ (funext fun b => ih b s T)
  | hc x k ih =>
    rcases x with x | w
    · simpa only [serve_seq, serve_call, keeps, beside, bind_map_left, bind_assoc, map_bind, still] using congrArg _ (funext fun r => ih _ _ T)
    · simp only [serve_seq, serve_call, keeps, beside, bind_map_left, bind_assoc, map_bind]
      rcases T w with _ | v
      · simp only [serve_map h ((sample (ω w))), serve_sample, bind_map_left]
        refine congrArg _ (funext fun v => ?_)
        simpa only [serve_seq, map_bind] using ih v s _
      · simpa only [pure_bind, serve_pure, serve_seq, map_bind] using ih v s T
theorem worth_aside (ν : (z : Z) → PMF (V z)) (ω : (w : W) → PMF (U w)) (μ : (z : Z ⊕ W) → PMF (Two V U z)) (h : ∀ z, μ (.inl z) = ν z)
    (h' : ∀ z, μ (.inr z) = ω z) (p : Prog (Z ⊕ W) (Two V U) Prop) : worth ν (aside ω p) (fun _ => none) = worth μ p fun _ => none := by
  have := RimeCapped.lazy_aside ν ω μ h h' p
  rw [RimeCapped.lazy_eq_ro] at this
  have e := congrArg (mean · ind) this
  simpa only [mean_map, worth] using e
theorem pr_aside {W : Type} {U : W → Type} (ω : (w : W) → PMF (U w)) (μ : (z : Bytes ⊕ W) → PMF (Two (fun _ => Out) U z)) (h : ∀ z, μ (.inl z) = unif Out)
    (h' : ∀ z, μ (.inr z) = ω z) (p : Prog (Bytes ⊕ W) (Two (fun _ => Out) U) Prop) : Pr (aside ω p) = (worth μ p fun _ => none).toReal := by
  rw [Pr, law_eq_lazy, RimeCapped.lazy_aside (fun _ => unif Out) ω μ h h', ← mean_ind_true, mean_map]; rfl

/-! ## Facts on results -/
section
variable {Q' : Type} {R' : Q' → Type}
theorem leaves_via {P : α → Prop} {g : (c : Q) → Prog Q' R' (R c)} {p : Prog Q R α} (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask c _ ih => exact leaves_bind (leaves_all (fun r => ih r (h r)) (g c))
theorem leaves_of_map {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves P (f <$> p)) : Leaves (fun a => P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask c _ ih => exact fun b => ih b (h b)
theorem gives_keep {f : γ → StateT σ (OptionT (Prog Q R)) β} {I : σ → Prop} (h : ∀ j s, I s → Yields (fun r => I r.2) (f j s)) :
    ∀ (js : List γ) s, I s → Yields (fun r => I r.2) ((js.mapM f).run s)
  | [], _, e => yields_pure e
  | j :: js, s, e => by
    simp only [List.mapM_cons, StateT.run_bind]
    exact yields_bind (yields_mono (h j s e) fun r e => yields_bind (yields_mono (gives_keep h js r.2 e) fun _ e => yields_pure e))
theorem via_forged (g : (c : Q) → Prog Q' R' (R c)) (h : Bytes → Prog Q R Out) (k : PK) (o : RimeCapped.Forgery) (new) :
    (RimeCapped.forged h k o new).via g = RimeCapped.forged (fun y => (h y).via g) k o new := by
  simp only [RimeCapped.forged, via_bind, via_recompute', via_verify', via_pure]
theorem below_forged (h : Bytes → Prog Q R Out) (k : PK) (o : RimeCapped.Forgery) {new new' : Bytes → Bytes → Prop} {c : Prop}
    (e : ∀ mu y, new mu y → c ∧ new' mu y) : (RimeCapped.forged h k o new).Below ((c ∧ ·) <$> RimeCapped.forged h k o new') := by
  simp only [RimeCapped.forged, map_bind, map_pure]
  exact .right _ fun r => .right _ fun v => .pure fun z => ⟨(e _ _ z.2).1, z.1, (e _ _ z.2).2⟩
theorem dead_forged (h : Bytes → Prog Q R Out) (k : PK) (o : RimeCapped.Forgery) {new : Bytes → Bytes → Prop} (e : ∀ mu y, ¬ new mu y) :
    Leaves (fun b => ¬ b) (RimeCapped.forged h k o new) :=
  leaves_bind (leaves_all (fun _ => leaves_bind (leaves_all (fun _ c => e _ _ c.2) _)) _)
theorem serve_congr_calls {bad : Q → Bool} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, bad x = false → h x s = h' x s) {p : Prog Q R α}
    (c : p.Calls bad 0) (s : σ) : p.serve h s = p.serve h' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left]; exact congrArg _ (funext fun b => ih b (c b) s)
  | hc x f ih =>
    have : bad x = false := by have := c.1; cases b : bad x <;> simp_all
    simp only [serve_seq, serve_call, e x s this]
    exact congrArg _ (funext fun r => ih r.1 (by have := c.2 r.1; rwa [Nat.zero_sub] at this) r.2)
theorem noDraw_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, NoDraw (h x s)) {p : Prog Q R α} (n : NoDraw p) (s : σ) : NoDraw (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw => exact n
  | ask z k ih => exact noDraw_bind (hh z s) fun r => ih r.1 (n r.1) r.2
/-- A list of the calls changes no result. -/
theorem logged (g : (c : Q) → Prog Q' R' (R c)) (p : Prog Q R α) (k : List Q) : Prod.fst <$> p.serve (fun c k => (·, c :: k) <$> g c) k = p.via g := by
  induction p using Prog.induction_do generalizing k with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, ih]
  | hc c f ih => simp only [serve_seq, serve_call, bind_map_left, map_bind, via_bind, via_call, ih]
theorem leaves_logged {P : α → Prop} (g : (c : Q) → Prog Q' R' (R c)) {p : Prog Q R α} (h : Leaves P p) (k : List Q) :
    Leaves (fun r => P r.1) (p.serve (fun c k => (·, c :: k) <$> g c) k) := leaves_of_map (f := Prod.fst) (logged g p k ▸ leaves_via h)
end

/-! ## A union with multiplicity -/
/-- Each true result of p is a true result of at least n of the programs ps. -/
def Covered (n : ℕ) (I : Finset ι) (p : Prog Z V Prop) (ps : ι → Prog Z V Prop) : Prop := ∀ (ν : (z : Z) → PMF (V z)) T,
  n * worth ν p T ≤ ∑ i ∈ I, worth ν (ps i) T
section
variable {n : ℕ} {I : Finset ι}
theorem Covered.bind {P : α → Prop} {d : Prog Z V α} (l : Leaves P d) {f : α → Prog Z V Prop} {fs : ι → α → Prog Z V Prop}
    (h : ∀ a, P a → Covered n I (f a) fun i => fs i a) : Covered n I (d >>= f) fun i => d >>= fs i := fun ν T => by
  simp only [worth_bind]
  rw [← mean_mul, ← mean_sum]
  exact mean_mono _ fun r hr => h r.1 (lawWith_leaves l _ r hr) ν r.2
theorem Covered.pure {P : Prop} {Ps : ι → Prop} (h : P → ∃ S : Finset ι, n ≤ #S ∧ ∀ i ∈ S, i ∈ I ∧ Ps i) : Covered (V := V) n I (pure P) fun i => pure (Ps i) := fun ν T => by
  simp only [worth, mean_lawWith_pure]
  by_cases c : P
  · rw [ind_pos c, mul_one]
    obtain ⟨S, a, b⟩ := h c
    refine le_trans (Nat.cast_le.2 a) (le_trans ?_ (sum_le_sum_of_subset fun i hi => (b i hi).1))
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun i hi => by rw [ind_pos (b i hi).2, Nat.cast_one]
  · rw [ind_neg c, mul_zero]; exact zero_le
theorem Covered.forged (hash : Bytes → Prog Z V Out) (k : PK) (o : RimeCapped.Forgery) {new : Bytes → Bytes → Prop} {news : ι → Bytes → Bytes → Prop}
    (h : ∀ mu x, new mu x → ∃ S : Finset ι, n ≤ #S ∧ ∀ i ∈ S, i ∈ I ∧ news i mu x) : Covered n I (RimeCapped.forged hash k o new) fun i => RimeCapped.forged hash k o (news i) :=
  .bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun r _ => .bind (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun v _ =>
    .pure fun c => let ⟨S, a, b⟩ := h _ _ c.2; ⟨S, a, fun i hi => ⟨(b i hi).1, c.1, (b i hi).2⟩⟩
theorem toReal_covered {x : ℝ≥0∞} {y : ι → ℝ≥0∞} (hy : ∀ i, y i ≤ 1) (h : n * x ≤ ∑ i ∈ I, y i) : (n : ℝ) * x.toReal ≤ ∑ i ∈ I, (y i).toReal := by
  have t (i) : y i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hy i)
  rw [← ENNReal.toReal_sum fun i _ => t i, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => t i) h
end
end EarnedProperties
