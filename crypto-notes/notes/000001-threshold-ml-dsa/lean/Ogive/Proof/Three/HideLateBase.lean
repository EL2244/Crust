import Ogive.Proof.Plan.ThreeHide
import Ogive.Proof.Shared.EvalThree
/-! # The late vault on the box: tables, values and the naming of handles -/
noncomputable section
namespace Ogive
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal

/-! ## A simulation up to states that lose -/
section
variable {I Q α Z σ τ : Type} {R : Q → Type} {V : Z → Type}
theorem val_le_dead {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
    (Rel : σ → τ → Prop) (Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ r s', Dead s' → F (r, s') = 0) → (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) (s : σ) (t : τ) (r : Rel s t) : val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p generalizing s t with
  | ret a => rw [val_ret, val_ret]; exact last a s t r
  | draw q k ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t r
  | ask x k ih => rw [val_ask, val_ask]; exact step x s t _ _ r (fun y s' d => zero _ s' d) fun y s' t' e => ih y s' t' e
theorem on_le_dead [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} {f' : Prog Z V (I × τ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {l' : α → τ → Prog Z V Bool}
    (Rel : ((z : Z) → V z) → σ → τ → Prop) (Dead : σ → Prop)
    (stay : ∀ g x s, Dead s → ∀ r ∈ (fixed g (h x s)).support, Dead r.2) (lost : ∀ g a s, Dead s → fixed g (l a s) true = 0)
    (first : ∀ g F F', (∀ i s t, Rel g s t → F (i, s) ≤ F' (i, t)) → avg (fixed g f) F ≤ avg (fixed g f') F')
    (step : ∀ g x s t F F', Rel g s t → (∀ r s', Dead s' → F (r, s') = 0) → (∀ r s' t', Rel g s' t' → F (r, s') ≤ F' (r, t')) →
      avg (fixed g (h x s)) F ≤ avg (fixed g (h' x t)) F')
    (last : ∀ g a s t, Rel g s t → fixed g (l a s) true ≤ fixed g (l' a t) true) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν f' h' l').chance A := by
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have := lazy_le ν (play f h l A) (play f' h' l' A) (pure false) 1 0 fun g => by
    rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
    simp only [fixed_run, one_mul, add_zero]
    exact (first g _ _ fun i s t r => val_le_dead (Rel g) Dead (stay g) (lost g) (last g) (step g) (A i) s t r).trans le_self_add
  simpa [lazy_pure] using this
theorem fixed_via_of {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) {r : (z : Z) → Prog Z' V' (V z)} (hr : ∀ z, NoDraw (r z)) (p : Prog Z V α) :
    fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show fixed g (r z >>= fun y => (k y).via r) = _
    rw [fixed_bind, fixed_eval g (hr z), PMF.pure_bind]; exact ih _
end

namespace Three.Proof.Hide.Late
open Terms Three.Front
variable {Γ : Setting} {α β : Type} {late : Bool} (G : (box Γ).Table) {s : (box Γ).State}

/-! ## The cells of the late vault among the cells of the box -/
def place : Cell Γ → Cell Γ ⊕ Hd Γ
  | .str pid G x => .inr (.str pid G x) | .cmt pid a K i => .inr (.cmt pid a K i) | .shf pid S d₁ k => .inr (.shf pid S d₁ k)
  | .msk pb S p lb => .inr (.msk pb S p lb) | .bld S pid lb => .inr (.bld S pid lb) | .coins₀ pid G j => .inr (.coins pid G j)
  | .noise₀ pid G j => .inr (.noise pid G j) | z => .inl z
def back : (z : Cell Γ) → Two (box Γ).W (box Γ).V (place z) → z.Ans
  | .str .., y | .cmt .., y | .shf .., y | .msk .., y | .bld .., y | .coins₀ .., y | .noise₀ .., y | .ora _, y | .toss _, y | .num .., y | .fail .., y
  | .coins .., y | .noise _, y | .junk .., y => y
theorem place_inj : Injective (place (Γ := Γ)) := fun z z' e => by
  cases z <;> cases z' <;> simp only [place, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e <;> first | exact e | (cases e; rfl)
def route (z : Cell Γ) : (box Γ).Code z.Ans := back z <$> call (R := Two (box Γ).W (box Γ).V) (place z)
theorem lazy_route (p : L Γ Bool) : lazy (Common.laws (box Γ).ν (box Γ).μ) (p.via route) (fun _ => none) = lazy (Cell.law false) p fun _ => none :=
  Hop.tables.1 _ _ _ _ _ _ _ place back p place_inj fun z => by cases z <;> exact PMF.map_id _
/-- The table of the late vault. -/
def tbl (z : Cell Γ) : z.Ans := back z (G (place z))
theorem fixed_route (p : L Γ α) : fixed G (p.via route) = fixed (tbl G) p := fixed_via_of G (fun _ => noDraw_map _ (noDraw_call _)) p

/-! ## Runs of the small steps -/
@[simp] theorem runs_put (x : (box Γ).Call) : runs late G (put' x) s = Terms.step late G x s := runs_call G x
@[simp] theorem runs_ask (z : Cell Γ) : runs late G (ask z) s = Terms.step late G (.ask z) s := runs_call G _
@[simp] theorem runs_fetch (h : Hd Γ) : runs late G (fetch h) s = Terms.step late G (.get h) s := runs_call G _
theorem runs_enter_cons (h : Hd Γ) (l : List (Hd Γ)) : runs late G (enter (h :: l)) s =
    runs late G (enter l) (if h.Known then s.next (val late G) (.bind h) () else s.next (val late G) (.make h) ()) := by
  rw [enter, runs_bind]
  split_ifs
  · rw [runs_put G (.bind h)]; rfl
  · rw [runs_put G (.make h)]; rfl
theorem written_enter (l : List (Hd Γ)) : (runs late G (enter l) s).2.written = s.written := by
  induction l generalizing s with
  | nil => rfl
  | cons h l ih => rw [runs_enter_cons, ih]; split_ifs <;> simp
theorem mem_made_enter (l : List (Hd Γ)) (d : Hd Γ) : d ∈ (runs late G (enter l) s).2.made ↔ d ∈ l ∨ d ∈ s.made := by
  induction l generalizing s with
  | nil => simp [enter]
  | cons h l ih =>
    rw [runs_enter_cons, ih]
    have : d ∈ (if h ∈ s.made then s.made else h :: s.made) ↔ d = h ∨ d ∈ s.made := by
      split_ifs with m
      exacts [⟨.inr, fun k => k.elim (· ▸ m) id⟩, List.mem_cons]
    split_ifs <;> simp only [State.made_bind, State.made_make, this, List.mem_cons] <;> tauto
theorem now_enter (l : List (Hd Γ)) (z : Cell Γ) : (runs late G (enter l) s).2.now late G z = s.now late G z := State.now_congr (by rw [written_enter])
theorem runs_opens (l : List (Hd Γ)) : runs late G (opens l) s = Terms.step late G (.unlock (· ∈ l)) (runs late G (enter l) s).2 := by
  rw [opens, runs_bind]; exact runs_put G _
theorem mem_made_opens (l : List (Hd Γ)) (d : Hd Γ) : d ∈ (runs late G (opens l) s).2.made ↔ d ∈ l ∨ d ∈ s.made := by
  rw [runs_opens]; exact mem_made_enter G l d
theorem stop_runs (p : X Γ α) (h : s.Stop) : (runs late G p s).2.Stop := runs_inv G (Inv := State.Stop) (fun _ _ k => (k.next _ _ _).1) p h
theorem noDraw_put (x : (box Γ).Call) : NoDraw (put' x) := noDraw_call _
theorem noDraw_enter (l : List (Hd Γ)) : NoDraw (enter l) := by
  induction l with
  | nil => trivial
  | cons h l ih => exact noDraw_bind (noDraw_ite (noDraw_put _) (noDraw_put _)) fun _ => ih
theorem noDraw_opens (l : List (Hd Γ)) : NoDraw (opens l) := noDraw_bind (noDraw_enter l) fun _ => noDraw_put _
theorem noDraw_stop : NoDraw (stop : X Γ Unit) := noDraw_map _ (noDraw_put _)
theorem noDraw_lookX (z : Ora .three Γ) : NoDraw (lookX z) := by
  unfold lookX; split
  · exact noDraw_ite (noDraw_put _) (noDraw_bind (noDraw_enter _) fun _ => noDraw_put _)
  · exact noDraw_ite (noDraw_put _) trivial
  · exact noDraw_bind (noDraw_enter _) fun _ => noDraw_put _
  · exact noDraw_put _
theorem noDraw_tr (c : Sec Γ) : NoDraw (tr c) := by
  have e (l : List (Hd Γ)) {γ : Type} {p : X Γ γ} (h : NoDraw p) : NoDraw (enter l >>= fun _ => p) := noDraw_bind (noDraw_enter l) fun _ => h
  have o (l : List (Hd Γ)) {γ : Type} {p : X Γ γ} (h : NoDraw p) : NoDraw (opens l >>= fun _ => p) := noDraw_bind (noDraw_opens l) fun _ => h
  cases c with
  | look z => exact noDraw_lookX z
  | toss => exact e _ (o _ (noDraw_put _))
  | gated => exact e _ (noDraw_bind (noDraw_put _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_ite trivial (noDraw_put _)) fun _ => trivial)
  | reveal => exact e _ (noDraw_opens _)
  | opening => exact e _ (noDraw_opens _)
  | unmask => exact e _ (o _ (noDraw_each fun _ => noDraw_bind (noDraw_put _) fun _ => noDraw_bind (noDraw_put _) fun _ => trivial))
  | cell => exact noDraw_bind noDraw_stop fun _ => noDraw_put _
  | write => exact noDraw_stop
  | pub => exact noDraw_put _
  | note => exact noDraw_put _
  | _ => exact e _ (noDraw_put _)
variable {G}
/-- A handle that is made and not own shows its value at its point. -/
theorem now_kept (c : s.Sound late G) {h : Hd Γ} (m : h ∈ s.made) (o : ¬ h.own) : s.now late G (h.point (val late G)) = Terms.shows (val late G) h := by
  by_cases k : h ∈ s.shut
  · rw [State.now_of_none fun w => ?_]
    · exact pub_point fun x => o x.2
    · obtain ⟨y, r, -, u, e⟩ := c.written _ w
      exact o ((c.lone h k).2 y r e ▸ u)
  · exact c.opened h m k
/-- After opens each listed handle shows its value, and all other points keep theirs. -/
theorem now_opens (c : s.Calm late G) {l : List (Hd Γ)} (n : ¬ (runs late G (opens l) s).2.Stop) :
    (∀ h ∈ l, (runs late G (opens l) s).2.now late G (h.point (val late G)) = Terms.shows (val late G) h) ∧
    ∀ z, (∀ h ∈ l, Hd.point h (val late G) ≠ z) → (runs late G (opens l) s).2.now late G z = s.now late G z := by
  refine ⟨fun h m => (c.runs _ n).opened h ((mem_made_opens G l h).2 (.inl m)) fun k => ?_, fun z k => ?_⟩
  · rw [runs_opens] at k; simp [m] at k
  · rw [← now_enter (s := s) G l, runs_opens]
    refine State.now_congr (write_off _ fun x r => k x ?_)
    exact (by simpa using (List.mem_filter.1 r).2 : _ ∧ _).1
/-- Entries that all fit f give f at their points. -/
theorem put_spec (w : Written Γ) (E : Entries Γ) (f : (x : Point .three Γ) → x.Ans) (h : ∀ y ∈ E, y.2 = f y.1) (x : Point .three Γ) :
    Front.put w E x = if ∃ y ∈ E, y.1 = x then some (f x) else w x := by
  induction E with
  | nil => simp [Front.put]
  | cons y E ih =>
    have ih := ih fun z m => h z (List.mem_cons_of_mem _ m)
    show update (Front.put w E) y.1 (some y.2) x = _
    by_cases e : x = y.1
    · subst e; rw [update_self, if_pos ⟨y, List.mem_cons_self .., rfl⟩, h y (List.mem_cons_self ..)]
    · rw [update_of_ne e, ih]; simp [Ne.symm e]
end Three.Proof.Hide.Late
end Ogive
