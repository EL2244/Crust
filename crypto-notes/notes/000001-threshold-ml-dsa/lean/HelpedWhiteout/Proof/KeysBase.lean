import Common.Hops.Main
import Common.Tools.Mean
import Common.Tools.Prog
/-! # One value for each handle of a list, and programs at fixed tables -/
noncomputable section
namespace HelpedWhiteout.Keys
open Common Common.Hop Classical Function
open scoped ENNReal
variable {Q Q' Z H N α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-! ## Fixed tables -/
theorem val_map {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → ℝ≥0∞} (φ : σ → τ)
    (e : ∀ x s, h' x (φ s) = (h x s).map fun r => (r.1, φ r.2)) (p : Prog Q R α) (s : σ) :
    val h' (fun a _ => fin a) p (φ s) = val h (fun a _ => fin a) p s := by
  induction p generalizing s with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => rw [val_ask, val_ask, e, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fixed_via (g : (z : Z) → V z) {r : (x : Q) → Prog Z V (R x)} {γ : (x : Q) → R x} (e : ∀ x, fixed g (r x) = .pure (γ x))
    (p : Prog Q R α) : fixed g (p.via r) = fixed γ p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (r x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_through (g : (z : Z) → V z) {r : (x : Q) → Prog Q' R' (R x)} {h : (y : Q') → τ → Prog Z V (R' y × τ)} {t : τ}
    {γ : (x : Q) → R x} (e : ∀ x, fixed g ((r x).serve h t) = .pure (γ x, t)) (p : Prog Q R α) :
    fixed g ((p.via r).serve h t) = (fixed γ p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    rw [Prog.ask_eq, Common.via_bind, via_call, serve_seq, fixed_bind, e, PMF.pure_bind]
    exact ih _
theorem lazy_mono [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add

/-! ## Points that a program does not call -/
theorem free_via {c : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Law.Calls c (r x) 0) (p : Prog Q R α) :
    Law.Calls c (p.via r) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact calls_add (p := r x) (m := 0) (h x) ih
theorem lazy_skip (ν : (z : Z) → PMF (V z)) {c : Z → Bool} {p : Prog Z V α} (h : Law.Calls c p 0) {T T' : Tab V}
    (e : ∀ z, ¬ c z → T z = T' z) : lazy ν p T = lazy ν p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih =>
    refine ext_mean fun φ => ?_
    rw [lazy_draw, lazy_draw, mean_bind, mean_bind]
    exact mean_congr _ fun b hb => by rw [ih b (h b hb) e]
  | ask x k ih =>
    have n : ¬ c x := fun u => by simpa [u] using h.1
    have a (v) : Law.Calls c (k v) 0 := by simpa using h.2 v
    cases u : T x with
    | some v => rw [lazy_ask_some k u, lazy_ask_some k ((e x n).symm.trans u)]; exact ih v (a v) e
    | none =>
      rw [lazy_ask_none k u, lazy_ask_none k ((e x n).symm.trans u)]
      refine congrArg _ (funext fun v => ih v (a v) fun z hz => ?_)
      by_cases b : z = x
      · subst b; simp
      · simpa [update_of_ne b] using e z hz

/-! ## One value for each handle -/
variable [Zero N] [DecidableEq H]
def gather (c : H → Prog Q R N) : List H → Prog Q R (H → N)
  | [] => pure 0
  | e :: l => c e >>= fun n => (update · e n) <$> gather c l
def mask (l : List H) (key : H → N) : H → N := fun e => if e ∈ l then key e else 0
theorem mask_cons (e : H) (l : List H) (key : H → N) (n : N) : mask (e :: l) (update key e n) = update (mask l key) e n := by
  funext a
  by_cases b : a = e
  · subst b; simp [mask]
  · simp [mask, b]
theorem free_gather {o : Q → Bool} {c : H → Prog Q R N} (h : ∀ e, Law.Calls o (c e) 0) (l : List H) : Law.Calls o (gather c l) 0 := by
  induction l with
  | nil => trivial
  | cons e l ih => exact calls_add (m := 0) (h e) fun _ => Law.calls_map.2 ih
theorem fixed_gather (g : (z : Z) → V z) {c : H → Prog Z V N} {v : H → N} (e : ∀ a, fixed g (c a) = .pure (v a)) (l : List H) :
    fixed g (gather c l) = .pure (mask l v) := by
  induction l with
  | nil => exact congrArg PMF.pure (funext fun a => by simp [mask])
  | cons a l ih => rw [gather, fixed_bind, e, PMF.pure_bind, fixed_map, ih, PMF.pure_map, ← mask_cons, update_eq_self]
theorem gather_read (g : (z : Z) → V z) {c : H → Prog Q R N} {h : (y : Q) → τ → Prog Z V (R y × τ)} {t : τ} {v : H → N}
    (e : ∀ a, fixed g ((c a).serve h t) = .pure (v a, t)) (l : List H) : fixed g ((gather c l).serve h t) = .pure (mask l v, t) := by
  induction l with
  | nil => exact congrArg (fun m => PMF.pure (m, t)) (funext fun a => by simp [mask])
  | cons a l ih =>
    rw [gather, serve_seq, fixed_bind, e, PMF.pure_bind, serve_map, fixed_map, ih, PMF.pure_map, ← mask_cons, update_eq_self]
variable [Fintype N] [Fintype H]
theorem mean_update (e : H) (φ : (H → N) → ℝ≥0∞) :
    mean (unif (H → N)) φ = mean (unif N) fun n => mean (unif (H → N)) fun key => φ (update key e n) := by
  let u : N × (H → N) ≃ N × (H → N) := ⟨fun p => (p.2 e, update p.2 e p.1), fun p => (p.2 e, update p.2 e p.1),
    fun p => by simp, fun p => by simp⟩
  rw [← mean_unif_prod fun p : N × (H → N) => φ (update p.2 e p.1)]
  exact ((mean_unif_equiv u fun p => φ p.2).trans ((mean_unif_prod _).trans (mean_const _ (mean _ φ)))).symm
/-- Each call draws a new value and appends it to the host's list. -/
theorem gather_new (g : (z : Z) → V z) {c : H → Prog Q R N} {h : (y : Q) → List (H × N) → Prog Z V (R y × List (H × N))}
    (new : ∀ a s, (∀ p ∈ s, p.1 ≠ a) → fixed g ((c a).serve h s) = (unif N).map fun n => (n, s ++ [(a, n)]))
    {l : List H} (nd : l.Nodup) (s : List (H × N)) (hs : ∀ p ∈ s, p.1 ∉ l) :
    fixed g ((gather c l).serve h s) = (unif (H → N)).map fun key => (mask l key, s ++ l.map fun a => (a, key a)) := by
  induction l generalizing s with
  | nil =>
    refine ext_mean fun φ => ?_
    have e (key : H → N) : mask [] key = 0 := funext fun a => by simp [mask]
    simp only [mean_map, e, List.map_nil, List.append_nil, mean_const]
    exact mean_pure ..
  | cons a l ih =>
    refine ext_mean fun φ => ?_
    have n := List.nodup_cons.1 nd
    rw [gather, serve_seq, fixed_bind, new a s fun p m e => hs p m (e ▸ List.mem_cons_self), mean_bind, mean_map, mean_map, mean_update a]
    refine mean_congr _ fun v _ => ?_
    rw [serve_map, fixed_map, ih n.2 _ fun p m => ?_, mean_map, mean_map]
    · refine mean_congr _ fun key _ => ?_
      rw [mask_cons, List.map_cons, update_self, List.append_assoc, List.singleton_append,
        List.map_congr_left (l := l) (f := fun b => (b, update key a v b)) (g := fun b => (b, key b))
          fun b m => by rw [update_of_ne fun e : b = a => n.1 (e ▸ m)]]
    · rcases List.mem_append.1 m with m | m
      · exact fun u => hs p m (List.mem_cons_of_mem _ u)
      · rw [List.mem_singleton.1 m]; exact n.1
/-- Reads of new points that nothing reads again are draws. -/
theorem lazy_gather (ν : (z : Z) → PMF (V z)) {o : Z → Bool} (pt : H → Z) (m : (a : H) → V (pt a) → N) (inj : Injective pt)
    (mark : ∀ a, o (pt a)) (law : ∀ a, (ν (pt a)).map (m a) = unif N) {l : List H} (nd : l.Nodup) (k : (H → N) → Prog Z V α)
    (free : ∀ key, Law.Calls o (k key) 0) (T : Tab V) (new : ∀ a ∈ l, T (pt a) = none) (rest : ∀ z, ¬ o z → T z = none) :
    lazy ν (gather (fun a => m a <$> call (pt a)) l >>= k) T = (unif (H → N)).bind fun key => lazy ν (k (mask l key)) fun _ => none := by
  induction l generalizing k T with
  | nil =>
    have e (key : H → N) : mask [] key = 0 := funext fun a => by simp [mask]
    simp only [e, PMF.bind_const]
    exact lazy_skip ν (free 0) rest
  | cons a l ih =>
    have n := List.nodup_cons.1 nd
    refine ext_mean fun φ => ?_
    rw [gather, LawfulMonad.bind_assoc, bind_map_left, ← Prog.ask_eq, lazy_ask_none _ (new a List.mem_cons_self), mean_bind, mean_bind,
      mean_update a, ← law a, mean_map]
    refine mean_congr _ fun v _ => ?_
    rw [bind_map_left, ih n.2 _ (fun _ => free _) _ (fun b u => ?_) fun z u => ?_, mean_bind]
    · simp only [mask_cons]
    · rw [update_of_ne fun e : pt b = pt a => n.1 (inj e ▸ u)]; exact new b (List.mem_cons_of_mem _ u)
    · rw [update_of_ne fun e : z = pt a => u (e ▸ mark a)]; exact rest z u
end HelpedWhiteout.Keys
