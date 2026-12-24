import RobustTools.Statement.Locks
import SeedEngine.Proof.ChainTable
/-! Locks with all strings and notes drawn ahead. The table of the hash is split into a public part and the entries of notes. -/
noncomputable section
namespace RobustTools.Proof.Lock
open Finset Function Classical Common Locking
open scoped ENNReal

/-- One entry of a uniform table may be drawn again. -/
theorem mean_again {ι D : Type} [DecidableEq ι] [Fintype ι] [Fintype D] [Nonempty D] (i : ι) (φ : (ι → D) → ℝ≥0∞) :
    mean (unif (ι → D)) φ = mean (unif D) fun a => mean (unif (ι → D)) fun w => φ (update w i a) := by
  let e : D × (ι → D) ≃ D × (ι → D) := Involutive.toPerm (fun p => (p.2 i, update p.2 i p.1)) fun p => by simp
  have h := mean_unif_equiv e fun p => φ p.2
  rw [mean_unif_prod, mean_unif_prod (fun p : D × (ι → D) => φ p.2)] at h
  simp only [mean_const] at h
  exact h.symm

variable {H : Type} [Fintype H] {S : Locking H} {α β : Type}

instance (priority := high) hashEq : DecidableEq S.Hash := fun a b => propDecidable (a = b)

/-- A string and a digest for each name and holder. -/
abbrev Ahead (S : Locking H) := S.Name × H → S.Seed × S.Dg
abbrev Tb (S : Locking H) := Tab fun _ : S.Hash => S.Dg
abbrev Notes (S : Locking H) := S.Name × H → Option S.Dg
/-- The random oracle as a host. -/
abbrev lazyHash (S : Locking H) : (z : S.Hash) → Tb S → PMF (S.Dg × Tb S) := ro fun _ => unif S.Dg

/-- The notes, who has locked, and the public table. -/
structure Pub (S : Locking H) where (N : Notes S) (L : S.Name → H → Prop) (T : Tb S)

/-- A call on the string of a note gives this note, if `a` says that it holds this string. -/
def hashAt (a : Prop) (N : Notes S) (z : S.Hash) (T : Tb S) : PMF (S.Dg × Tb S) :=
  match N (z.1, z.2.1) with
  | some h => if a then .pure (h, update T z (some h)) else lazyHash S z T
  | none => lazyHash S z T
def hashOn (w : Ahead S) (N : Notes S) (z : S.Hash) (T : Tb S) : PMF (S.Dg × Tb S) := hashAt (z.2.2 = (w (z.1, z.2.1)).1) N z T
/-- The whole table. -/
def view (w : Ahead S) (N : Notes S) (T : Tb S) : Tb S := fun z =>
  match N (z.1, z.2.1) with
  | some h => if z.2.2 = (w (z.1, z.2.1)).1 then some h else T z
  | none => T z
/-- No note that stands has an owner that has not locked. -/
def Clear (p : Pub S) (x : S.Name) (P : Finset H) (notes : H → S.Dg) : Prop := ∀ l ∈ P, p.N (x, l) = some (notes l) → p.L x l
def locking (p : Pub S) (x : S.Name) (j : H) : Pub S := { p with L := fun x' l => p.L x' l ∨ (x' = x ∧ l = j ∧ p.N (x, j) ≠ none) }
def noting (p : Pub S) (x : S.Name) (j : H) (h : S.Dg) : Pub S := { p with N := update p.N (x, j) (some h) }
/-- The steps on strings and digests that are drawn ahead. -/
def host (b : Prop) (w : Ahead S) : (a : S.Act) → Pub S → PMF (a.Ans × Pub S)
  | .hash z, p => (hashOn w p.N z p.T).map fun r => (r.1, { p with T := r.2 })
  | .note x j, p => .pure (if j ∉ S.corrupt ∧ p.N (x, j) = none then
      (some ((p.T (x, j, (w (x, j)).1)).getD (w (x, j)).2), noting p x j ((p.T (x, j, (w (x, j)).1)).getD (w (x, j)).2)) else (none, p))
  | .lock x j, p => .pure ((p.N (x, j)).map fun _ => (w (x, j)).1, locking p x j)
  | .test x P notes pre, p => (lawWith (hashOn w p.N) (opens x notes pre P.toList) p.T).map fun r =>
      (r.1 ∧ (b → Clear p x P notes), { p with T := r.2 })
/-- The state of the steps behind a public state. -/
def behind (p : Pub S) (w : Ahead S) : S.State × Tb S :=
  (⟨fun x j => (p.N (x, j)).map fun h => ((w (x, j)).1, h), p.L⟩, view w p.N p.T)

omit [Fintype H] in
theorem view_other (w : Ahead S) (N : Notes S) (T : Tb S) {z z' : S.Hash} (k : z' ≠ z) (v : Option S.Dg) :
    view w N (update T z v) z' = view w N T z' := by
  have : update T z v z' = T z' := update_of_ne k _ _
  simp only [view, this]

theorem view_hash (w : Ahead S) (N : Notes S) (z : S.Hash) (T : Tb S) :
    (hashOn w N z T).map (fun r => (r.1, view w N r.2)) = lazyHash S z (view w N T) := by
  have miss (e : ∀ T' : Tb S, view w N T' z = T' z) :
      (lazyHash S z T).map (fun r => (r.1, view w N r.2)) = lazyHash S z (view w N T) := by
    cases h : T z with
    | some v => rw [lazyHash, ro_some _ h, ro_some _ ((e T).trans h), PMF.pure_map]
    | none =>
      rw [lazyHash, ro_none _ h, ro_none _ ((e T).trans h), PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun z' => ?_))
      by_cases k : z' = z
      · subst k; simp only [comp_apply, e, update_self]
      · exact (view_other w N T k _).trans (update_of_ne k _ _).symm
  unfold hashOn hashAt
  cases h : N (z.1, z.2.1) with
  | none => exact miss fun _ => by simp only [view, h]
  | some n =>
    by_cases a : z.2.2 = (w (z.1, z.2.1)).1
    · have e (T' : Tb S) : view w N T' z = some n := by simp only [view, h, if_pos a]
      simp only [if_pos a]
      rw [PMF.pure_map, lazyHash, ro_some _ (e T)]
      refine congrArg PMF.pure (Prod.ext rfl (funext fun z' => ?_))
      by_cases k : z' = z
      · subst k; exact (e _).trans (e _).symm
      · exact view_other w N T k _
    · simp only [if_neg a]
      exact miss fun _ => by simp only [view, h, if_neg a]

/-- The entries of `w₀` where a note stands, and those of `w` elsewhere. -/
def merge (N : Notes S) (w₀ w : Ahead S) : Ahead S := fun i => if N i = none then w i else w₀ i

omit [Fintype H] in
theorem view_merge (N : Notes S) (w₀ w : Ahead S) : view (merge N w₀ w) N = view w₀ N := by
  funext T z
  cases h : N (z.1, z.2.1) <;> simp [view, merge, h]

omit [Fintype H] in
theorem hashOn_merge (N : Notes S) (w₀ w : Ahead S) : hashOn (merge N w₀ w) N = hashOn w₀ N := by
  funext z T
  cases h : N (z.1, z.2.1) <;> simp [hashOn, hashAt, merge, h]

/-- The value of a run of the steps. -/
def worth (b : Prop) (F : α → ℝ≥0∞) (A : Prog S.Act Act.Ans α) (u : S.State × Tb S) : ℝ≥0∞ :=
  mean (lawWith (under (lazyHash S) (steps b)) A u) fun r => F r.1
/-- The value of a run on strings drawn ahead. -/
def val (b : Prop) (F : α → ℝ≥0∞) (A : Prog S.Act Act.Ans α) (p : Pub S) (w : Ahead S) : ℝ≥0∞ :=
  mean (lawWith (host b w) A p) fun r => F r.1

theorem behind_note {p : Pub S} {x j} (h : p.N (x, j) = none) (w₀ : Ahead S) (y : S.Seed) (d d' : S.Dg) :
    behind (noting p x j d) (update w₀ (x, j) (y, d')) =
      (⟨update (behind p w₀).1.noted x (update ((behind p w₀).1.noted x) j (some (y, d))), p.L⟩,
        update (view w₀ p.N p.T) (x, j, y) (some d)) := by
  refine Prod.ext ?_ (funext fun z => ?_)
  · simp only [behind, noting, State.mk.injEq, and_true]
    funext x' l
    by_cases k : (x', l) = (x, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      simp
    · rw [update_of_ne k, update_of_ne k]
      by_cases a : x' = x
      · subst a
        rw [update_self, update_of_ne fun e => k (by rw [e])]
      · rw [update_of_ne a]
  · obtain ⟨x', l, y'⟩ := z
    by_cases k : (x', l) = (x, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      by_cases a : y' = y
      · subst a; simp [behind, noting, view]
      · simp [behind, noting, view, a, h]
    · have ne : ((x', l, y') : S.Hash) ≠ (x, j, y) := fun e => k (by simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.1⟩)
      show _ = update (view w₀ p.N p.T) (x, j, y) (some d) (x', l, y')
      rw [update_of_ne ne]
      simp only [behind, noting, view, update_of_ne k]

/-- Strings and digests may be drawn ahead. -/
theorem eager (b : Prop) (F : α → ℝ≥0∞) (A : Prog S.Act Act.Ans α) (p : Pub S) (w₀ : Ahead S) :
    worth b F A (behind p w₀) = mean (unif (Ahead S)) fun w => val b F A p (merge p.N w₀ w) := by
  induction A generalizing p w₀ with
  | ret a => simp only [worth, val, lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [worth, val, lawWith, mean_bind] at ih ⊢
    rw [mean_comm]
    exact mean_congr _ fun a _ => ih a p w₀
  | ask c k ih =>
    have left : worth b F (.ask c k) (behind p w₀) =
        mean (lawWith (lazyHash S) (steps b c (behind p w₀).1) (behind p w₀).2) fun r => worth b F (k r.1.1) (r.1.2, r.2) := by
      simp only [worth, lawWith, mean_bind, under, mean_map]
    have right (w : Ahead S) : val b F (.ask c k) p w = mean (host b w c p) fun r => val b F (k r.1) r.2 w := by
      simp only [val, lawWith, mean_bind]
    rw [left]
    simp only [right]
    cases c with
    | hash z =>
      simp only [steps, host, mean_lawWith_map, lawWith_call, mean_map, hashOn_merge]
      rw [show (behind p w₀).2 = view w₀ p.N p.T from rfl, ← view_hash, mean_map, mean_comm]
      exact mean_congr _ fun r _ => ih r.1 { p with T := r.2 } w₀
    | test x P notes pre =>
      simp only [steps, host, mean_lawWith_map, mean_map, hashOn_merge]
      rw [show (behind p w₀).2 = view w₀ p.N p.T from rfl,
        ← lawWith_abs (h := hashOn w₀ p.N) (view w₀ p.N) (view_hash w₀ p.N), mean_map, mean_comm]
      refine mean_congr _ fun r _ => Eq.trans ?_ (ih _ { p with T := r.2 } w₀)
      have : (∀ l ∈ P, ∀ y, (behind p w₀).1.noted x l = some (y, notes l) → (behind p w₀).1.locked x l) = Clear p x P notes := by
        refine propext (forall₂_congr fun l _ => ?_)
        simp only [behind, Option.map_eq_some_iff, Prod.mk.injEq]
        exact ⟨fun h e => h _ ⟨_, e, rfl, rfl⟩, fun h y ⟨d, e, _, e'⟩ => h (e' ▸ e)⟩
      rw [this]
      rfl
    | lock x j =>
      simp only [steps, host, mean_lawWith_pure, mean_pure]
      have e (w : Ahead S) : ((p.N (x, j)).map fun _ => (merge p.N w₀ w (x, j)).1) = ((behind p w₀).1.noted x j).map (·.1) := by
        cases h : p.N (x, j) <;> simp [behind, merge, h]
      simp only [e]
      refine Eq.trans ?_ (ih _ (locking p x j) w₀)
      congr 3
      funext x' l
      simp [behind, locking]
    | note x j =>
      have e : ((behind p w₀).1.noted x j = none) = (p.N (x, j) = none) := by simp [behind]
      simp only [steps, host, e, mean_pure]
      split_ifs with h
      · simp only [mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure]
        rw [mean_again (x, j), mean_unif_prod]
        refine mean_congr _ fun y _ => ?_
        have m (d : S.Dg) (w : Ahead S) (d' : S.Dg) : merge p.N w₀ (update w (x, j) (y, d)) =
            merge (noting p x j d').N (update w₀ (x, j) (y, d)) w := by
          funext i
          by_cases k : i = (x, j)
          · subst k; simp [merge, noting, h.2]
          · simp [merge, noting, k]
        have m' (d : S.Dg) (w : Ahead S) : merge p.N w₀ (update w (x, j) (y, d)) (x, j) = (y, d) := by simp [merge, h.2]
        have v : (behind p w₀).2 (x, j, y) = p.T (x, j, y) := by simp [behind, view, h.2]
        have back (d d' : S.Dg) : (mean (unif (Ahead S)) fun w =>
            val b F (k (some d')) (noting p x j d') (merge p.N w₀ (update w (x, j) (y, d)))) = _ :=
          (mean_congr _ fun w _ => by rw [m d w d']).trans (ih (some d') (noting p x j d') (update w₀ (x, j) (y, d))).symm
        have m'' (d : S.Dg) (w : Ahead S) : p.T (x, j, (merge p.N w₀ (update w (x, j) (y, d)) (x, j)).1) = p.T (x, j, y) := by rw [m']
        simp only [m'']
        simp only [m']
        refine Eq.trans ?_ (mean_congr _ fun d _ => (back d _).symm)
        simp only [behind_note h.2]
        cases t : p.T (x, j, y) with
        | some d =>
          have same : update (view w₀ p.N p.T) (x, j, y) (some d) = view w₀ p.N p.T := update_eq_self_iff.2 (v.trans t).symm
          rw [lazyHash, ro_some _ (v.trans t), mean_pure]
          simp only [Option.getD_some, mean_const, same]
          rfl
        | none => rw [lazyHash, ro_none _ (v.trans t), mean_map]; rfl
      · rw [mean_lawWith_pure]
        exact ih none p w₀
end RobustTools.Proof.Lock
