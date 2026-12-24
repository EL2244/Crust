import Graupel.Adaptive.Keygen.Proof.Made.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.KeyLaws
/-! # Keys from the KEM: the layer on two secrets for one capsule -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made.Guess
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat Base)
open RoundsKeyed (Naming)
open Keyed (Keeps keeps_all)
set_option linter.unusedSectionVars false
variable {N n : ℕ} {K₀ : Type} [Inhabited K₀] {κ : Capsule K₀} {Q : Type} {R : Q → Type}

/-! ## Programs under an invariant -/
section
variable {α β γ ι : Type} {P : α → Prop}
theorem bind_same {p : Prog Q R α} (h : Keeps (fun _ => True) P p) {f g : α → Prog Q R β} (e : ∀ a, P a → f a = g a) : p >>= f = p >>= g := by
  show p.bind f = p.bind g
  induction p with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (h.2 r))
theorem fold_keeps {f : α → ι → Prog Q R α} (h : ∀ u i, P u → Keeps (fun _ => True) P (f u i)) (l : List ι) {u} (m : P u) :
    Keeps (fun _ => True) P (l.foldlM f u) := by
  induction l generalizing u with
  | nil => exact m
  | cons i l ih => rw [List.foldlM_cons]; exact (h u i m).bind fun _ => ih
theorem fold_map {f : α → ι → Prog Q R α} {f' : β → ι → Prog Q R β} {g : α → β} (h : ∀ u i, P u → Keeps (fun _ => True) P (f u i))
    (e : ∀ u i, P u → f' (g u) i = g <$> f u i) (l : List ι) {u} (m : P u) : l.foldlM f' (g u) = g <$> l.foldlM f u := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => rw [List.foldlM_cons, List.foldlM_cons, e u i m, bind_map_left, _root_.map_bind]; exact bind_same (h u i m) fun _ => ih
end

/-! ## The fallen parties -/
theorem read_keeps {P : Desk n κ N → Prop} {k : Desk n κ N} (z) (h : ∀ t, P { k with table := t }) :
    Keeps (fun _ => True) (fun r => P r.2) (k.read z : Prog Q R _) := (keeps_all _).map fun _ _ => h _
/-- A name keeps the fallen parties, and it adds at most the cell of its own capsule to the owed ones. -/
theorem name_keeps (cap : Slot N n → κ.CT × K₀) (dec : Seat N → κ.CT → Prog Q R K₀) (j i p y) (k : Desk n κ N) :
    Keeps (fun _ => True) (fun r => r.2.fallen = k.fallen ∧ ∀ e ∈ r.2.owed, e ∈ k.owed ∨ e.1.2 = (j, p, (cap (j, i, p)).1, y))
      (Desk.name cap dec j i p y k) := by
  have other {z : Prog Q R K₀} {l} : Keeps (fun _ => True) (fun r => r.2.fallen = k.fallen ∧ r.2.owed = k.owed)
      (z >>= fun a => k.read (a, l)) := (keeps_all _).bind fun _ _ => read_keeps (P := fun x => x.fallen = k.fallen ∧ x.owed = k.owed) _ fun _ => ⟨rfl, rfl⟩
  unfold Desk.name
  refine .ite (fun _ => other.bind fun a e => Keeps.bind (read_keeps (P := fun x => x.fallen = a.2.fallen ∧ x.owed = a.2.owed) _ fun _ => ⟨rfl, rfl⟩)
    fun a' e' => ⟨e'.1.trans e.1, fun x m => .inl (e.2 ▸ e'.2 ▸ m)⟩) fun _ => ?_
  dsimp only
  cases k.numbers _
  · exact other.bind fun a e => ⟨e.1, fun x m => (List.mem_cons.1 m).elim (fun q => .inr (q ▸ rfl)) .inl⟩
  · exact ⟨rfl, fun _ => .inl⟩

/-! ## One secret in place of another -/
variable (base : Slot N n → κ.CT × K₀) (s : Slot N n) (y₀ : κ.CT)
/-- The capsules with the secret u at s. -/
def capAt (u : K₀) : Slot N n → κ.CT × K₀ := update base s (y₀, u)
/-- The label names the capsule s. -/
def Named (l : Label κ N) : Prop := l.2.1 = s.2.2 ∧ l.2.2.1 = y₀
/-- No other capsule for the same party is equal. -/
def Alone : Prop := ∀ x : Slot N n, x.2.2 = s.2.2 → (capAt base s y₀ default x).1 = y₀ → x = s
variable {base s y₀}
theorem cap_fst (u x) : (capAt base s y₀ u x).1 = (capAt base s y₀ default x).1 := by
  unfold capAt; by_cases e : x = s
  · rw [e, update_self, update_self]
  · rw [update_of_ne e, update_of_ne e]
theorem cap_self (u) : capAt base s y₀ u s = (y₀, u) := update_self ..
theorem cap_ne {x} (e : x ≠ s) (u) : capAt base s y₀ u x = capAt base s y₀ default x := by
  unfold capAt; rw [update_of_ne e, update_of_ne e]
theorem slot_same (u p y) : slotOf (capAt base s y₀ u) p y = slotOf (capAt base s y₀ default) p y := by
  have e := congrArg (fun f : Slot N n → κ.CT => slotOf (κ := κ) (fun x => (f x, default)) p y) (funext (cap_fst (base := base) (s := s) (y₀ := y₀) u))
  exact e
theorem slot_spec {cap : Slot N n → κ.CT × K₀} {p y x} (e : slotOf cap p y = some x) : x.2.2 = p ∧ (cap x).1 = y := by
  unfold slotOf at e
  split_ifs at e with m
  cases e; exact m.choose_spec
theorem slot_none {cap : Slot N n → κ.CT × K₀} {p y} (e : slotOf cap p y = none) (x : Slot N n) : ¬ (x.2.2 = p ∧ (cap x).1 = y) := fun m => by
  unfold slotOf at e
  rw [dif_pos ⟨x, m⟩] at e; cases e
variable (s y₀) in
/-- The table for the secret u, from the table t for the default secret and the public values B at this secret. -/
def shifted (u : K₀) (B : Label κ N → Option Key) (t : K₀ × Label κ N → Option Key) (z : K₀ × Label κ N) : Option Key :=
  if Named s y₀ z.2 then if z.1 = u then t (default, z.2) else if z.1 = default then B z.2 else t z else t z
variable (s y₀) in
def moved (u : K₀) (e : (K₀ × Label κ N) × Fin (2 * n + 1) × Key) : (K₀ × Label κ N) × Fin (2 * n + 1) × Key :=
  if Named s y₀ e.1.2 then ((u, e.1.2), e.2) else e
variable (s y₀) in
def turned (u : K₀) (B : Label κ N → Option Key) (k : Desk n κ N) : Desk n κ N :=
  { k with table := shifted s y₀ u B k.table, owed := k.owed.map (moved s y₀ u) }
variable {u : K₀} {B : Label κ N → Option Key}
theorem moved_label (e) : (moved s y₀ u e).1.2 = e.1.2 := by unfold moved; split_ifs <;> rfl
theorem shifted_plain {z : K₀ × Label κ N} (h : ¬ Named s y₀ z.2) (t v) :
    shifted s y₀ u B (update t z v) = update (shifted s y₀ u B t) z v := funext fun x => by
  by_cases e : x = z
  · rw [e, update_self, shifted, if_neg h, update_self]
  · rw [update_of_ne e]; unfold shifted
    by_cases m : Named s y₀ x.2
    · rw [if_pos m, if_pos m, update_of_ne e, update_of_ne fun q => h (by rw [← q]; exact m)]
    · rw [if_neg m, if_neg m, update_of_ne e]
theorem shifted_hidden {l} (h : Named s y₀ l) (t v) :
    shifted s y₀ u B (update t (default, l) v) = update (shifted s y₀ u B t) (u, l) v := funext fun x => by
  by_cases e : x = (u, l)
  · rw [e, update_self, shifted, if_pos h, if_pos rfl, update_self]
  · rw [update_of_ne e]; unfold shifted
    split_ifs with a b d
    · exact update_of_ne (fun q => e (Prod.ext b (Prod.mk.inj q).2)) ..
    · rfl
    · exact update_of_ne (fun q => d (congrArg Prod.fst q)) ..
    · exact update_of_ne (fun q => a (by rw [q]; exact h)) ..
theorem shifted_other {a l} (h : Named s y₀ l) (ne : a ≠ u) (ne' : a ≠ default) (t v) :
    shifted s y₀ u B (update t (a, l) v) = update (shifted s y₀ u B t) (a, l) v := funext fun x => by
  by_cases e : x = (a, l)
  · rw [e, update_self, shifted, if_pos h, if_neg ne, if_neg ne', update_self]
  · rw [update_of_ne e]; unfold shifted
    split_ifs
    exacts [update_of_ne (fun q => ne' (Prod.mk.inj q).1.symm) .., rfl, update_of_ne e .., update_of_ne e ..]
theorem shifted_side {l} (h : Named s y₀ l) (ne : default ≠ u) (t v) :
    shifted s y₀ u (update B l v) t = update (shifted s y₀ u B t) (default, l) v := funext fun x => by
  by_cases e : x = (default, l)
  · rw [e, update_self, shifted, if_pos h, if_neg ne, if_pos rfl, update_self]
  · rw [update_of_ne e]; unfold shifted
    split_ifs with a b d
    exacts [rfl, update_of_ne (fun q => e (Prod.ext d q)) .., rfl, rfl]
/-- Two reads that find the same value and whose writes match. -/
theorem read_like {k : Desk n κ N} {z z'} (same : shifted s y₀ u B k.table z' = k.table z)
    (put : ∀ v, shifted s y₀ u B (update k.table z v) = update (shifted s y₀ u B k.table) z' v) :
    ((turned s y₀ u B k).read z' : Prog Q R _) = (fun r => (r.1, turned s y₀ u B r.2)) <$> k.read z := by
  unfold Desk.read Suite.lookup
  rw [show (turned s y₀ u B k).table z' = k.table z from same]
  cases k.table z
  · simp only [Functor.map_map, turned]
    refine congrArg (· <$> _) (funext fun a => ?_)
    congr 2
    convert (put a).symm
  · rfl
theorem read_plain {k : Desk n κ N} {z : K₀ × Label κ N} (h : ¬ Named s y₀ z.2) :
    ((turned s y₀ u B k).read z : Prog Q R _) = (fun r => (r.1, turned s y₀ u B r.2)) <$> k.read z :=
  read_like (if_neg h) (shifted_plain h _)
theorem read_hidden {k : Desk n κ N} {l} (h : Named s y₀ l) :
    ((turned s y₀ u B k).read (u, l) : Prog Q R _) = (fun r => (r.1, turned s y₀ u B r.2)) <$> k.read (default, l) :=
  read_like ((if_pos h).trans (if_pos rfl)) (shifted_hidden h _)
variable (s y₀) in
/-- Both parties of s are honest, and each owed cell that names s is that of its sender. -/
def Open (k : Desk n κ N) : Prop := s.1.party ∉ k.fallen ∧ s.2.2.party ∉ k.fallen ∧ ∀ e ∈ k.owed, Named s y₀ e.1.2 → e.1.2.1 = s.1
variable (alone : Alone base s y₀)
include alone
theorem named_own {j i p y} (h : Named s y₀ (j, p, (capAt base s y₀ default (j, i, p)).1, y)) : (j, i, p) = s := alone _ h.1 h.2
theorem name_open (dec : Seat N → κ.CT → Prog Q R K₀) (j i p y) {k : Desk n κ N} (o : Open s y₀ k) :
    Keeps (fun _ => True) (fun r => Open s y₀ r.2) (Desk.name (capAt base s y₀ default) dec j i p y k) :=
  (name_keeps _ dec j i p y k).mono fun _ e => ⟨e.1 ▸ o.1, e.1 ▸ o.2.1, fun x m h => (e.2 x m).elim (o.2.2 x · h) fun q => by
    rw [q] at h ⊢; exact congrArg Prod.fst (named_own alone h)⟩
theorem name_turned (dec : Seat N → κ.CT → Prog Q R K₀) (j i p y) {k : Desk n κ N} (o : Open s y₀ k) :
    Desk.name (capAt base s y₀ u) dec j i p y (turned s y₀ u B k) =
      (fun r => (r.1, turned s y₀ u B r.2)) <$> Desk.name (capAt base s y₀ default) dec j i p y k := by
  have other (x) : ((slotOf (capAt base s y₀ u) j y).elim (dec j y) (fun z => pure (capAt base s y₀ u z).2) >>= fun a =>
      (turned s y₀ u B k).read (a, p, j, y, x)) = (fun r => (r.1, turned s y₀ u B r.2)) <$>
      ((slotOf (capAt base s y₀ default) j y).elim (dec j y) (fun z => pure (capAt base s y₀ default z).2) >>= fun a => k.read (a, p, j, y, x)) := by
    rw [slot_same, _root_.map_bind]
    rcases e : slotOf (capAt base s y₀ default) j y with _ | z
    · exact congrArg _ (funext fun a => read_plain fun h => slot_none e s ⟨h.1.symm, by rw [cap_self]; exact h.2.symm⟩)
    · have sp := slot_spec e
      simp only [Option.elim, pure_bind]
      by_cases q : z = s
      · subst q; rw [cap_self] at sp; rw [cap_self, cap_self]; exact read_hidden ⟨sp.1.symm, sp.2.symm⟩
      · rw [cap_ne q]; exact read_plain fun h => q (alone z (sp.1.trans h.1) (sp.2.trans h.2))
  unfold Desk.name
  dsimp only
  rw [cap_fst u (j, i, p), other]
  show (if p.party ∈ k.fallen then _ else (k.numbers _).elim _ _) = _
  generalize ((slotOf (capAt base s y₀ default) j y).elim (dec j y) (fun z => pure (capAt base s y₀ default z).2) >>= fun a =>
    k.read (a, p, j, y, (capAt base s y₀ default (j, i, p)).1)) = X
  by_cases f : p.party ∈ k.fallen
  · have ne : (j, i, p) ≠ s := fun q => o.2.1 (q ▸ f)
    rw [if_pos f, if_pos f, cap_ne ne, bind_map_left, _root_.map_bind]
    refine congrArg (X >>= ·) (funext fun a => ?_)
    rw [read_plain fun h => ne (named_own alone h), bind_map_left, _root_.map_bind]; rfl
  rw [if_neg f, if_neg f]
  cases k.numbers _
  swap; · rfl
  rw [Option.elim_none, Option.elim_none, bind_map_left, _root_.map_bind]
  refine congrArg (X >>= ·) (funext fun a => ?_)
  have e (z) : ((((capAt base s y₀ u (j, i, p)).2, j, p, (capAt base s y₀ default (j, i, p)).1, y), z) : _ × Fin (2 * n + 1) × Key) =
      moved s y₀ u (((capAt base s y₀ default (j, i, p)).2, j, p, (capAt base s y₀ default (j, i, p)).1, y), z) := by
    unfold moved
    by_cases q : (j, i, p) = s
    · rw [if_pos (by rw [q, cap_self]; exact ⟨congrArg (·.2.2) q, rfl⟩), q, cap_self]
    · rw [if_neg fun h => q (named_own alone h), cap_ne q]
  rw [e]; rfl
omit alone in
theorem fall_turned {k : Desk n κ N} (o : Open s y₀ k) {j : Seat N} (a : j ≠ s.1) (b : j ≠ s.2.2) (K) :
    (turned s y₀ u B k).fall j K = turned s y₀ u B (k.fall j K) := by
  have fold (l : List ((K₀ × Label κ N) × Fin (2 * n + 1) × Key)) (h : ∀ e ∈ l, ¬ Named s y₀ e.1.2) (f : _ → Option Key) (t) :
      (l.map (moved s y₀ u)).foldl (fun t y => update t y.1 (f y)) (shifted s y₀ u B t) = shifted s y₀ u B (l.foldl (fun t y => update t y.1 (f y)) t) := by
    induction l generalizing t with
    | nil => rfl
    | cons e l ih =>
      have m := h e List.mem_cons_self
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, show moved s y₀ u e = e from if_neg m, ← shifted_plain m]
      exact ih (fun x q => h x (List.mem_cons_of_mem _ q)) _
  simp only [Desk.fall, turned, List.filter_map, Function.comp_def, moved_label]
  congr 1
  refine fold _ (fun e m h => ?_) _ _
  obtain ⟨m, q⟩ := List.mem_filter.1 m
  rcases of_decide_eq_true q with q | q
  exacts [a (q.symm.trans (o.2.2 e m h)), b (q.symm.trans h.1)]
omit alone in
theorem fall_open {k : Desk n κ N} (o : Open s y₀ k) {j : Seat N} (a : j.party ≠ s.1.party) (b : j.party ≠ s.2.2.party) (K) :
    Open s y₀ (k.fall j K) :=
  ⟨fun m => (mem_insert.1 m).elim (fun q => a q.symm) o.1, fun m => (mem_insert.1 m).elim (fun q => b q.symm) o.2.1,
    fun e m => o.2.2 e (List.mem_filter.1 m).1⟩
end Graupel.Adaptive.Keygen.Made.Guess
