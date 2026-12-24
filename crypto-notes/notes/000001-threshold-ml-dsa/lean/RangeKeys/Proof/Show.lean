import RangeKeys.Proof.Frame
import Common.Tools.Ring
/-! # The reduction's code at fixed tables, where no session is the signer's

At fixed values of all oracles, the only draws left are the openings of lots that are shown. They may be drawn in any
order. -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α β : Type}

/-- Shows the lot `e` with its pad, unless it is shown. -/
def showP (pad : Label G → Cover G) (e : Label G) (u : Shown G) : PMF (Shown G) :=
  if u e = none then (unif Op).map fun op => update u e (some (op, pad e)) else .pure u
def showAll (pad : Label G → Cover G) : List (Label G) → Shown G → PMF (Shown G)
  | [], u => .pure u
  | e :: l, u => (showP pad e u).bind (showAll pad l)
/-- The opening of a shown lot. -/
def nameIn (u : Shown G) (e : Label G) : Op := (u e).elim 0 (·.1)
variable {pad : Label G → Cover G}
theorem showP_comm (e e' : Label G) (u : Shown G) :
    (showP pad e u).bind (showP pad e') = (showP pad e' u).bind (showP pad e) := by
  by_cases c : e = e'
  · rw [c]
  have c' : e' ≠ e := Ne.symm c
  by_cases h : u e = none <;> by_cases h' : u e' = none <;>
    simp only [showP, h, h', if_true, if_false, PMF.bind_map, PMF.pure_bind, Function.comp_def, update_of_ne c, update_of_ne c']
  · simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]; simp only [update_comm c]
  · rfl
  · rfl
theorem showAll_perm {l l' : List (Label G)} (h : l.Perm l') (u : Shown G) : showAll pad l u = showAll pad l' u := by
  induction h generalizing u with
  | nil => rfl
  | cons e _ ih => exact congrArg _ (funext ih)
  | swap e e' l => simp only [showAll, ← PMF.bind_bind]; rw [showP_comm]
  | trans _ _ ih ih' => exact (ih u).trans (ih' u)
theorem showAll_append (l l' : List (Label G)) (u : Shown G) :
    showAll pad (l ++ l') u = (showAll pad l u).bind (showAll pad l') := by
  induction l generalizing u with
  | nil => exact (PMF.pure_bind _ _).symm
  | cons e l ih => simp only [List.cons_append, showAll, PMF.bind_bind]; exact congrArg _ (funext ih)
theorem showAll_one (e : Label G) (u : Shown G) : showAll pad [e] u = showP pad e u := PMF.bind_pure _
theorem showP_stays {e e' : Label G} {u u' : Shown G} {y} (h : u' ∈ (showP pad e u).support) (hy : u e' = some y) :
    u' e' = some y := by
  unfold showP at h; split at h
  · obtain ⟨op, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    rename_i c; exact update_stays c _ _ _ hy
  · rwa [(PMF.mem_support_pure_iff _ _).1 h]
theorem showP_shown {e : Label G} {u u' : Shown G} (h : u' ∈ (showP pad e u).support) : ∃ y, u' e = some y := by
  unfold showP at h; split at h
  · obtain ⟨op, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; exact ⟨_, update_self ..⟩
  · rename_i c; rw [(PMF.mem_support_pure_iff _ _).1 h]; exact Option.ne_none_iff_exists'.1 c
theorem showAll_stays {l : List (Label G)} {e' : Label G} {u u' : Shown G} {y} (h : u' ∈ (showAll pad l u).support)
    (hy : u e' = some y) : u' e' = some y := by
  induction l generalizing u with
  | nil => rwa [(PMF.mem_support_pure_iff _ _).1 h]
  | cons e l ih => obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih h (showP_stays hv hy)

/-- The lots at the places that `c` does not leave out, in order. -/
def listed : {n : ℕ} → (Fin n → Prop) → (Fin n → Label G) → List (Label G)
  | 0, _, _ => []
  | _ + 1, c, e => (if c 0 then [] else [e 0]) ++ listed (fun i => c i.succ) fun i => e i.succ
theorem listed_perm {n : ℕ} (c : Fin n → Prop) (e : Fin n → Label G) (j : Fin n) (hj : ¬ c j) :
    (listed (fun i => c i ∨ i = j) e ++ [e j]).Perm (listed c e) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp only [listed, or_true, if_true, List.nil_append, hj, if_false, Fin.succ_ne_zero, or_false]
      exact List.perm_append_comm
    · simp only [listed, (Fin.succ_ne_zero j).symm, or_false, Fin.succ_inj, List.append_assoc]
      exact (ih _ _ j hj).append_left _

/-! ## Code at fixed tables -/
variable (g : (y : ToSigner G ⊕ Own G) → Two ShortLived.Move.Reply Own.Ans y)
/-- The distribution of the result and the lots shown. -/
def sem (p : Sim G α) (u : Shown G) : PMF (α × Shown G) := fixed g (p u)
theorem sem_pure (a : α) (u) : sem g (pure a) u = .pure (a, u) := rfl
theorem sem_bind (p : Sim G α) (f : α → Sim G β) (u) : sem g (p >>= f) u = (sem g p u).bind fun r => sem g (f r.1) r.2 :=
  Hop.fixed_bind g (p u) _
theorem sem_map (f : α → β) (p : Sim G α) (u) : sem g (f <$> p) u = (sem g p u).map fun r => (f r.1, r.2) :=
  Hop.fixed_bind g (p u) _
theorem sem_discard (p : Sim G α) (u) : sem g (discard p) u = (sem g p u).map fun r => ((), r.2) := sem_map g (fun _ => ()) p u
theorem sem_own (z : Own G) (u) : sem g (own z) u = .pure (g (.inr z), u) := rfl
theorem sem_signer (m : ToSigner G) (u) : sem g (signer m) u = .pure (g (.inl m), u) := rfl
theorem sem_get (u) : sem g (get : Sim G _) u = .pure (u, u) := rfl
theorem sem_ite (c : Prop) [Decidable c] (p p' : Sim G α) (u) :
    sem g (if c then p else p') u = if c then sem g p u else sem g p' u := by split <;> rfl
theorem sem_each_pure {n : ℕ} {f : Fin n → Sim G α} {v : Fin n → α} {u} (h : ∀ i, sem g (f i) u = .pure (v i, u)) :
    sem g (each n f) u = .pure (v, u) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, sem_bind, h, PMF.pure_bind, sem_bind, ih (v := fun i => v i.succ) fun i => h i.succ, PMF.pure_bind, sem_pure]
    exact congrArg (fun x => PMF.pure (x, u)) (Fin.cons_self_tail v)
def sealOf (e : Label G) : Dig × Cover G := g (.inr (.sealed e))
def pointsOf (e : Label G) : Fin G.f → Dealt := g (.inr (.points e))
def vecOf (e : Label G) : Pair := g (.inr (.vec e))
/-- The pad that fits the body of a lot. -/
def padOf (A : Mat) (e : Label G) : Cover G := (sealOf g e).2 - content A e.2.2 (vecOf g e)
theorem sem_reveal (A : Mat) (e : Label G) (u) : sem g (reveal A e) u = (showP (padOf g A) e u).map ((), ·) := by
  rw [reveal, display, sem_bind, sem_get, PMF.pure_bind, showP]
  split
  · rw [PMF.map_comp]; rfl
  · exact (PMF.pure_map _ _).symm
theorem sem_reveals (A : Mat) {n : ℕ} (c : Fin n → Prop) [∀ i, Decidable (c i)] (e : Fin n → Label G) (u) :
    sem g (each n fun i => if c i then pure () else reveal A (e i)) u = (showAll (padOf g A) (listed c e) u).map (fun _ => (), ·) := by
  induction n generalizing u with
  | zero => exact (congrArg (fun x => PMF.pure (x, u)) (Subsingleton.elim _ _)).trans (PMF.pure_map _ _).symm
  | succ n ih =>
    have e2 (v : Shown G) : sem g (each n (fun i => if c i.succ then pure () else reveal A (e i.succ)) >>= fun w =>
        pure (Fin.cons () w : Fin (n + 1) → Unit)) v = (showAll (padOf g A) (listed (fun i => c i.succ) fun i => e i.succ) v).map
        (fun _ => (), ·) := by rw [sem_bind, ih, PMF.bind_map]; rfl
    rw [each_succ, sem_bind, listed, showAll_append, PMF.map_bind]; simp only [e2]
    by_cases h : c 0
    · rw [if_pos h, if_pos h, sem_pure, PMF.pure_bind, showAll, PMF.pure_bind]
    · rw [if_neg h, if_neg h, sem_reveal, PMF.bind_map, showAll_one]; rfl
variable (E : Fin G.f ↪ Party G)
def opPart (u : Shown G) (e : Label G) (l : Party G) : Op := through E (nameIn u e) (fun n => (pointsOf g e n).1) l
def vecPart (e : Label G) (l : Party G) : Vec 5 Fq := through E (modq (vecOf g e).1) (fun n => (pointsOf g e n).2) l
def vecsPart (κ : Fin G.U) (π : Plan G) (w : Option ℕ) (l : Party G) : Vec 5 Fq :=
  ∑ i, if (π.place w i).1 ∈ G.C then 0 else vecPart g E (κ, π.place w i) l
theorem sem_opShare (e l u) : sem g (opShare E e l) u = .pure (opPart g E u e l, u) := rfl
theorem sem_vecShare (e l u) : sem g (vecShare E e l) u = .pure (vecPart g E e l, u) := rfl
theorem sem_side (κ π w l u) : sem g (side E κ π w l) u =
    .pure (∑ i, if (π.place w i).1 ∈ G.C ∨ i = π.first w then 0 else vecPart g E (κ, π.place w i) l, u) := by
  rw [side, sem_bind, sem_each_pure g (v := fun i => if (π.place w i).1 ∈ G.C ∨ i = π.first w then 0 else
    vecPart g E (κ, π.place w i) l) fun i => by split <;> rfl, PMF.pure_bind, sem_pure]
theorem first_honest {π : Plan G} {w} (h : π.Honest w) : (π.place w (π.first w)).1 ∉ G.C := by
  rw [Plan.first, dif_pos (show ∃ i, _ from h)]; exact Fin.find_spec (show ∃ i, _ from h)
theorem top_side {π : Plan G} {w} (h : π.Honest w) (κ l) : vecPart g E (κ, π.place w (π.first w)) l +
    (∑ i, if (π.place w i).1 ∈ G.C ∨ i = π.first w then 0 else vecPart g E (κ, π.place w i) l) = vecsPart g E κ π w l := by
  rw [vecsPart, ← add_sum_erase _ _ (mem_univ (π.first w)), ← add_sum_erase _ _ (mem_univ (π.first w)),
    if_pos (.inr rfl), if_neg (first_honest h), zero_add]
  exact congrArg _ (sum_congr rfl fun i hi => by simp only [ne_of_mem_erase hi, or_false])
theorem mix {M : Type} [AddCommGroup M] (a b c d : M) : a + b + c + d = a + c + (b + d) := by abel
/-- The answers to the needs other than calls of `G`. -/
def meaning (A : Mat) : (x : Need G) → Shown G → PMF (x.Ans × Shown G)
  | .spare e l, u => (showP (padOf g A) e u).map fun v => (((opPart g E v e l, vecPart g E e l), vecOf g e, nameIn v e), v)
  | .openings κ π w l, u => let w' := w.map (·.1)
    (showAll (padOf g A) (listed (fun i => (π.place w' i).1 ∈ G.C) fun i => (κ, π.place w' i)) u).map fun v =>
      (fun i => if (π.place w' i).1 ∈ G.C then 0 else opPart g E v (κ, π.place w' i) l, v)
  | .response κ π v l c, u => .pure (vecsPart g E κ π (some v) l + scale c (vecsPart g E κ π none l), u)
  | .hash x, u => .pure (g (.inl (.hash x)), u)
  | .sealed e, u => .pure (sealOf g e, u)
  | .points e, u => .pure (through E 0 (pointsOf g e), u)
  | x, u => sem g (simulated E A none x) u
theorem sem_simulated (A : Mat) (x : Need G) (hx : x.Valid) (u) : sem g (simulated E A none x) u = meaning g E A x u := by
  cases x with
  | spare e l => rw [simulated, sem_bind, sem_reveal, PMF.bind_map]; rfl
  | openings κ π w l =>
    rw [simulated, meaning, ← showAll_perm (listed_perm (fun i => (π.place (w.map (·.1)) i).1 ∈ G.C)
      (fun i => (κ, π.place (w.map (·.1)) i)) _ (first_honest hx)), showAll_append, PMF.map_bind, sem_bind,
      sem_discard, sem_reveals, PMF.map_comp, PMF.bind_map]
    refine congrArg _ (funext fun v => ?_)
    simp only [Function.comp_apply, reduceCtorEq, if_false]
    rw [sem_bind, sem_reveal, PMF.bind_map, showAll_one]
    refine congrArg _ (funext fun v => ?_)
    exact sem_each_pure g fun i => by split <;> rfl
  | response κ π v l c =>
    rw [simulated, meaning]
    simp only [reduceCtorEq, if_false, sem_bind, sem_vecShare, sem_side, sem_pure, PMF.pure_bind]
    rw [← top_side g E hx.1, ← top_side g E hx.2, scale_add]
    exact congrArg (fun x => PMF.pure (x, u)) (mix ..)
  | _ => rfl
end RangeKeys
