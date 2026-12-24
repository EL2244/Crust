import RobustTables.Proof.Batches.Leaves.SplitBase

/-! # Leaves set late: the moves of the holders in the game and in the caller -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q α β γ : Type} {A : Q → Type}
  (H : (c : Q) → World E → PMF (A c × World E)) (late : Bool)

/-- Both sides run one program on the oracles, which reads no leaf. -/
def Twin (c : Code Y Q A α) (c' : Ops Y α) : Prop :=
  ∃ y : Flat Y α, (∀ u, c.serve (absorb H) u = (·, u) <$> y) ∧ ∀ e, c'.serve (keeper Y late) e = (·, e) <$> y
/-- Code that does not call the batches runs alike. -/
def Alike (c : Code Y Q A (α × Home Y)) (c' : Ops Y (α × Home Y)) (e : Stock p) : Prop :=
  ∀ w, c.serve (absorb H) (w, e.table) = (fun r => ((r.1.1, join r.1.2 r.2), w, r.2.table)) <$> c'.serve (keeper Y late) e
variable {H late}
theorem twin_pure (a : α) : Twin (Y := Y) H late (pure a) (pure a) := ⟨pure a, fun _ => rfl, fun _ => rfl⟩
theorem twin_party {x : Y.firm.Whole α} (h : Clear x) : Twin H late (party x) (party x) := ⟨_, absorb_party H h, keeper_party late x⟩
theorem twin_own {z : Inner Y} (h : NoLeaf z) : Twin H late (own (V := Inner.Val) z) (own (V := Inner.Val) z) := ⟨_, absorb_own H h, keeper_own late z⟩
theorem Twin.bind {c : Code Y Q A α} {c' : Ops Y α} {f : α → Code Y Q A β} {f' : α → Ops Y β} (h : Twin H late c c') (k : ∀ a, Twin H late (f a) (f' a)) :
    Twin H late (c >>= f) (c' >>= f') := by
  obtain ⟨y, a, b⟩ := h
  choose z u v using k
  exact ⟨y >>= z, fun t => by simp only [serve_seq, a, u, bind_map_left, _root_.map_bind], fun t => by simp only [serve_seq, b, v, bind_map_left, _root_.map_bind]⟩
theorem twin_foldlM {f : β → α → Code Y Q A β} {f' : β → α → Ops Y β} (h : ∀ b a, Twin H late (f b a) (f' b a)) (l : List α) (b : β) :
    Twin H late (l.foldlM f b) (l.foldlM f' b) := by
  induction l generalizing b with
  | nil => exact twin_pure b
  | cons a l ih => rw [List.foldlM_cons, List.foldlM_cons]; exact (h b a).bind ih
theorem twin_covered (key : Key) (s : Home Y) (e : Stock p) (a : Name) : Twin H late (covered (C' := C') key (join s e) a) (covered (C' := C') key s a) :=
  (twin_own (z := .inr a) trivial).bind fun _ => twin_pure _

variable {e : Stock p} {s : Home Y}
theorem alike_pure (y : α) (s : Home Y) : Alike H late (pure (y, join s e)) (pure (y, s)) e := fun _ => rfl
theorem Twin.alike {c : Code Y Q A β} {c' : Ops Y β} {f : β → Code Y Q A (α × Home Y)} {f' : β → Ops Y (α × Home Y)} (h : Twin H late c c')
    (k : ∀ b, Alike H late (f b) (f' b) e) : Alike H late (c >>= f) (c' >>= f') e := fun w => by
  obtain ⟨y, a, b⟩ := h
  simp only [serve_seq, a, b, bind_map_left, _root_.map_bind]
  exact congrArg _ (funext fun v => k v w)
theorem Twin.alike_map {c : Code Y Q A β} {c' : Ops Y β} {f : β → α × Home Y} {f' : β → α × Home Y} (h : Twin H late c c')
    (k : ∀ b, f b = ((f' b).1, join (f' b).2 e)) : Alike H late (f <$> c) (f' <$> c') e := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.alike fun b => by rw [k b]; exact alike_pure _ _
theorem alike_ite {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a b : Code Y Q A (α × Home Y)} {a' b' : Ops Y (α × Home Y)} (i : P ↔ P')
    (h : P' → Alike H late a a' e) (h' : ¬ P' → Alike H late b b' e) : Alike H late (if P then a else b) (if P' then a' else b') e := by
  by_cases c : P'
  · rw [if_pos c, if_pos (i.2 c)]; exact h c
  · rw [if_neg c, if_neg (mt i.1 c)]; exact h' c
theorem alike_ite_pure {P P' : Prop} {_ : Decidable P} {_ : Decidable P'} {a b : α × Home Y} {a' b' : Ops Y (α × Home Y)} (i : P ↔ P')
    (h : P' → Alike H late (pure a) a' e) (h' : ¬ P' → Alike H late (pure b) b' e) : Alike H late (pure (if P then a else b)) (if P' then a' else b') e := by
  rw [apply_ite (pure : _ → Code Y Q A (α × Home Y))]; exact alike_ite i h h'

/-! ## The memory and the store -/
theorem setOf_update {i i'} (T : Points p) (a j t m) (d : Dig) :
    @update _ _ i (setOf (Y := Y) T) (.leaf a j t m) (some d) = setOf (@update _ _ i' T ((j, a), t, m) (some d)) := by
  funext z
  by_cases c : z = .leaf a j t m
  · subst c; simp only [update_self, setOf]
  · rw [update_of_ne c]
    cases z with
    | leaf a' j' t' m' => exact (update_of_ne (fun h => c (by cases h; rfl)) _ T).symm
    | _ => rfl
theorem note_join (s : Home Y) (e : Stock p) (M : Set Item) (x : Y.firm.Move) :
    (join s e).front.note M x = { s.front.note M x with formed := fun j a => e.formed (j, a) } := by
  have ite {P : Prop} {i i' : Decidable P} {a b a' b' : Y.firm.Front} (u : a = { a' with formed := fun j a => e.formed (j, a) })
      (v : b = { b' with formed := fun j a => e.formed (j, a) }) :
      @ite _ P i a b = { (@ite _ P i' a' b') with formed := fun j a => e.formed (j, a) } := by
    by_cases c : P
    · rw [if_pos c, if_pos c]; exact u
    · rw [if_neg c, if_neg c]; exact v
  cases x with
  | name | spoil | ready | pass => exact ite rfl rfl
  | late x => cases x with
    | call x => cases x <;> rfl
    | _ => rfl
  | _ => rfl
/-- A salt and its Commit leave. -/
theorem alike_send (j a) (g : Salt × Sent → α) :
    Alike H late (pure (g (e.formed (j, a)), (join s e).opens late j a)) (op (.send (j, a)) >>= fun y => pure (g y, s)) e := fun w => by
  rw [serve_seq, keeper_op]
  cases late
  · rfl
  · exact congrArg (fun T => (pure ((g (e.formed (j, a)), { join s e with set := T }), w, e.table) : Flat Y _))
      (setOf_update (Y := Y) e.set a j (e.formed (j, a)).1 (e.formed (j, a)).2 (e.leaf (j, a)))

variable (N : ℕ) (key : Key)
theorem alike_stepped (x : Y.firm.Step) {f f' : x.Reply × Home Y → α × Home Y} (k : ∀ r, f (r.1, join r.2 e) = ((f' r).1, join (f' r).2 e)) :
    Alike H late (f <$> stepped (C := C) N key x (join s e)) (f' <$> stepped (C := C) N key x s) e := by
  unfold stepped
  rw [Functor.map_map, Functor.map_map]
  exact (twin_party (clear_lift _)).alike_map fun r =>
    k (r.1, { s with held := { r.2.1 with desk := { r.2.1.desk with named := fun _ => none } }, shifts := r.2.2.shifts })
theorem alike_moving (x : Y.firm.Move) (s : Home Y) (e : Stock p) :
    Alike H late (moved (C := C) (C' := C') N late key x (join s e)) (moving (C := C) (C' := C') N key x s) e := by
  cases x with
  | ask z =>
    cases z with
    | leaf a j t m =>
      intro w
      show ((fun y => (some y, join s e)) <$> (e.set ((j, a), t, m)).elim (party (early (.leaf a j t m))) pure : Code Y Q A _).serve _ _ = _
      rw [moving, serve_map, serve_map, keeper_op]
      simp only [host]
      cases e.set ((j, a), t, m) <;> rfl
    | _ => exact (twin_party (clear_early (by trivial))).alike_map fun _ => rfl
  | keys a => exact (twin_party (clear_keys a)).alike_map fun _ => rfl
  | pass j b K =>
    simp only [moving, moved, note_join]
    refine alike_ite Iff.rfl (fun _ => Twin.alike (twin_foldlM (fun m a => ?_) _ _) fun _ _ => rfl) fun _ _ => rfl
    exact (twin_covered key s e a).bind fun _ => twin_pure _
  | hold j y => exact alike_ite Iff.rfl (fun _ => alike_stepped N key _ fun _ => rfl) fun _ _ => rfl
  | commit j a =>
    refine alike_ite_pure Iff.rfl (fun _ => alike_ite_pure Iff.rfl (fun _ => ?_) fun _ _ => rfl) fun _ _ => rfl
    let B := s.held.desk.book
    exact alike_send (s := { s with held := { s.held with desk := { s.held.desk with
      book := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      committed := insert (j, a) s.held.desk.committed } } }) j a fun y => some (some (some y))
  | audit j a =>
    refine alike_ite Iff.rfl (fun _ => ?_) fun _ _ => rfl
    rw [← bind_pure_comp]
    exact (twin_party (clear_claims ..)).alike fun c => alike_send j a fun y => some (some (y.1, c))
  | sums j a t =>
    exact alike_ite Iff.rfl (fun _ => (twin_party (clear_keys a)).alike fun _ => (twin_party (clear_early (by trivial))).alike fun _ _ => rfl)
      fun _ _ => rfl
  | single j a => exact alike_ite Iff.rfl (fun _ => (twin_party (clear_keys a)).alike_map fun _ => rfl) fun _ _ => rfl
  | late x =>
    simp only [moving, moved, note_join]
    exact alike_stepped N key x fun _ => rfl
  | dismiss j b => simp only [moving, moved, note_join]; exact fun _ => rfl
  | _ => exact fun _ => rfl

end RobustTables.Batch.Leaves
