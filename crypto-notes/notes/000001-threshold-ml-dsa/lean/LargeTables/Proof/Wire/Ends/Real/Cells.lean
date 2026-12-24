import LargeTables.Proof.Wire.Ends.Real.Defs
import MoulinCores.Proof.Wire.Relay.Sem
import MoulinCores.Proof.Wire.Pads.Cells

/-! # The game is the game on cells -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares)
open MoulinCores (coupled_maps coupled_binds coupled_seq coupled_left)
open MoulinCores.Wire.Relay (both byG)
open MoulinCores.Wire.Pads (ro_eq coupled_and)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
attribute [-instance] instDecidableEqSum

theorem leaves_all {Z α : Type} {V : Z → Type} {P : α → Prop} (q : Prog Z V α) (h : ∀ a, P a) : Leaves P q := by
  induction q with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_bind {Z α β : Type} {V : Z → Type} {P : β → Prop} (q : Prog Z V α) {f : α → Prog Z V β} (h : ∀ a, Leaves P (f a)) : Leaves P (q >>= f) := by
  induction q with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_map {Z α β : Type} {V : Z → Type} {P : β → Prop} (q : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> q) :=
  leaves_bind q (f := fun a => pure (f a)) h
theorem leaves_map' {Z α β : Type} {V : Z → Type} {P : β → Prop} {q : Prog Z V α} {f : α → β} (h : Leaves (fun a => P (f a)) q) : Leaves P (f <$> q) := by
  induction q with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask _ _ ih => exact fun b => ih b (h b)
theorem leaves_via {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {q : Prog Z V α} (h : Leaves P q) (k : (z : Z) → Prog Z' V' (V z)) :
    Leaves P (q.via k) := by
  induction q with
  | ret a => exact h
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask z _ ih => exact leaves_bind (k z) fun b => ih b (h b)

abbrev Low (R : Rings p) := Tab (Table.Val (R := R)) × Unit
def low := both (Table.law (R := R)) (byG g)
def wireHost : (x : Bytes ⊕ Turn R) → Stock R → With R Bytes (fun _ => Out) (Two (fun _ => Out) Turn.Reply x × Stock R)
  | .inl z, s => (·, s) <$> hashed z | .inr x, s => turn C Q C' ν key x s
/-- The tables agree, and no other cell has moved from T₀. -/
def Tables (T₀ : Tab (XVal R)) (u : Low R) (T : Tab (XVal R)) : Prop :=
  (∀ z, u.1 z = T (.inl (.table z))) ∧ ∀ x, (∀ z, x ≠ .inl (.table z)) → T x = T₀ x
theorem tables {α : Type} (q : With R Bytes (fun _ => Out) α) {u : Low R} {T : Tab (XVal R)} (h : ∀ z, u.1 z = T (.inl (.table z))) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Tables T r.2 r'.2) 1 0 (lawWith (low g) q u) (lawWith (ro (xlaw ν)) (up (toCells g q)) T) := by
  rw [up, toCells, via_via, lawWith_via]
  refine MoulinCores.Sim.run (Rel := Tables T) (fun z v U k => ?_) q ⟨h, fun _ _ => rfl⟩
  rcases z with z | z
  · simp only [low, both, byG, PMF.pure_map, via_pure, lawWith_pure]; exact .pure ⟨rfl, k⟩
  · simp only [low, both, cell, via_call, lawWith_call]
    rw [ro_eq, ro_eq, PMF.map_comp, ← k.1 z]
    refine coupled_maps _ fun w _ => ⟨rfl, fun y => ?_, fun x hx => ?_⟩
    · by_cases e : y = z
      · subst e; simp
      · dsimp only [comp_apply]; rw [update_of_ne e, update_of_ne (by simpa using e), k.1 y]
    · dsimp only; rw [update_of_ne (hx z), k.2 x hx]

/-- Moves other than Commit keep the record of Commits. -/
theorem move_committed {Z : Type} {V : Z → Type} (hs : Bytes → With R Z V Out) (W : Desk R) (x : Move R) (hx : ∀ j a, x ≠ .commit j a) :
    Leaves (fun r => r.2.committed = W.committed) (W.move C Q hs ν x) := by
  have bk (y) : Leaves (fun r => r.2.committed = W.committed) (W.booked C Q hs y) := leaves_map _ fun _ => rfl
  have bind' {α β : Type} {q : With R Z V (α × Desk R)} {f : α × Desk R → With R Z V (β × Desk R)} (h : Leaves (fun r => r.2.committed = W.committed) q)
      (hf : ∀ a, Leaves (fun r => r.2.committed = a.2.committed) (f a)) : Leaves (fun r => r.2.committed = W.committed) (q >>= f) := by
    induction q with
    | ret a => exact (show a.2.committed = _ from h) ▸ hf a
    | draw _ _ ih => exact fun b => ih b (h b)
    | ask _ _ ih => exact fun b => ih b (h b)
  cases x with
  | hash z => exact leaves_map _ fun _ => rfl
  | commit j a => exact (hx j a rfl).elim
  | release j n D c π =>
    simp only [Desk.move]
    cases W.book.next j n D c with
    | none => exact rfl
    | some o =>
      simp only [Option.elim]
      have one (ok : Prop) : Leaves (fun r : Option (Message R) × Desk R => r.2.committed = W.committed) (if ok then (fun u => (some u,
          { W with book := still C Q W.book (.release j n D c) })) <$> (W.mine j).send (X := Z) (Y := V) C j o.chals W.matrix 0 (.release o.view) else pure (none, W)) := by
        generalize (W.mine j).send (X := Z) (Y := V) C j o.chals W.matrix 0 (.release o.view) = q
        generalize still C Q W.book (.release j n D c) = B
        by_cases e : ok
        · rw [if_pos e]; exact leaves_map q fun _ => rfl
        · rw [if_neg e]; exact Eq.refl W.committed
      split <;> exact leaves_bind _ one
  | «show» j n i k =>
    simp only [Desk.move]
    cases W.shown j n i with
    | none => exact rfl
    | some v => exact leaves_bind _ fun _ => by show Desk.committed (Prod.snd _) = _; split <;> rfl
  | late y =>
    cases y with
    | plus κ l i => exact bk (.plus κ l i)
    | list j l => exact bind' (bk _) fun a => by dsimp only; split; exacts [leaves_map _ fun _ => rfl, rfl]
    | number j n t => exact bind' (bk _) fun a => by rcases a with ⟨_ | o, W'⟩; exacts [rfl, leaves_map _ fun _ => rfl]
    | take j a w => show Desk.committed _ = _; split <;> rfl
    | _ => exact rfl
theorem turn_keeps (s : Stock R) (x : Turn R) (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ j a, x ≠ .move (.commit j a)) :
    Leaves (fun r => r.2.wires = s.wires ∧ r.2.desk.committed = s.desk.committed) (turn C Q C' ν key x s) := by
  cases x with
  | key => exact leaves_map _ fun _ => ⟨rfl, rfl⟩
  | share y => show _ ∧ _; dsimp only; split <;> exact ⟨rfl, rfl⟩
  | make y => exact leaves_map' (leaves_map _ fun _ => ⟨rfl, rfl⟩)
  | hold j y => exact (h₁ j y rfl).elim
  | move x =>
    refine leaves_map' ?_
    have := move_committed C Q ν (hashed (R := R)) s.desk x fun j a e => h₂ j a (e ▸ rfl)
    generalize s.desk.move C Q hashed ν x = q at this
    induction q with
    | ret a => exact ⟨rfl, this⟩
    | draw _ _ ih => exact fun b => ih b (this b)
    | ask _ _ ih => exact fun b => ih b (this b)

/-- Cells of items without wires, and noises that were not sent, are not drawn. -/
def Unread (s : Stock R) (T : Tab (XVal R)) : Prop := (∀ a, s.wires (.attempt a) = none → T (.inl (.blind a)) = none) ∧
  (∀ κ, s.wires (.kit κ) = none → T (.inl (.cover κ)) = none) ∧ ∀ a j h, (j, a) ∉ s.desk.committed → T (.inr (a, j, h)) = none
def Rel₀ (l : Stock R × Low R) (r : Stock R × Tab (XVal R)) : Prop := l.1 = r.1 ∧ (∀ z, l.2.1 z = r.2 (.inl (.table z))) ∧ Unread r.1 r.2
theorem Unread.tables {s s' : Stock R} {T T' u} (h : Unread s T) (t : Tables T u T') (e : s'.wires = s.wires ∧ s'.desk.committed = s.desk.committed) :
    Unread s' T' :=
  ⟨fun a k => (t.2 _ (by simp)).trans (h.1 a (e.1 ▸ k)), fun a k => (t.2 _ (by simp)).trans (h.2.1 a (e.1 ▸ k)),
    fun a j y k => (t.2 _ (by simp)).trans (h.2.2 a j y (e.2 ▸ k))⟩
theorem coupled_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] : Coupled (fun d b => d.1 = b) 1 0 (unif (A × B)) (unif A) :=
  fun F F' _ h => by rw [mean_unif_prod, one_mul, add_zero]; exact mean_mono _ fun a _ => mean_le _ fun b _ => h _ _ rfl
theorem coupled_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] : Coupled (fun d b => d.2 = b) 1 0 (unif (A × B)) (unif B) :=
  fun F F' _ h => by rw [mean_unif_prod, mean_comm, one_mul, add_zero]; exact mean_mono _ fun a _ => mean_le _ fun b _ => h _ _ rfl

theorem sim₀ : MoulinCores.Sim (Rel₀ (R := R)) (under (low g) (wireHost C C' Q ν key)) (under (ro (xlaw ν)) (onX g C C' Q ν key false)) := by
  rintro x ⟨s, u⟩ ⟨_, T⟩ ⟨rfl, h, un⟩
  dsimp only at h un
  have rest (x : Turn R) (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ j a, x ≠ .move (.commit j a)) :
      Coupled (fun r r' => r.1 = r'.1 ∧ Rel₀ r.2 r'.2) 1 0 ((lawWith (low g) (turn C Q C' ν key x s) u).map fun r => (r.1.1, r.1.2, r.2))
        ((lawWith (ro (xlaw ν)) (up (toCells g (turn C Q C' ν key x s))) T).map fun r => (r.1.1, r.1.2, r.2)) :=
    Coupled.map ((coupled_and (tables g ν _ h) (lawWith_leaves (leaves_via (leaves_via (turn_keeps C C' Q ν key s x h₁ h₂) _) _) T)).mono
      (fun r r' ⟨⟨e, t⟩, m⟩ => ⟨by rw [e], by rw [e], t.1, un.tables t m⟩) le_rfl le_rfl)
  rcases x with z | x
  · simp only [under, wireHost, onX, hashed, lawWith_map, lawWith_call, low, both, byG, PMF.pure_map, lawWith_pure]
    exact .pure ⟨rfl, rfl, h, un⟩
  cases x with
  | key => exact rest .key (by simp) (by simp)
  | share y => exact rest (.share y) (by simp) (by simp)
  | make y => exact rest (.make y) (by simp) (by simp)
  | hold j y =>
    simp only [under, wireHost, onX, turn, passing_iff (s.wires y.fixed.item = none) y.fixed_right]
    generalize y.fixed = y
    split
    swap
    · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]; exact .pure ⟨trivial, rfl, h, un⟩
    rw [lawWith_sample_seq, lawWith_seq, PMF.map_bind, PMF.map_bind]
    simp only [lawWith_pure, PMF.pure_map]
    have fin (w) (T' : Tab (XVal R)) (a : ∀ x, (∀ b, y.item = .attempt b → x ≠ .inl (.blind b)) → (∀ b, y.item = .kit b → x ≠ .inl (.cover b)) → T' x = T x) :
        Rel₀ ({ s with
          wires := update s.wires y.item (some w)
          desk := { s.desk with book := still C Q s.desk.book (.hold j y.item), mine := update s.desk.mine j (w j (s.desk.mine j)) } }, u)
          ({ s with
          wires := update s.wires y.item (some w)
          desk := { s.desk with book := still C Q s.desk.book (.hold j y.item), mine := update s.desk.mine j (w j (s.desk.mine j)) } }, T') := by
      have ne {z} (k : update s.wires y.item (some w) z = none) : z ≠ y.item ∧ s.wires z = none := by
        by_cases e : z = y.item
        · subst e; simp at k
        · exact ⟨e, by rwa [update_of_ne e] at k⟩
      refine ⟨rfl, fun z => (h z).trans (a _ (by simp) (by simp)).symm, fun b k => ?_, fun b k => ?_, fun b l z k => ?_⟩
      · exact (a _ (fun c e => by rintro ⟨⟩; exact (ne k).1 e.symm) (by simp)).trans (un.1 b (ne k).2)
      · exact (a _ (by simp) fun c e => by rintro ⟨⟩; exact (ne k).1 e.symm).trans (un.2.1 b (ne k).2)
      · exact (a _ (by simp) (by simp)).trans (un.2.2 b l z k)
    cases hw : s.wires y.item with
    | some w =>
      simp only [Option.elim, Option.getD_some, lawWith_pure, PMF.pure_bind]
      exact coupled_left _ fun _ _ => .pure ⟨trivial, fin w T fun _ _ _ => rfl⟩
    | none =>
      simp only [Option.elim, Option.getD_none, lawWith_map, PMF.bind_map]
      cases y with
      | attempt a =>
        simp only [Named.item, drawnAt, up, via_map, cell, via_call, lawWith_map, lawWith_call, PMF.bind_map] at hw fin ⊢
        rw [ro_none _ (un.1 a hw), PMF.bind_map]
        exact coupled_seq coupled_fst fun d b e => .pure ⟨trivial, by
          subst e; exact fin _ _ fun x k _ => update_of_ne (k a rfl) ..⟩
      | kit κ =>
        simp only [Named.item, drawnAt, up, via_map, cell, via_call, lawWith_map, lawWith_call, PMF.bind_map] at hw fin ⊢
        rw [ro_none _ (un.2.1 κ hw), PMF.bind_map]
        exact coupled_seq coupled_snd fun d b e => .pure ⟨trivial, by
          subst e; exact fin _ _ fun x _ k => update_of_ne (k κ rfl) ..⟩
      | coin n =>
        simp only [Named.item, drawnAt, up, via_pure, lawWith_pure, PMF.pure_bind] at hw fin ⊢
        exact coupled_left _ fun _ _ => .pure ⟨trivial, fin _ T fun _ _ _ => rfl⟩
  | move x =>
    cases x with
    | commit j a =>
      simp only [under, wireHost, onX, turn, Desk.move]
      split
      swap
      · simp only [map_pure, lawWith_pure, PMF.pure_map]; exact .pure ⟨rfl, rfl, h, un⟩
      rename_i hw
      simp only [Bool.false_eq_true, false_and, if_false, pure_bind, _root_.map_bind, Functor.map_map]
      rw [lawWith_sample_seq, noiseCell, lawWith_call_seq, ro_none _ (un.2.2 a j _ hw.2.1), PMF.bind_map, PMF.map_bind, PMF.map_bind]
      refine coupled_binds _ fun y _ => ?_
      simp only [comp_apply, lawWith_map, PMF.map_comp]
      refine Coupled.map ((tables g ν _ (T := update T (.inr (a, j, _)) (some y)) fun z => by rw [update_of_ne (by simp), h z]).mono
        (fun r r' ⟨e, t⟩ => ⟨by simp only [comp_apply, e], rfl, t.1, fun b k => ?_, fun b k => ?_, fun b l z k => ?_⟩) le_rfl le_rfl)
      · exact (t.2 _ (by simp)).trans ((update_of_ne (by simp) ..).trans (un.1 b k))
      · exact (t.2 _ (by simp)).trans ((update_of_ne (by simp) ..).trans (un.2.1 b k))
      · replace k : (l, b) ∉ insert (j, a) s.desk.committed := k
        rw [Set.mem_insert_iff, not_or] at k
        exact (t.2 _ (by simp)).trans ((update_of_ne (by rintro ⟨⟩; exact k.1 rfl) ..).trans (un.2.2 b l z k.2))
    | hash z => exact rest (.move (.hash z)) (by simp) (by simp)
    | release j n D c π => exact rest (.move (.release j n D c π)) (by simp) (by simp)
    | «show» j n i k => exact rest (.move (.show j n i k)) (by simp) (by simp)
    | late y => exact rest (.move (.late y)) (by simp) (by simp)

end LargeTables.Wire.Ends.Real
