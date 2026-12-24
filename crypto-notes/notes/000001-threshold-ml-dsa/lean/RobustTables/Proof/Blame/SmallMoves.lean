import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Sworn.Follows

/-! # The hash, the moves and the short calls in the simulated run -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Small
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' : Sim Y C}

/-- The form of `Marginal` in one setting. -/
def Lowers (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) : Prop := ∀ x u, (onDeed C' Q key g x u).map (fun r => (r.1, r.2.up)) =
  (right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
/-- A call of the run with the record is a call of the simulator. -/
theorem lower (m : Lowers C' Q key g) {x r} (h : Step C' Q key g x u r u') :
    (r, u'.up.1, u'.log, u'.book, u'.note, u'.state, ()) ∈ (right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ())).support := by
  have : (r, u'.up) ∈ ((onDeed C' Q key g x u).map fun r => (r.1, r.2.up)).support := (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
  rw [m] at this
  obtain ⟨⟨a, b, c, d, e, f, ⟨⟩⟩, hy, e⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain ⟨n, R, _, up⟩ := u'
  cases e
  exact hy
/-- A signature that fails is noted. -/
theorem step_failed {x r} (h : Step C' Q key g x u r u') (f : Fails u.book u'.book x r) : u'.failed := by
  obtain ⟨v, -, h⟩ := mem_fixed_bind.1 h
  obtain ⟨a, -, h⟩ := mem_fixed_bind.1 h
  cases mem_fixed_pure.1 h
  exact .inr f
/-- A call with one outcome. -/
theorem sure (m : Lowers C' Q key g) {x r} (h : Step C' Q key g x u r u') {a w L b N s}
    (e : right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ()) = .pure (a, w, L, b, N, s, ())) : r = a ∧ u'.up = (w, L, b, N, s) := by
  have := lower m h
  rw [e, PMF.mem_support_pure_iff] at this
  obtain ⟨n, R, _, w', L', b', N', s'⟩ := u'
  cases this
  exact ⟨rfl, rfl⟩
theorem moved (m : Lowers C' Q key g) {x : X.Move} {r} (h : Step C' Q key g (.inr (.move x)) u r u') {y : X.Move} {f : y.Reply → Option x.Reply}
    {v : y.Reply → X.Front × Set Item × Prop} (e : feigned' C' (.inr (.move x)) u.up.1 = (fun a => (f a, v a, u.oath)) <$> port (Ledger.play y)) :
    ∃ a, (a, u'.state) ∈ (fixed (low g) (Firm.move C C' Q key y u.state)).support ∧ r = f a ∧ u'.up = ((v a, u.oath), u.log, u.book, u.note, u'.state) := by
  have := lower m h
  simp only [Sworn.right, under, e] at this
  rw [lawWith_map, tower_port, inner_play] at this
  simp only [PMF.map_comp, PMF.mem_support_map_iff] at this
  obtain ⟨⟨a, s⟩, hy, e⟩ := this
  obtain ⟨n, R, _, w', L', b', N', s'⟩ := u'
  cases e
  exact ⟨a, hy, rfl, rfl⟩
theorem passed_move {x : X.Move} (hx : ¬ Gone x) (e : ∀ y m n, x ≠ .name y m n) (w : (X.Front × Set Item × Prop) × Y.Oath C) :
    feigned' C' (.inr (.move x)) w = (fun r => (some r, (w.1.1, seenBy w.1.2 x r), w.2)) <$> port (Ledger.play x) := by
  obtain ⟨⟨F, M⟩, O⟩ := w
  cases x <;> first | exact if_neg hx | exact (e _ _ _ rfl).elim
theorem named_move (y m n) (w : (X.Front × Set Item × Prop) × Y.Oath C) : feigned' C' (.inr (.move (.name y m n))) w =
    (fun _ => (some (), (w.1.1.note w.1.2.1 (.name y (trim m) n), w.1.2), w.2)) <$> port (Ledger.play (.name y (trim m) n)) := by
  obtain ⟨⟨F, M⟩, O⟩ := w
  exact if_neg id
theorem gone_move (m : Lowers C' Q key g) {x : X.Move} {r} (h : Step C' Q key g (.inr (.move x)) u r u') (hx : Gone x) : r = none ∧ u'.up = u.up := by
  refine sure m h ?_
  obtain ⟨n, R, _, ⟨⟨F, M⟩, O⟩, L, b, N, s⟩ := u
  simp only [Sworn.right, under, feigned', if_pos hx, lawWith_pure, PMF.pure_map]
end Small
open Small

theorem onMoves_of (marginal : Marginal) : OnMoves := fun p X Y C C' Q ε key g fine ok u u' up => by
  have m : Lowers C' Q key g := marginal p X Y C C' Q ε key g fine ok
  refine ⟨fun z r h => sure m h ?_, fun x r h => ?_, fun y k n r h => ?_⟩
  · simp only [Sworn.right, under, feigned']
    rw [tower_port_map _ _ _ _ _ (inner_hash C' Q key g _ _ z), PMF.pure_map]
    rfl
  · by_cases hx : Gone x
    · obtain ⟨a, b⟩ := gone_move m h hx
      exact ⟨by simp only [heldOf, Sim.oath, Sim.log, Sim.book]; rw [b], by simp only [Sim.note]; rw [b], fun _ => ⟨a, b⟩, fun c => (c.1 hx).elim⟩
    by_cases e : ∃ y k n, x = .name y k n
    · obtain ⟨y, k, n, rfl⟩ := e
      obtain ⟨a, -, -, b⟩ := moved m h (named_move y k n _)
      exact ⟨by simp only [heldOf, Sim.oath, Sim.log, Sim.book]; rw [b], by simp only [Sim.note]; rw [b], fun c => (hx c).elim, fun c => (c.2 _ _ _ rfl).elim⟩
    · obtain ⟨a, c, d, b⟩ := moved m h (passed_move hx (fun y k n c => e ⟨y, k, n, c⟩) _)
      exact ⟨by simp only [heldOf, Sim.oath, Sim.log, Sim.book]; rw [b], by simp only [Sim.note]; rw [b], fun c => (hx c).elim,
        fun _ => ⟨by simp only [Sim.front]; rw [b], a, d, c⟩⟩
  · obtain ⟨a, c, d, b⟩ := moved m h (named_move y k n _)
    refine ⟨d, (Prod.mk.inj (mem_fixed_pure.1 c)).2, ?_⟩
    simp only [Sim.front]
    rw [b, ← up.tracks.2.2.1]

namespace Small
variable {C' : Finset p.Party} {Q : ℕ} {key : Key} {g : Fns Y C} {u u' : Sim Y C} (m : Lowers C' Q key g)
include m
theorem ask_step {z r} (hz : ∀ l e k, z ≠ .pad l e k) (h : Step C' Q key g (.inr (.ask z)) u r u') :
    r = more g z ∧ u'.up = (u.up.1, u.log, u.book, Sworn.noted z (more g z) u.note, u.state) := by
  refine sure m h ?_
  erw [right_deed (fun _ e => by cases e)]
  simp only [deed]
  rw [tower_port_map _ _ _ _ _ (false_more _ hz _ _), PMF.pure_map]
theorem pad_step {l e k r} (h : Step C' Q key g (.inr (.ask (.pad l e k))) u r u') :
    (∃ N, u.note ⊆ N ∧ u'.up = (u.up.1, u.log, u.book, N, u.state)) ∧ (Meets C e → k = keysIn g e → r = Fixed.pads (low g) C l e) := by
  by_cases c : Meets C e ∧ k = keysIn g e
  · have : lawWith (inner C' Q key g) ((falsePorts u.front).extra (.inl (.pad l e k))) (u.note, u.state, ()) =
        .pure (latesOf (low g) (.inl (.known l)) e, u.note, u.state, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_pos c, lawWith_map]
      erw [false_late]; exact PMF.pure_map _ _
    have w : r = latesOf (low g) (.inl (.known l)) e ∧ u'.up = (u.up.1, u.log, u.book, u.note, u.state) := by
      refine sure m h ?_
      erw [right_deed (fun _ e => by cases e)]
      simp only [deed]
      rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
    exact ⟨⟨_, List.Subset.refl _, w.2⟩, fun _ _ => w.1.trans (if_pos c.1).symm⟩
  · have : lawWith (inner C' Q key g) ((falsePorts u.front).extra (.inl (.pad l e k))) (u.note, u.state, ()) =
        .pure (more g (.pad l e k), ⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, u.state, ()) := by
      simp only [falsePorts]
      rw [lawWith_seq, inner_keys, PMF.pure_bind, if_neg c]
      exact inner_more ..
    have w : r = more g (.pad l e k) ∧ u'.up = (u.up.1, u.log, u.book, ⟨.pad l e k, more g (.pad l e k)⟩ :: u.note, u.state) := by
      refine sure m h ?_
      erw [right_deed (fun _ e => by cases e)]
      simp only [deed]
      rw [tower_port_map _ _ _ _ _ this, PMF.pure_map]
    exact ⟨⟨_, List.subset_cons_self .., w.2⟩, fun a d => (c ⟨a, d⟩).elim⟩
theorem pairs_step {r} (h : Step C' Q key g (.inr .pairs) u r u') : u'.up = u.up := by
  refine (sure m h (a := fun e => if Meets C e then keysIn g e else 0) ?_).2
  erw [right_deed (fun _ e => by cases e)]
  simp only [deed]
  erw [tower_port_map _ _ _ _ _ (inner_keys C' Q key g _ _), PMF.pure_map]
theorem keys_step {r} (h : Step C' Q key g (.inr .keys) u r u') : (r = fun j => (u.book.key j).1) ∧ u'.up = u.up := by
  refine sure m h ?_
  erw [right_deed (fun _ e => by cases e)]
  simp only [deed]
  rw [lawWith_map, tower_keys, PMF.pure_map, PMF.pure_map]
theorem secret_step {j r} (h : Step C' Q key g (.inr (.secret j)) u r u') :
    u'.up = (u.up.1, u.log, if j ∈ C then { u.book with shown := insert j u.book.shown } else u.book, u.note, u.state) := by
  refine (sure m h (a := if j ∈ C then some (u.book.key j).2 else none) ?_).2
  erw [right_deed (fun _ e => by cases e)]
  simp only [deed]
  split_ifs
  · rw [lawWith_map, tower_show, PMF.pure_map, PMF.pure_map]
  · simp only [lawWith_pure, PMF.pure_map]
theorem fix_step {a k r} (h : Step C' Q key g (.inr (.fix a k)) u r u') :
    u'.up = ((u.up.1.1, { u.oath with fixed := some (u.oath.fixed.getD (a, k)) }), u.up.2) := by
  refine (sure m h (a := ()) ?_).2
  erw [right_deed (fun _ e => by cases e)]
  simp only [deed, lawWith_pure, PMF.pure_map]
omit m in
theorem still {N} (e : u'.up = (u.up.1, u.log, u.book, N, u.state)) : Still u u' := by
  simp only [Still, Sim.log, Sim.book, Sim.state]; rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
end Small

theorem onSmall_of (marginal : Marginal) : OnSmall := fun p X Y C C' Q ε key g fine ok u u' => by
  have m : Lowers C' Q key g := marginal p X Y C C' Q ε key g fine ok
  refine ⟨fun z r hz h => ?_, fun l e k r h => ?_, fun r h => pairs_step m h, fun r h => keys_step m h, fun j r h => ?_, fun a k r h => ?_⟩
  · obtain ⟨rfl, b⟩ := ask_step m hz h
    exact ⟨rfl, still b, by simp only [Sim.note]; rw [b]⟩
  · obtain ⟨⟨N, -, b⟩, w⟩ := pad_step m h
    exact ⟨still b, w⟩
  · simp only [Sim.log, Sim.book, Sim.state]
    rw [secret_step m h]
    exact ⟨rfl, rfl, rfl, fun c => by rw [if_pos c]; exact Set.mem_insert _ _⟩
  · simp only [Sim.oath]
    rw [fix_step m h]
    exact ⟨rfl, rfl, nofun⟩

end RobustTables.Blame
