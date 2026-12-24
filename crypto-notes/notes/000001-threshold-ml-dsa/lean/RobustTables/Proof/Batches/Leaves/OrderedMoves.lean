import RobustTables.Proof.Batches.Leaves.Plan
import RobustTables.Proof.Batches.Leaves.Runs
import RobustTables.Proof.Ahead.Keeps.Step

/-! # The order of acts: the invariant, and the moves of the holders -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open RobustTables.Ahead (Ends)
open RobustTables.Ahead.Keeps (ends_then ends_map ends_ite ends_elim ends_via ends_lift ends_step taken)
open Firm Common.Prog

section General
variable {I S M A D Z α β : Type} {V : Z → Type}
/-- Code that makes no act leaves the phases as they are. -/
theorem Orderly.quiet {q : Caller I S M A D V α} {P : α → Prop} (c : q.Calls (Sum.elim (fun _ => true) fun _ => false) 0) (e : Ends P q) (G : I → Phase A) :
    Orderly q G fun a G' => P a ∧ G' = G := by
  induction q with
  | ret a => exact ⟨e, rfl⟩
  | draw l k ih => exact fun b hb => ih b (c b) (e b hb)
  | ask x k ih =>
    rcases x with x | z
    · exact absurd c.1 (by simp)
    · exact ⟨trivial, fun v => ih v (c.2 v) (e v)⟩
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
variable (F) in
abbrev Phases := p.Party × Name → Phase (Mat × Named F.R)
/-- The memory of the holders, the batches and the phases fit together. -/
structure Inv (key : Key) (s : Home Y) (w : World E) (G : Phases F) : Prop where
  salts : s.salts = w.1.2.count
  runs : ∀ j n rid o, s.runs j n = some (rid, o) → p.T ≤ #o.crew ∧ Runs w j n
  fresh : ∀ j a, s.front.stage j (Y.batch (.attempt a)) = .fresh → G (j, a) = .fresh
  locked : ∀ j b, s.front.stage j b = .locked → ∃ rid o, s.runs j (s.under j b) = some (rid, o) ∧ Y.lot rid o.crew = b ∧ Shut w j (s.under j b) ∧
    ∀ out, peeked w j (s.under j b) = some out → ∀ a ∈ o.leaves Y rid j, ∀ m, G (j, a) = .rooted (key.1.2, learn Y m rid o.crew out (some (.attempt a)))
  taken : ∀ j a, .attempt a ∈ s.has j → j ∈ members a → G (j, a) = .taken
  marks : ∀ j a, s.held.desk.book.mark j (.attempt a) ≠ none → .attempt a ∈ s.has j
  passed : ∀ j b, s.front.stage j b = .passed → ∃ K, s.front.chosen b = some K ∧ ∀ a ∈ K, .attempt a ∈ s.has j
/-- What a move of the holders may change. -/
structure Soft (s s' : Home Y) : Prop where
  salts : s'.salts = s.salts
  runs : s'.runs = s.runs
  under : s'.under = s.under
  has : s'.has = s.has
  fresh : ∀ j b, s'.front.stage j b = .fresh → s.front.stage j b = .fresh
  locked : ∀ j b, s'.front.stage j b = .locked → s.front.stage j b = .locked
  marks : ∀ j a, s'.held.desk.book.mark j (.attempt a) ≠ none → s.held.desk.book.mark j (.attempt a) ≠ none ∨ .attempt a ∈ s.has j
  passed : ∀ j b, s'.front.stage j b = .passed → (s.front.stage j b = .passed ∧ ∀ K, s.front.chosen b = some K → s'.front.chosen b = some K) ∨
    ∃ K, s'.front.chosen b = some K ∧ ∀ a ∈ K, .attempt a ∈ s.has j
variable {key : Key} {s s' : Home Y} {w w' : World E} {G : Phases F}
theorem Inv.soft (i : Inv key s w G) (h : Soft s s') : Inv key s' w G where
  salts := h.salts.trans i.salts
  runs := h.runs ▸ i.runs
  fresh j a e := i.fresh j a (h.fresh _ _ e)
  locked j b e := by rw [h.runs, h.under]; exact i.locked j b (h.locked _ _ e)
  taken := h.has ▸ i.taken
  marks j a e := by rw [h.has]; exact (h.marks j a e).elim (i.marks j a) id
  passed j b e := by
    rw [h.has]
    rcases h.passed j b e with ⟨x, y⟩ | x
    · obtain ⟨K, u, v⟩ := i.passed j b x; exact ⟨K, y K u, v⟩
    · exact x
theorem Inv.kept (i : Inv key s w G) (h : Kept w w') (c : w'.1.2.count = w.1.2.count) : Inv key s w' G where
  salts := i.salts.trans c.symm
  runs j n rid o e := ⟨(i.runs j n rid o e).1, h.runs _ _ (i.runs j n rid o e).2⟩
  fresh := i.fresh
  locked j b e := by
    obtain ⟨rid, o, x, y, z, u⟩ := i.locked j b e
    exact ⟨rid, o, x, y, (h.shut _ _ z).1, by rw [(h.shut _ _ z).2]; exact u⟩
  taken := i.taken
  marks := i.marks
  passed := i.passed
theorem Soft.same (a : s'.salts = s.salts := by rfl) (b : s'.runs = s.runs := by rfl) (c : s'.under = s.under := by rfl) (d : s'.has = s.has := by rfl)
    (e : s'.front.stage = s.front.stage := by rfl) (f : s'.front.chosen = s.front.chosen := by rfl)
    (g : s'.held.desk.book.mark = s.held.desk.book.mark := by rfl) : Soft s s' :=
  ⟨a, b, c, d, fun _ _ x => e ▸ x, fun _ _ x => e ▸ x, fun _ _ x => .inl (g ▸ x), fun _ _ x => .inl ⟨e ▸ x, fun _ y => f ▸ y⟩⟩
theorem stage_move {X : Firm p} (H : X.Front) (j b t l c) : (H.move j b t).stage l c = if l = j ∧ c = b then t else H.stage l c := by
  by_cases x : l = j
  · subst x
    by_cases y : c = b
    · subst y; simp [Front.move]
    · simp [Front.move, y]
  · simp [Front.move, x]

variable (N : ℕ) (key)
/-- A move after the message gives a first mark only to the item that it takes. -/
theorem ends_stepped {Q : Type} {A : Q → Type} (x : Y.firm.Step) (s : Home Y) : Ends (fun r => r.2.salts = s.salts ∧ r.2.runs = s.runs ∧ r.2.under = s.under ∧
    r.2.has = s.has ∧ r.2.front = s.front ∧ ∀ j a, r.2.held.desk.book.mark j (.attempt a) ≠ none →
      s.held.desk.book.mark j (.attempt a) ≠ none ∨ taken x = some (j, .attempt a)) (stepped (C := C) (A := A) N key x s) :=
  Ends.map ((ends_via (ends_lift (ends_step C N (key.1, 0) _ x _ _)) _).mono fun _ u => ⟨rfl, rfl, rfl, rfl, rfl, u.fresh⟩)
theorem ends_moved {Q : Type} {A : Q → Type} (x : Y.firm.Move) (h : Stays x) (s : Home Y) :
    Ends (fun r => Soft s r.2) (moved (C := C) (C' := C') (A := A) N false key x s) := by
  cases x <;> simp only [moved]
  case ask => exact ends_map fun _ => .same
  case keys => exact ends_map fun _ => .same
  case pass j b K =>
    refine ends_ite (fun e => ends_then fun m => ?_) fun _ => Soft.same
    obtain ⟨e₁, e₂, -, e₄⟩ := e
    simp only [Front.note] at e₂ ⊢
    split_ifs at e₂ ⊢ with u
    · refine ⟨rfl, rfl, rfl, rfl, fun l c x => ?_, fun l c x => ?_, fun _ _ x => .inl x, fun l c x => ?_⟩
      · have x : (s.front.move j b .passed).stage l c = .fresh := x
        rw [stage_move] at x; split_ifs at x; exact x
      · have x : (s.front.move j b .passed).stage l c = .locked := x
        rw [stage_move] at x; split_ifs at x; exact x
      · have x : (s.front.move j b .passed).stage l c = .passed := x
        rw [stage_move] at x; split_ifs at x with v
        · obtain ⟨rfl, rfl⟩ := v; exact .inr ⟨K, update_self .., e₄⟩
        · refine .inl ⟨x, fun K' y => ?_⟩
          show update s.front.chosen b (some K) c = some K'
          by_cases z : c = b
          · subst z; rw [update_self, u.2.2 K' y]
          · rw [update_of_ne z, y]
    · exact Soft.same
  case hold j y =>
    refine ends_ite (fun e => Ends.map ((ends_stepped key N _ s).mono fun r u => ?_)) fun _ => Soft.same
    obtain ⟨a, b, c, d, f, g⟩ := u
    refine ⟨a, b, c, d, fun _ _ x => f ▸ x, fun _ _ x => f ▸ x, fun l a x => (g l a x).imp_right fun z => ?_, fun _ _ x => .inl ⟨f ▸ x, fun _ y => f ▸ y⟩⟩
    cases z; exact e.2
  case commit j a =>
    show Soft s _
    split_ifs <;> exact Soft.same
  case audit => exact ends_ite (fun _ => ends_map fun _ => .same) fun _ => Soft.same
  case sums => exact ends_ite (fun _ => ends_then fun _ => ends_then fun _ => Soft.same) fun _ => Soft.same
  case single => exact ends_ite (fun _ => ends_map fun _ => .same) fun _ => Soft.same
  case dismiss j b =>
    refine ⟨rfl, rfl, rfl, rfl, fun l c x => ?_, fun l c x => ?_, fun _ _ x => .inl x, fun l c x => .inl ⟨?_, fun _ y => y⟩⟩
    all_goals
      have x : (s.front.move j b .gone).stage l c = _ := x
      rw [stage_move] at x; split_ifs at x; exact x
  case late x =>
    refine Ends.map ((ends_stepped key N _ s).mono fun r u => ?_)
    obtain ⟨a, b, c, d, -, g⟩ := u
    have t : taken x = none := by
      cases x with
      | call y _ => cases y <;> first | rfl | exact h.elim
      | _ => rfl
    have n : (s.front.note ∅ (.late x)).chosen = s.front.chosen ∧ ∀ l c, (s.front.note ∅ (.late x)).stage l c = s.front.stage l c ∨
        (s.front.note ∅ (.late x)).stage l c = .gone := by
      cases x with
      | call y _ =>
        cases y with
        | restart j =>
          refine ⟨rfl, fun l c => ?_⟩
          simp only [Front.note]
          by_cases z : l = j
          · subst z; rw [update_self]; split_ifs with v; exacts [.inl v.symm, .inr rfl]
          · rw [update_of_ne z]; exact .inl rfl
        | _ => exact ⟨rfl, fun _ _ => .inl rfl⟩
      | _ => exact ⟨rfl, fun _ _ => .inl rfl⟩
    have m {l c t} (x' : (s.front.note ∅ (.late x)).stage l c = t) (ne : t ≠ .gone) : s.front.stage l c = t :=
      (n.2 l c).elim (fun z => z.symm.trans x') fun z => (ne (x'.symm.trans z)).elim
    exact ⟨a, b, c, d, fun _ _ z => m z nofun, fun _ _ z => m z nofun, fun l a z => .inl ((g l a z).resolve_right (by rw [t]; nofun)),
      fun _ _ z => .inl ⟨m z nofun, fun _ y => n.1 ▸ y⟩⟩
  all_goals exact Soft.same
variable {key}
theorem orderly_send (i : Inv key s w G) {j a} (h : .attempt a ∈ s.has j) (m : j ∈ members a) :
    Orderly (op (Y := Y) (.send (j, a))) G fun _ G' => G' = G := ⟨i.taken j a h m, fun _ => rfl⟩
/-- The moves of the holders act in order and keep the invariant. -/
theorem orderly_moving (i : Inv key s w G) (x : Y.firm.Move) (h : Stays x) :
    Orderly (moving (C := C) (C' := C') N key x s) G fun r G' => Inv key r.2 w G' := by
  have plain : Orderly (moved (C := C) (C' := C') N false key x s : Ops Y _) G fun r G' => Inv key r.2 w G' :=
    (Orderly.quiet (calls_moved N false key x s) (ends_moved key N x h s) G).mono fun r G' u => u.2 ▸ i.soft u.1
  have par {α : Type} (y : Y.firm.Whole α) : Orderly (party y : Ops Y α) G fun _ G' => G' = G :=
    (Orderly.quiet (calls_party y 0) (Ends.all _) G).mono fun _ _ u => u.2
  cases x
  case ask z =>
    cases z
    case leaf => exact ⟨trivial, fun _ => i⟩
    all_goals exact Orderly.map ((par _).mono fun _ _ u => u ▸ i)
  case commit j a =>
    simp only [moving]
    split_ifs with e m u m
    · exact Orderly.map ((orderly_send i (i.marks j a (by rw [e.2.1.1]; nofun)) m).mono fun _ _ u => u ▸ i.soft .same)
    · exact Orderly.map ((orderly_send i (i.marks j a (by rw [e.2.1.1]; nofun)) m).mono fun _ _ u => u ▸ i.soft .same)
    all_goals first | exact i.soft .same | exact i
  case audit j a =>
    simp only [moving]
    split_ifs with e
    · obtain ⟨⟨x, K, y, z⟩, m⟩ := e
      obtain ⟨K', u, v⟩ := i.passed j _ x
      have : K' = K := Option.some.inj (u.symm.trans y)
      refine Orderly.bind ((par _).mono fun _ _ u => ?_)
      subst u
      exact Orderly.bind ((orderly_send i (v a (this ▸ z)) m).mono fun _ _ u => u ▸ i)
    · exact i
  all_goals exact plain

end RobustTables.Batch.Leaves
