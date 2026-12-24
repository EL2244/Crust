import LargeTables.Proof.Wire.Ends.Real.Step

/-! # All moves keep the relation -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares)
variable {p : Profile} {R : Rings p} {g : Bytes → Out} {C C' : Finset p.Party} {Q : ℕ} {ν : Shares → PMF Pair} {key : Key}
variable {s : State R} {B : Rec R} {M : Mem R} {T : Cells R} {m : p.Party → Mine R} {w : Item → Option (p.Party → Mine R → Mine R)} {TX : Tab (XVal R)}

theorem item_key (y : Item) (M : Mine R) (k) : item y { M with key := k } = item y M := rfl
theorem rel_share (r : Rel g C C' key (stock s m w, TX) ((s, B, M), T)) {m' m'' : p.Party → Mine R}
    (W : Inv g C C' key { s with shared := True, desk := { s.desk with mine := m'' } } B) (h₁ : ∀ j z, item z (m' j) = item z (m j)) (y)
    (h₂ : ∀ j, (m' j).key = keyPoints C' key.2 y j ∧ (m'' j).key = keyPoints C' 0 y j) :
    Rel g C C' key (⟨{ s.desk with mine := m' }, s.vault, True, w⟩, TX) (({ s with shared := True, desk := { s.desk with mine := m'' } }, B, M), T) := by
  refine ⟨W, r.set, rfl, rfl, rfl, rfl, rfl, r.cells, ⟨r.points.unnamed, fun z u seen e => ?_, fun _ => ⟨y, h₂⟩⟩, r.noise⟩
  obtain ⟨d, a, b, c⟩ := r.points.named z u seen e
  exact ⟨d, a, b, fun j h => (h₁ j z).trans (c j h)⟩
theorem beside_move (x : Move R) : besideReal g C C' Q ν key true (.inr (.move x)) (s, B, M) = served C C' (outerTurn g C C' Q ν key (.move x) s) B M :=
  rfl
theorem calm_late (F : Messages (R := R) g C C' key) (r : Rel g C C' key (stock s m w, TX) ((s, B, M), T)) (y : Call p) :
    Calms g C C' Q ν key s B M T m w (.move (.late y)) := by
  have still {x : Call p} (h₁ : ∀ j y, x ≠ .hold j y) (h₂ : ∀ a s, x ≠ .commit a s) := calm_still (g := g) (C := C) (C' := C') (Q := Q) (key := key) (s := s) (B := B)
    (T := T) (m := m) (w := w) r.set h₁ h₂
  have none := calm_none (g := g) (C := C) (C' := C') (key := key) (T := T) (m := m) (w := w) r.set (none : Option (Message R)) r.inv
  cases y with
  | plus κ l i => exact calm_plus r.set κ l i
  | list j l => exact calm_list F r.inv r.set r.points j l
  | number j n t => exact calm_number F r.inv r.set r.points j n t
  | take j a v =>
    intro W
    simp only [turn, Desk.move, outerTurn, outerMove, map_pure, toCells_pure, served_pure, lawWith_pure] at W ⊢
    by_cases e : (j, a) ∈ s.desk.committed
    · rw [if_pos e] at W; rw [if_pos e, if_pos e]
      exact .pure (still (x := .take j a v) (by simp) (by simp) W)
    · rw [if_neg e, if_neg e]
      exact .pure none
  | close j n =>
    intro W
    simp only [turn, Desk.move, outerTurn, outerMove, map_pure, toCells_pure, served_pure, lawWith_pure] at W ⊢
    exact .pure (still (x := .close j n) (by simp) (by simp) W)
  | spend j n =>
    intro W
    simp only [turn, Desk.move, outerTurn, outerMove, map_pure, toCells_pure, served_pure, lawWith_pure] at W ⊢
    exact .pure (still (x := .spend j n) (by simp) (by simp) W)
  | restart j =>
    intro W
    simp only [turn, Desk.move, outerTurn, outerMove, map_pure, toCells_pure, served_pure, lawWith_pure] at W ⊢
    exact .pure (still (x := .restart j) (by simp) (by simp) W)
  | _ =>
    intro _
    simp only [turn, Desk.move, outerTurn, outerMove, map_pure, toCells_pure, served_pure, lawWith_pure]
    exact .pure none

theorem goes (F : Messages (R := R) g C C' key) (r : Rel g C C' key (stock s m w, TX) ((s, B, M), T)) (x : Bytes ⊕ Turn R)
    (W : Always C (outerHost g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B') : Coupled (Ends g C C' key) 1 0
    (lawWith (ro (xlaw ν)) (onX g C C' Q ν key true x (stock s m w)) TX) (lawWith (ro Cell.law) (besideReal g C C' Q ν key true x (s, B, M)) T) := by
  rcases x with z | x
  · simp only [onX, besideReal, outerHost, pure_bind, serve_pure, runOps_pure, map_pure, lawWith_pure]
    exact .pure ⟨rfl, r⟩
  cases x with
  | key => exact of_calm (x := .key) r (calm_key r.set) W
  | make y => exact of_calm (x := .make y) r (calm_make r.set y) W
  | hold j y => exact step_hold r j y W
  | share y =>
    simp only [onX, turn, besideReal, outerHost, outerTurn, pure_bind, serve_pure, runOps_pure, map_pure, toCells_pure, up, via_pure, lawWith_pure] at W ⊢
    by_cases e : s.desk.book.key ≠ none ∧ ¬ s.shared
    · rw [if_pos e] at W; rw [if_pos e, if_pos e]
      exact .pure ⟨rfl, rel_share r W (fun j z => item_key z (m j) _) y fun _ => ⟨Eq.refl _, Eq.refl _⟩⟩
    · rw [if_neg e, if_neg e]
      exact .pure ⟨rfl, r⟩
  | move x =>
    rw [beside_move]
    cases x with
    | commit j a => exact step_commit F r j a W
    | hash z => exact of_calm (x := .move (.hash z)) r (calm_hash r.set z) W
    | release j n D c π => exact of_calm (x := .move (.release j n D c π)) r (calm_release F r.inv r.set r.points j n D c π) W
    | «show» j n i k => exact of_calm (x := .move (.show j n i k)) r (calm_show r.inv r.set j n i k) W
    | late y => exact of_calm (x := .move (.late y)) r (calm_late F r y) W

theorem sim₁ (F : Messages (R := R) g C C' key)
    (K : ∀ x (s : State R) B, Inv g C C' key s B → Always C (outerHost g C C' Q ν key x s) B fun r B' => Inv g C C' key r.2 B') :
    MoulinCores.Sim (Rel (R := R) g C C' key) (under (ro (xlaw ν)) (onX g C C' Q ν key true)) (under (ro Cell.law) (besideReal g C C' Q ν key true)) := by
  rintro x ⟨t, TX⟩ ⟨⟨s, B, M⟩, T⟩ r
  obtain ⟨m, w, rfl⟩ : ∃ m w, t = stock s m w := ⟨_, _, r.stock⟩
  exact Coupled.map ((goes F r x (K x s B r.inv)).mono (fun _ _ e => e) le_rfl le_rfl)

end LargeTables.Wire.Ends.Real
