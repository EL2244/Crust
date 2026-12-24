import LargeTables.Proof.Wire.ThinTools
import MoulinTables.Proof.Wire.Ends.Counts

/-! # The first host without its state, and code that reads no cover -/
noncomputable section
namespace LargeTables.Wire.Thin
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open MoulinCores (coupled_maps coupled_binds coupled_seq Blur Chal)
open MoulinCores.Wire.Locks (Reads)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) {α β γ : Type}
attribute [local irreducible] Common.each

def ans : (x : Op R) → OnCells R x.Val
  | .cell c => cell c | .own y => onTables y.read | .hash z => cell (.table (.hash z)) | .opens _ => pure () | .probe _ q => q.check C C'
theorem first_eq : first (R := R) C C' = fun x S => (·, S) <$> ans C C' x := by funext x S; cases x <;> rfl
abbrev Board (R : Rings p) := (x : Post R) → Rec R × Mem R → Ops R (x.Reply × Rec R × Mem R)
def flat (h : Board R) (x : Post R) (s : Rec R × Mem R) : OnCells R (x.Reply × Rec R × Mem R) := (h x s).via (ans C C')
def value (h : Board R) (D : Env R Prop) (s : Rec R × Mem R) (T : Cells R) : ℝ≥0∞ := mean (law (D.serve (flat C C' h) s) T) fun r => ind r.1.1
theorem win_eq (h : Board R) (D : Env R Prop) : win₁ C C' (beside' h D) = value C C' h D ({}, {}) fun _ => none := by
  rw [win₁, under', first_eq, serve_still, beside', via_map, via_serve, Functor.map_map, mean_lawWith_map]; rfl

def DryCell (c : Cell R) : Prop := ∀ κ, c ≠ .cover κ
def DryOp : Op R → Prop | .cell c => DryCell c | .probe _ (.keeper ..) => False | _ => True
abbrev Dry (q : Ops R α) : Prop := Reads DryOp q
theorem dry_tables (q : Plain R α) : Reads DryCell (onTables q) :=
  reads_via (A' := fun _ => True) (fun | .inr _, _ => ⟨nofun, fun _ => trivial⟩) (reads_all q)
theorem dry_via {q : Ops R α} (h : Dry q) : Reads DryCell (q.via (ans C C')) := reads_via (fun x hx => by
  rcases x with c | y | z | U | ⟨ok, ⟨c, k⟩ | _⟩
  · exact ⟨hx, fun _ => trivial⟩
  · exact dry_tables _
  · exact ⟨nofun, fun _ => trivial⟩
  · trivial
  · exact Reads.map _ ⟨nofun, fun _ => trivial⟩
  · exact hx.elim) h
theorem dry_op {x : Op R} (h : DryOp x) : Dry (op x) := ⟨h, fun _ => trivial⟩
theorem dry_sample (l : PMF α) : Dry (R := R) (sample l) := fun _ => trivial
theorem dry_ops (q : Plain R α) : Dry (ops q) := reads_via (A' := fun _ => True) (fun
  | .inr (.hash _), _ => dry_op trivial | .inr (.pads _), _ | .inr (.key ..), _ | .inr (.mac ..), _ => dry_op nofun) (reads_all q)
theorem via_ops (q : Plain R α) : (ops q).via (ans C C') = onTables q := by
  rw [ops, via_via, onTables]
  congr 1; funext z
  rcases z with z | z
  · exact z.elim
  · cases z <;> exact via_call ..
theorem dry_keys (S u v i) : Dry (keysO (R := R) C S u v i) := reads_each fun _ => reads_ite (dry_op nofun) trivial
theorem dry_total (B j J chals l) : Dry (namedTotal (R := R) C B j J chals l) := by
  cases l with
  | number v => exact reads_ite (dry_keys C _ _ _ _) (dry_sample _)
  | release v => exact (dry_sample _).bind fun _ => reads_each fun _ => reads_ite (reads_ite ((dry_keys C _ _ _ _).map _) ((dry_keys C _ _ _ _).map _)) trivial
  | _ => trivial
theorem dry_bodies (j l) : Dry (bodiesO (R := R) j l) := by
  cases l with
  | release v => exact Reads.map _ (reads_each fun _ => reads_ite (dry_op trivial) trivial)
  | _ => trivial
theorem dry_unwrap (J chals v y M) : Dry (unwrapO (R := R) C C' J chals v y M) := by
  unfold unwrapO
  refine reads_foldlM (fun _ l => ?_) _ _
  exact (dry_op (x := .cell (.table (.key .wrap v 0 l))) nofun).bind fun _ => (dry_ops _).bind fun _ => by trivial
theorem dry_unlock (J chals v i M) : Dry (unlockO (R := R) C C' J chals v i M) := by
  unfold unlockO
  refine reads_foldlM (fun _ l => ?_) _ _
  exact (dry_op (x := .cell (.table (.key .lock v i l))) nofun).bind fun _ => by trivial

theorem leaves_foldlM {Q : Type} {Y : Q → Type} {P : β → Prop} {f : β → α → Prog Q Y β} (h : ∀ b x, P b → Leaves P (f b x)) (l : List α) {b : β} (hb : P b) :
    Leaves P (l.foldlM f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih => rw [List.foldlM_cons]; exact MoulinTables.Wire.Ends.leaves_bind (h b x hb) fun _ => ih
open MoulinTables.Wire.Ends.Tally in
theorem opened_unwrap (J chals v y) (M : Mem R) :
    Leaves (·.opened = update M.opened v (some (J.numbersOf C' chals v y))) (unwrapO C C' J chals v y M) :=
  leaves_foldlM (fun _ _ h => after _ fun _ => after _ fun _ => h) _ rfl
open MoulinTables.Wire.Ends.Tally in
theorem opened_unlock (J chals v i) (M : Mem R) {o} (h : M.opened = o) : Leaves (·.opened = o) (unlockO C C' J chals v i M) := by
  unfold unlockO
  refine leaves_foldlM (P := fun M : Mem R => M.opened = o) (fun _ _ h => ?_) _ h
  exact after _ fun _ => h

abbrev lawO (q : Ops R α) (T : Cells R) : PMF (α × Cells R) := law (q.via (ans C C')) T
/-- The tables agree off covers, and the first has the covers of T₀. -/
def Near (T₀ T T' : Cells R) : Prop := (∀ c, DryCell c → T c = T' c) ∧ ∀ κ, T (.cover κ) = T₀ (.cover κ)
theorem front {Rel : β × Cells R → γ × Cells R → Prop} {q : Ops R α} (hq : Dry q) {P : α → Prop} (hP : Leaves P q) {f : α → Ops R β} {g : α → Ops R γ}
    {T₀ T T' : Cells R} (e : Near T₀ T T') (h : ∀ a U U', P a → Near T₀ U U' → Coupled Rel 1 0 (lawO C C' (f a) U) (lawO C C' (g a) U')) :
    Coupled Rel 1 0 (lawO C C' (q >>= f) T) (lawO C C' (q >>= g) T') := by
  simp only [lawO, law, via_bind, lawWith_seq]
  refine coupled_seq (same_on (dry_via C C' hq) e.1) ?_
  rintro ⟨a, U⟩ ⟨a', U'⟩ ⟨⟨rfl, b, c⟩, d⟩
  exact h a U U' (lawWith_leaves (MoulinTables.Wire.Ends.leaves_via _ hP) _ _ d) ⟨b, fun κ => (c _ fun k => k κ rfl).trans (e.2 κ)⟩
theorem leaves_true (q : Ops R α) : Leaves (fun _ => True) q := by
  induction q with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem via_covers (v : View p) : (coversO (R := R) v).via (ans C C') = readSome (fun i : Fin 16 => i.val < v.list.positions.length) fun i => (position v i).kit := by
  simp only [coversO, coversWith, readSome, via_each, via_ite, op, via_call, via_pure]
  congr 1
theorem covers_cells (v : View p) : coversWith (fun κ => cell (R := R) (.cover κ)) v =
    readSome (fun i : Fin 16 => i.val < v.list.positions.length) fun i => (position v i).kit := by
  simp only [coversWith, readSome]

/-- The strict test, where a view that has not opened reads nothing. -/
def midTest (j : p.Party) (v : View p) (π : Proof R) (B : Rec R) (M : Mem R) : Ops R Prop :=
  if numbered v ∈ B.opened then probed C C' True j v π B M else pure False
def midO := board (R := R) C (lockSend C C' byCovers) (midTest C C') True
theorem blur_mid (x : Post R) (s) : Blur Cell.law (flat C C' (lockO C C') x s) (flat C C' (midO C C') x s) := by
  unfold flat lockO midO board
  split_ifs
  · cases x with
    | test j v π =>
      dsimp only
      rw [via_map, via_map, midTest]
      split_ifs with c
      · exact .refl _
      · rw [← bind_pure_comp, ← bind_pure_comp]
        refine Blur.left ?_ _
        rw [probed]
        cases s.1.jobs (.number (numbered v)) with
        | none => exact .refl _
        | some y =>
          simp only [Option.elim_some, if_neg c, pure_bind, forall_const, and_false, ← bind_pure_comp, via_bind]
          exact Blur.drop _ _
    | _ => exact .refl _
  · exact .refl _
theorem value_mid (D : Env R Prop) (s T) : value C C' (lockO C C') D s T = value C C' (midO C C') D s T := by
  have := congrArg (fun l => mean l fun r => ind r.1) (Blur.serve (blur_mid C C') D s _ pure T)
  simp only [bind_pure, Blur.lazy_ro, mean_map] at this
  exact this

end LargeTables.Wire.Thin
