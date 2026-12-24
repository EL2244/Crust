import Ogive.Proof.Shared.Calls
import Ogive.Statement.Front
/-! # Calls of the hash of FIPS 204 by the steps of a front -/
noncomputable section
namespace Ogive.Front
open Classical Finset Function Common Common.Hop Logic
variable {f : Form} {Γ : Setting} {M : Core.Model Γ.ρ} {α X Y : Type} {m : ℕ} {P : α → Prop}

variable (f M) in
/-- The count of calls of the hash below a front. -/
abbrev onFront : Logic (Code f M) := (prog (R := Core.Call.Reply (M := M)) Core.Call.isHash).state (Shadow f Γ)
theorem lifts {p : Below M α} (h : p.Calls Core.Call.isHash m) : (onFront f M).U (p : Code f M α) m := fun _ => Logic.last (of_calls h) fun _ => trivial
theorem uses_core {c : Core.Call M} (h : c.isHash = false) : (onFront f M).U (core c) m := lifts (Prog.Calls.call_zero h _)
theorem uses_draw (p : PMF α) : (onFront f M).U (draw p) m := lifts (Prog.Calls.sample _ _)
theorem uses_write (x : Point f Γ) (v) : (onFront f M).U (write x v) m := onModify _
theorem uses_look (z : Ora f Γ) : (onFront f M).U (look z) z.isLeft.toNat := by
  rcases z with y | z
  · exact lifts (Prog.Calls.call_one _)
  · exact free onGet fun _ _ => onElim (free (uses_draw _) fun _ _ => free (onModify _) fun _ _ => ret) fun _ _ => ret
/-- Honest code makes as many calls below as it makes of this hash. -/
theorem uses_run {p : Ogive.Code f Γ α} (h : (onCode Sum.isLeft).T p m P) : (onFront f M).T (run p) m P := by
  intro s
  obtain ⟨h, l⟩ := h
  induction p generalizing m s with
  | ret a => exact ⟨trivial, l⟩
  | draw d k ih => exact ⟨fun b => (ih b s (h b) (l b)).1, fun b => (ih b s (h b) (l b)).2⟩
  | ask z k ih => exact T.le (L := prog _) (next (uses_look z s) fun r => ih r.1 r.2 (h.2 _) (l _)) (by have := h.1; omega)
theorem uses_toss (k : M.Kind) (x) : (onFront f M).U (toss k x) 0 :=
  free (uses_core rfl) fun _ _ => onIte (fun _ => free (onModify _) fun _ _ => ret) fun _ => ret
theorem uses_fails (A x) : (onFront f M).U (fails A x) 0 :=
  free onGet fun _ _ => onElim (free (uses_draw _) fun _ _ => free (onModify _) fun _ _ => ret) fun _ _ => ret
theorem uses_drawn (A pid S toss j c) : (onFront f M).U (run (drawn A pid S toss j c).run) 0 := uses_run (onRun (Ogive.uses_drawn weighs_fips _ _ _ _ _ _))
theorem each_zero {n : ℕ} {x : Fin n → Code f M α} (h : ∀ i, (onFront f M).U (x i) 0) : (onFront f M).U (each n x) 0 := onEach h
variable (A : Mat) (hid : Seats f Γ → Fin f.groups → Prop) (i : Γ.Party) {k : Keeper f Γ X Y} (pid : Hash)
theorem uses_commit (h : k.Short) (a K) : (onFront f M).T (commit A hid i k pid a K) 0 (·.2.Short) :=
  onElim (gives h) fun _ _ => free (uses_draw _) fun _ _ => onElim (gives (h.setPool _ _)) fun _ _ =>
    free (each_zero fun _ => each_zero fun _ => onIte (fun _ => onIte (fun _ => uses_fails _ _) fun _ => umap (uses_drawn _ _ _ _ _ _)) fun _ => ret) fun _ _ =>
    onIte (fun _ => gives ((h.setPool _ _).drop _)) fun _ => free (onModify _) fun _ _ => gives ((h.setPool _ _).setBlock _ _)
variable {first : Hash × ℕ → Code f M Unit} (hf : ∀ x, (onFront f M).U (first x) 0)
include hf
theorem uses_complete (P : Pool f Γ X) (a K cm sum slot) : (onFront f M).U (complete A hid pid P a K cm sum first slot) 0 :=
  free onGet fun _ _ => free (each_zero fun _ => onIte (fun _ => free (hf _) fun _ _ => free onGet fun _ _ => free (uses_core rfl) fun _ _ =>
      each_zero fun _ => onIte (fun _ => ret) fun _ => umap (uses_drawn _ _ _ _ _ _)) fun _ => ret) fun _ _ =>
    free (void (each_zero fun _ => onIte (fun _ => free (uses_draw _) fun _ _ => free (uses_run (uses_sdOf weighs_fips _ _ _ _)) fun _ _ => uses_write _ _)
      fun _ => ret)) fun _ _ => onIte (fun _ => onModify _) fun _ => ret
theorem uses_open (h : k.Short) (a K cm sum slot) : (onFront f M).T («open» A hid i k pid a K cm sum first slot) 0 (·.2.Short) := by
  refine onElse (Inv := Keeper.Short) (h.setBlock _ _) <| free (onNeed _) fun P _ => free (onLift onGet) fun _ _ => free (onTest _) fun _ _ => onLift ?_
  refine free (uses_run (uses_H weighs_fips _)) fun ct _ => free (uses_run (uses_gates weighs_fips _ fun l => (P.S l, i, ct))) fun _ _ =>
    free (uses_run (uses_gates weighs_fips _ fun l => (i, P.S l, ct))) fun _ _ => free (onModify _) fun _ _ => free onGet fun _ _ => ?_
  have e {j : Salt → Salt × (Fin f.places → Salt)} {b} : (onFront f M).T (run (sdOf i pid a K) >>= fun y => pure (j y, k.setBlock (pid, a) b)) 0 (·.2.Short) :=
    Logic.last (uses_run (uses_sdOf weighs_fips _ _ _ _)) fun _ => h.setBlock _ _
  exact onIte (fun _ => free (uses_complete _ _ _ hf _ _ _ _ _ _) fun _ _ => e) fun _ => e
omit hf in
theorem uses_place (d₁ mu coin) {also : Attempt → Pick → Code f M Bool} (ha : ∀ x p, (onFront f M).U (also x p) 0) (l n) :
    (onFront f M).option.U (place d₁ mu coin also l n) 0 := by
  induction l generalizing n with
  | nil => exact ret
  | cons x l ih =>
    refine free (onLift onGet) fun _ _ => free (onTest _) fun _ _ => free (onNeed _) fun _ _ => free (umk (uses_core rfl)) ?_
    rintro ⟨u, p, b⟩ -
    exact free (onLift (uses_write _ _)) fun _ _ => free (onLift (onElim ret fun _ _ => ha _ _)) fun _ _ => onIte (fun _ => ret) fun _ => umap (ih _)
end Ogive.Front
