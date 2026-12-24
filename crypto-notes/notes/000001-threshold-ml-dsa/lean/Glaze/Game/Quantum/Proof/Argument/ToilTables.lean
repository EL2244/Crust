import Glaze.Game.Quantum.Proof.Argument.ToilCode
import Glaze.Game.Quantum.Proof.Argument.Routed
import Glaze.Game.Proof.Argument.Masks
/-! # The two worlds on a table that holds the tries apart -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Toil
open Common hiding Vec box map_bind
open Common.Hop Function Classical Tables
open _root_.Quantum.Extract (Call)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α β σ : Type}

/-- A route that sends each point to a point of its own. -/
theorem Has.routed {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {x φ} (h : Has ν x φ)
    (r : (z : Z) → Prog Z' V' (V z)) (back : Z' → Option Z)
    (e : ∀ z, ∃ y, ∃ m : V' y → V z, r z = m <$> call y ∧ (ν' y).map m = ν z ∧ back y = some z) {val : ((z : Z') → V' z) → (z : Z) → V z}
    (u : ∀ g z, fixed g (r z) = .pure (val g z)) : Has ν' x fun g => φ (val g) := by
  obtain ⟨p, rfl, w⟩ := h
  exact ⟨p.via r, by rw [Cells.lazy_route ν ν' r back e], fun g => by rw [KeyOnly.fixed_via g r _ (u g), w]⟩
/-- The points of the last challenge, and its values. -/
abbrev Try (Γ : Setting) := Start Γ × Quotients × Values × ℕ
abbrev Got := {x : Fin 4096 × Finset (Fin 8192) // #x.2 = 27}
instance : Nonempty Got := let ⟨s, _, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 8192))) (n := 27) (by simp); ⟨⟨(0, s), h⟩⟩
theorem got_law : (Common.unif Got).map Subtype.val = given (Common.unif (Fin 4096 × Finset (Fin 8192))) fun x => #x.2 = 27 := by
  convert (Game.Argument.given_unif _).symm
abbrev All (Γ : Setting) := Both Γ ⊕ Try Γ
abbrev All.Ans : All Γ → Type := Two Both.Ans fun _ => Got
def All.law : (z : All Γ) → PMF z.Ans := laws Both.law fun _ => Common.unif Got
instance (z : All Γ) : Countable z.Ans := by cases z <;> infer_instance
/-- The table of a world, where `W` holds the tries that were written. -/
def seen (G : (z : All Γ) → z.Ans) (W : Try Γ → Option Got) : (z : Both Γ) → z.Ans
  | .inl (.inl (.finish t q v n)) => ((W (t, q, v, n)).getD (G (.inr (t, q, v, n)))).1
  | z => G (.inl z)
def split : (z : Both Γ) → Prog (All Γ) All.Ans z.Ans
  | .inl (.inl (.finish t q v n)) => Subtype.val <$> call (R := All.Ans) (.inr (t, q, v, n))
  | z => call (R := All.Ans) (.inl z)
def unsplit : All Γ → Option (Both Γ) | .inl z => some z | .inr x => some (.inl (.inl (.finish x.1 x.2.1 x.2.2.1 x.2.2.2)))
variable (C : Finset (Party Γ.ρ)) (cap : ℕ) (run : Uses' Γ σ) (s : σ) (D : Plays Γ)
abbrev hosts := serving C cap (fun z (s : Bench Γ × σ) => (·, s) <$> s.1.read z) run
theorem has_plain : Has All.law (truly (world₄ C cap run s fun a _ => a) D id) fun G =>
    val (fun x s => fixed (Tables.answers (seen G fun _ => none)) (hosts C cap run x s)) (fun a _ => indB (decide a)) D ({}, {}, s) := by
  refine Has.routed (has_world C cap run s D) split unsplit (fun z => ?_) (val := fun G => seen G fun _ => none) fun G z => ?_
  · rcases z with (z | z) | z
    · cases z
      case finish t q v n => exact ⟨.inr (t, q, v, n), Subtype.val, rfl, got_law, rfl⟩
      all_goals exact ⟨.inl _, id, rfl, PMF.map_id _, rfl⟩
    all_goals exact ⟨.inl _, id, rfl, PMF.map_id _, rfl⟩
  · rcases z with (z | z) | z
    · cases z <;> rfl
    all_goals rfl

/-! ## The private tries are drawn by blocks, at the first read -/
abbrev Spots (Γ : Setting) := (_ : Name Γ × ℕ) × Fin (2 ^ 20)
abbrev Blocks (Γ : Setting) := Name Γ × ℕ → Option (Fin (2 ^ 20) → Got)
def place (n : ℕ) : Fin (2 ^ 20) := ⟨n % 2 ^ 20, Nat.mod_lt _ (by positivity)⟩
def spread : (z : Both Γ) → Prog (All Γ ⊕ Spots Γ) (Two All.Ans fun _ => Got) z.Ans
  | .inl (.inr c) => Subtype.val <$> call (R := Two All.Ans fun _ => Got) (.inr ⟨(c.1, c.2 / 2 ^ 20), place c.2⟩)
  | .inl (.inl (.finish t q v n)) => Subtype.val <$> call (R := Two All.Ans fun _ => Got) (.inl (.inr (t, q, v, n)))
  | z => call (R := Two All.Ans fun _ => Got) (.inl (.inl z))
def unspread : All Γ ⊕ Spots Γ → Option (Both Γ) | .inl y => unsplit y | .inr c => some (.inl (.inr (c.1.1, 2 ^ 20 * c.1.2 + c.2)))
theorem spread_route (z : Both Γ) : ∃ y, ∃ m : Two All.Ans (fun _ : Spots Γ => Got) y → z.Ans, spread z = m <$> call y ∧
    (laws All.law (fun _ => Common.unif Got) y).map m = z.law ∧ unspread y = some z := by
  rcases z with (z | z) | z
  · cases z
    case finish t q v n => exact ⟨.inl (.inr (t, q, v, n)), Subtype.val, rfl, got_law, rfl⟩
    all_goals exact ⟨.inl (.inl _), id, rfl, PMF.map_id _, rfl⟩
  · exact ⟨.inr _, Subtype.val, rfl, got_law, by simp only [unspread, place, Nat.div_add_mod]⟩
  · exact ⟨.inl (.inl _), id, rfl, PMF.map_id _, rfl⟩
theorem unif_inst (i j : Fintype α) [Nonempty α] : @Common.unif α i _ = @Common.unif α j _ := by rw [Subsingleton.elim i j]
def whole : PMF (Fin (2 ^ 20) → Got) := Common.unif _
/-- What answers the calls of a world, with the blocks of tries drawn so far. -/
def tried (G : (z : All Γ) → z.Ans) (c : Call (Cell Γ) (Tag Γ) (Apart Γ)) (T : Blocks Γ) : PMF (c.Reply Dig Apart.Ans × Blocks Γ) :=
  lawWith (fun y T => fixed G (keeps (fun _ => whole) y T))
    ((Cells.sink c).via fun z => (spread z).via (curried (W := fun _ => Fin (2 ^ 20)) (U := fun _ _ => Got))) T
theorem has_tried : Has All.law (truly (world₄ C cap run s fun a _ => a) D id) fun G =>
    val (Common.under (tried G) (hosts C cap run)) (fun a _ => indB (decide a)) D (({}, {}, s), fun _ => none) := by
  let F := world₄ C cap run s fun a _ => a
  let p := (fun a => decide a) <$> Cells.sunk (F.run D)
  refine ⟨aside (fun _ => whole) ((p.via spread).via (curried (W := fun _ => Fin (2 ^ 20)) (U := fun _ _ => Got))), ?_, fun G => ?_⟩
  · have e := tables.2.1 _ _ _ _ All.law (fun _ : Name Γ × ℕ => Fin (2 ^ 20)) (fun _ _ => Got) (p.via spread)
    rw [Cells.lazy_route Both.law _ spread unspread spread_route] at e
    rw [ExpandA.Swap.lazy_aside, Cells.truly_eq]
    refine congrArg ENNReal.toReal (Eq.trans ?_ (Eq.trans (congrArg (· true) e.symm) ?_))
    · rw [lazy_map, map_true]
      refine congrArg (mean _) (funext fun b => ?_)
      by_cases h : b <;> simp [indB, h]
    · exact congrArg (fun w => lazy (laws All.law fun _ => w) _ _ true) (unif_inst ..)
  · simp only [p, F, aside, Cells.sunk, Cells.run_world, via_via, Common.via_map, serve_map, Hop.fixed_map, fixed_serve, map_true,
      Common.avg_eq_mean, mean_map, Hop.val, lawWith_via]
    refine Eq.trans ?_ (mean_lawWith_serve (tried G) (hosts C cap run) D _ _ fun r => indB (decide r.1.1))
    unfold tried; simp only [lawWith_via]
variable (G : (z : All Γ) → z.Ans) (T : Blocks Γ)
theorem tried_quiet {c : Call (Cell Γ) (Tag Γ) (Apart Γ)} (h : Quiet c) (W) : tried G c T = .pure (Tables.answers (seen G W) c, T) := by
  rcases c with c | _ | z | _
  · exact PMF.pure_bind ..
  · exact h.elim
  · cases z <;> first | exact PMF.pure_bind .. | exact (h rfl).elim
  · exact h.elim
theorem tried_finish (t q v n) : tried G (.other (.inl (.finish t q v n))) T = .pure ((G (.inr (t, q, v, n))).1, T) := PMF.pure_bind ..
theorem tried_some {b : Name Γ} {i : ℕ} {f} (l : i < 2 ^ 20) (h : T (b, 0) = some f) :
    tried G (.other (.inr (b, i))) T = .pure ((f (place i)).1, T) := by
  show PMF.bind (fixed G (keeps (fun _ => whole) (.inr (b, i / 2 ^ 20)) T)) _ = _
  rw [Nat.div_eq_of_lt l, keeps, h]
  exact PMF.pure_bind ..
theorem tried_none {b : Name Γ} (h : T (b, 0) = none) :
    tried G (.other (.inr (b, 0))) T = whole.map fun f => ((f (place 0)).1, update T (b, 0) (some f)) := by
  show PMF.bind (fixed G (keeps (fun _ => whole) (.inr (b, 0 / 2 ^ 20)) T)) _ = _
  rw [Nat.zero_div, keeps, h, Hop.fixed_map, KeyOnly.fixed_sample, PMF.bind_map]
  refine congrArg whole.bind (funext fun f => ?_)
  show PMF.pure ((f (place 0)).1, _) = PMF.pure _
  congr!

end Glaze.Game.Quantum.Argument.Toil
