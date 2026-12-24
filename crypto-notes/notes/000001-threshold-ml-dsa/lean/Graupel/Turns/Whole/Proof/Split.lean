import Graupel.Turns.Whole.Proof.Real
import Graupel.Turns.Whole.Proof.TopPlan
import Graupel.Turns.Whole.Proof.Walk
/-! # Graupel with tokens: a forgery is clean or a member was barred, and no member is barred if no approver is allowed -/
noncomputable section
namespace Graupel.Turns.Whole
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (map_then then_map lazy_of_fixed)
open Graupel.Proof.Hops.Tool
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

/-- The run of the real game up to its last step. -/
def reached (A : Adversary F Z α) : Prog Oracle Oracle.Ans (α × Conf F Z × Unit) :=
  opening F Z C (fun z => call (Sum.inl z)) >>= fun y => (A y.1).serve
    (hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => primitives F p.keys)) (y.2, ())
theorem chance_reached (win : Goal (scheme F Z) α) (A : Adversary F Z α) : chance F Z win C A = (lazy Oracle.dist
    (reached F Z C A >>= fun r => (fun b => decide b) <$> win r.1 r.2.1) (fun _ => none) true).toReal := by
  rw [chance_eq_run]
  simp only [run, play, reached, via_self, map_then, Proof.Text.then_assoc]

/-! ## The split -/
/-- A message that is not signed at the first count is not signed at the second. -/
theorem unsigned_answered {moment w f} (h : Unsigned F Z moment w f) : Unsigned F Z .answered w f := by
  cases moment with
  | answered => exact h
  | approved =>
    rintro rid y k line ⟨r, for', enough, all, exact'⟩
    refine h rid k line ⟨r, for', enough.trans (Finset.card_le_card fun c m => ?_), fun c m o => (all c m o).1, exact'⟩
    simp only [Finset.mem_filter] at m ⊢
    exact ⟨m.1, m.2.imp And.left id⟩
theorem fixed_decide (g : (x : Q) → R x) (p : Prog Q R Prop) :
    fixed g ((fun b => decide b) <$> p) true = avg (fixed g p) fun b => indB (decide b) := by rw [fixed_map, map_true]
theorem split : Split := fun _ F Z C A _ _ moment => by
  rw [chance_reached, chance_reached, chance_reached, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add]
  refine avg_le_avg fun r _ => ?_
  rw [fixed_decide, fixed_decide, fixed_decide]
  simp only [clean, goal, Model.forged, seq_eq_bind_map, map_then, then_map, Proof.Text.then_assoc, fixed_bind,
    fixed_map, Hyb.avg_bind', avg_map, fixed_pure, avg_pure, pure_bind]
  rw [← avg_const (fixed g ((model F Z).valid r.2.1.log 4 r.1)) (avg (fixed g (barred F Z r.1 r.2.1)) _), ← Hyb.avg_add]
  refine avg_le_avg fun a _ => ?_
  rw [← Hyb.avg_add, ← avg_const (fixed g (barred F Z r.1 r.2.1)) (indB _)]
  refine avg_le_avg fun b _ => ?_
  by_cases h : a ∧ Unsigned F Z moment r.2.1.log r.1
  · have := unsigned_answered F Z h.2
    by_cases hb : b <;> simp [indB, h, hb, this]
  · simp only [h, decide_false, indB]; simp

/-! ## With no approvers -/
theorem input_opening {p : Secrets} {cmd S rid I msg y} (a : asked cmd = some (S, msg, rid, I))
    (e : input Z p (.inl cmd) = some y) : y = .opening S rid I msg := by
  unfold asked at a
  split at a <;> cases a <;> simp only [input] at e <;> split_ifs at e <;> exact (Option.some.inj e).symm
/-- Each signer set of a first online round lies in the crew. -/
def Inside (w : Log (scheme F Z)) : Prop := ∀ c run cmd S msg rid I view A masked gates, asked cmd = some (S, msg, rid, I) →
  .step c run (.inl cmd) (Output.openers view A masked gates) [] ∈ w.events → S ⊆ A
theorem leaves_serve {Q' : Type} {R' : Q' → Type} {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (step : ∀ x s, I s → Leaves (fun y => I y.2) (h x s)) (p : Prog Q R β) : ∀ s, I s → Leaves (fun y => I y.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ i => i
  | draw q k ih => exact fun s i b => ih b s i
  | ask x k ih => exact fun s i => leaves_bind (p := h x s) (step x s i) fun y j => ih y.1 y.2 j
theorem inside_reached (no : Z.approvers = false) (A : Adversary F Z α) :
    Leaves (fun r => Inside F Z r.2.1.log) (reached F Z C A) := by
  refine leaves_bind (leaves_opening F Z C _) fun y h => leaves_serve (I := fun c : Conf F Z × Unit => Inside F Z c.1.log)
    (fun x ⟨g, u⟩ i => ?_) _ _ fun _ _ _ _ _ _ _ _ _ _ _ _ m => ?_
  swap
  · rw [h.1.1] at m
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  rcases x with z | ⟨j, r, x⟩ | j | ⟨_, x⟩
  · exact leaves_map _ fun _ => i
  · rw [hosting_step]
    split_ifs
    swap; · exact i
    refine Proof.Text.leaves_then (P := fun y => ∀ cmd S msg rid I view A masked gates, x = .inl cmd →
      asked cmd = some (S, msg, rid, I) → y.1.1 = .openers view A masked gates → S ⊆ A) ?_
      fun y k c run cmd S msg rid I view A masked gates a m => ?_
    swap
    · rcases List.mem_cons.1 m with e | m
      · injection e with _ _ e₁ e₂; exact k _ _ _ _ _ _ _ _ _ e₁.symm a e₂.symm
      · exact i _ _ _ _ _ _ _ _ _ _ _ a m
    cases e : input Z (g.state j : State E).secrets x with
    | none => exact nofun
    | some y =>
      refine Proof.Text.leaves_then (Proof.Text.leaves_via (leaves_step Z (g.state j) r y) _) fun v k => ?_
      rintro cmd S msg rid I view A masked gates rfl a o
      obtain rfl := input_opening Z a e
      cases k <;> cases o
      next e' _ opens => cases e'; exact opens.2.1.resolve_left (by simp [no])
  · exact i
  · exact x.elim
theorem noApprovers : NoApprovers := fun _ F Z C _ A no => by
  rw [chance_reached]
  refine (congrArg ENNReal.toReal (le_antisymm ?_ zero_le)).trans ENNReal.toReal_zero
  have all (g : (z : Oracle) → z.Ans) :
      fixed g (reached F Z C A >>= fun r => (fun b => decide b) <$> barred F Z r.1 r.2.1) true = 0 := by
    have : Leaves (· = false) (reached F Z C A >>= fun r => (fun b => decide b) <$> barred F Z r.1 r.2.1) := by
      refine leaves_bind (inside_reached F Z C no A) fun r i => Proof.Text.leaves_then (P := Not)
        (leaves_bind (leaves_true _) fun μ _ => ?_) fun _ h => decide_eq_false h
      rintro ⟨c, run, cmd, S, msg, rid, I, view, D, masked, gates, o, x, earlier, a, m, -, j, js, -⟩
      exact (Finset.mem_sdiff.1 js).2 (i _ _ _ _ _ _ _ _ _ _ _ a m (Finset.mem_sdiff.1 js).1)
    exact (PMF.apply_eq_zero_iff _ _).2 fun m => nomatch mem_fixed this g _ m
  simpa [lazy_pure] using lazy_le Oracle.dist _ (pure false) (pure false) 0 0 fun g => (all g).le.trans zero_le
end Graupel.Turns.Whole
