import KeyMoves.Bytes.Proof.CoreCourse
import KeyMoves.Bytes.Proof.CoreFix
import KeyMoves.Bytes.Proof.CoreLazy
import KeyMoves.Bytes.Proof.CoreLost
import KeyMoves.Bytes.Proof.CoreNamer
import KeyMoves.Bytes.Proof.CoreTable
import KeyMoves.Bytes.Proof.Accident
import KeyMoves.Proof.Open

/-! # Both claims for fixed, distinct public keys -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {F : Frame T} (G : Scene F) (C : Picks (On T)) {α : Type} {γ : ℝ} {calls made held : ℕ}

/-- The world on bytes, on one type of states. -/
abbrev midCode (i : Bool) (A : Prog (@Move T) (fun _ => @Answer T) α) : Prog (Call F) Call.Ans (α × Held T) := A.serve (world (midB C i G.P)) (first T)
/-- The counts of calls and strings. -/
structure Counts (i : Bool) (A : Prog (@Move T) (fun _ => @Answer T) α) (calls made held : ℕ) : Prop where
  oracle : (midCode G C i A).Calls Call.isOracle calls
  encaps : (midCode G C i A).Calls Call.encaps made
  strings : Weighs Move.weight A held
/-- The chance of an accident, and the price of drawing slots late. -/
def mishap (F : Frame T) (γ : ℝ) (calls made held : ℕ) : ℝ≥0∞ := (calls + held : ℕ) * (2 * (calls + held : ℕ) + held + 2) / 2 ^ F.bits +
  (min made calls : ℕ) * ((calls + held : ℕ) + held + 1) * .ofReal γ + held / 2 ^ 256
def late (F : Frame T) (γ : ℝ) (calls held : ℕ) : ℝ≥0∞ := Fintype.card F.Slot * ((calls + held : ℕ) * .ofReal γ)
def onNamer (i : Bool) (A : Prog (@Move T) (fun _ => @Answer T) α) (φ : α × Held T → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lazy G.laws (byteRun G C i A) fun _ => none) fun r => φ (r.1, r.2.1)

variable {G C} {i : Bool} {A A' : Prog (@Move T) (fun _ => @Answer T) α} {φ : α × Held T → ℝ≥0∞}
theorem Counts.sub (h : Counts G C i A calls made held) (s : Sub A' A) : Counts G C i A' calls made held := ⟨s.serve h.oracle, s.serve h.encaps, s.weighs h.strings⟩
theorem eager_namer (hγ : F.suite.Spread γ) (h : Counts G C i A calls made held) (hφ : ∀ a, φ a ≤ 1) :
    eager G.keys G.links (midCode G C i A) φ ≤ onNamer G C i A φ + late F γ calls held ∧
    onNamer G C i A φ ≤ eager G.keys G.links (midCode G C i A) φ + late F γ calls held := by
  rw [onNamer, byteRun_law, ← eager_longer (P := G.P) (view := (·.1))]
  exact ⟨eager_le G hγ (longer_calls h.strings h.oracle) hφ, lazily_le G hγ (longer_calls h.strings h.oracle) hφ⟩
theorem onNamer_eq : onNamer G C i A φ = mean (lawWith (under (ro G.laws) (onBytes G (toldB G C i))) A ((first T, {}), fun _ => none)) fun r => φ (r.1, r.2.1.1) := by
  rw [onNamer, lazy_eq_lawWith, mean_map]; exact mean_lawWith_serve (ro G.laws) _ A _ _ fun r : (α × Held T × Store F) × _ => φ (r.1.1, r.1.2.1)
theorem rare_apart (hγ : F.suite.Spread γ) (hC : i = true → PicksOk F G.P C) (h : Counts G C i A calls made held) (hA : NoDraw A) :
    Rare G.laws (fun ω => let r := solve ω (byteRun G C i A); let r' := solve ω (tableRun G C i A); ¬ (r.1 = r'.1 ∧ (G.case ω r'.2.2.1).Inv C i r.2 r'.2))
      (mishap F γ calls made held) := by
  refine (rare_dies G hγ (hostT_noDraw G C i) (toldB_noDraw G C i) (move_noDraw G) (move_spent G) hA h.strings (calls + held) (min made calls) (first T) {}
    (first T)).mono (fun ω no => by_contra fun d => no (course G hC A (inv_start G ω) (longer_calls h.strings h.oracle) (Nat.zero_add _).le (m := min made calls) ?_
      (Nat.zero_add _).le d)) le_rfl
  rcases min_choice made calls with e | e <;> rw [e]
  exacts [h.encaps, h.oracle.of_le fun c e => by rcases c with _ | _ | _ | (_ | _) | _ | _ | _ <;> first | rfl | cases e]

theorem scene_realizes {A : Prog (@Move T) (fun _ => @Answer T) Prop} {e₁ e₂ e₃ : ℝ} {q₁ q₂ q₃ : ℕ} (hγ : F.suite.Spread γ) (hR : ∀ π, (F.rings π).Ok e₁ e₂ e₃)
    (hC : PicksOk F G.P C) (h : Counts G C false A calls made held) (h' : Counts G C true A calls made held) (h₁ : A.Calls (Move.marks Act.opensCoin) q₁)
    (h₂ : A.Calls Move.weighs q₂) (h₃ : A.Calls (Move.marks Act.tests) q₃) : eager G.keys G.links (midCode G C false A) (fun r => ind r.1) ≤
      eager G.keys G.links (midCode G C true A) (fun r => ind r.1) +
        (2 * late F γ calls held + 2 * mishap F γ calls made held + .ofReal (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)) := by
  have mid : onNamer G C false A (fun r => ind r.1) ≤ onNamer G C true A (fun r => ind r.1) +
      (2 * mishap F γ calls made held + .ofReal (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)) := by
    simp only [onNamer_eq]
    refine le_of_sub _ _ _ _ (fun _ => ind_le_one _) (fun _ => ind_le_one _) A _ _ fun B hB s => ?_
    rw [← onNamer_eq (φ := fun r => ind r.1), ← onNamer_eq (φ := fun r => ind r.1)]
    have a := (rare_apart (i := false) hγ nofun (h.sub s) hB).use (byteRun_noDraw G C false hB) (tableRun_noDraw G C false hB) (φ := fun r => ind r.1) (φ' := fun r => ind r.1)
      (fun _ => ind_le_one _) fun ω e => (not_not.1 e).1 ▸ le_rfl
    have b := table_hop G realizesOpen hR hC (s.calls h₁) (s.calls h₂) (s.calls h₃)
    have c := (rare_apart hγ (fun _ => hC) (h'.sub s) hB).use (tableRun_noDraw G C true hB) (byteRun_noDraw G C true hB) (φ := fun r => ind r.1)
      (φ' := fun r => ind r.1) (fun _ => ind_le_one _) fun ω e => (not_not.1 e).1 ▸ le_rfl
    exact a.trans ((add_le_add_left (b.trans (add_le_add_left c _)) _).trans_eq (by rw [onNamer]; ring))
  exact (eager_namer hγ h fun _ => ind_le_one _).1.trans ((add_le_add_left (mid.trans (add_le_add_left (eager_namer hγ h' fun _ => ind_le_one _).2 _)) _).trans_eq
    (by ring))
theorem scene_notLost (hγ : F.suite.Spread γ) (h : Counts G C false A calls made held) :
    eager G.keys G.links (midCode G C false A) (fun r => ind (Lost F G.P r.2.1.1)) ≤ late F γ calls held + mishap F γ calls made held := by
  refine (eager_namer hγ h fun _ => ind_le_one _).1.trans ((add_comm ..).trans_le (add_le_add_right ?_ _))
  rw [onNamer_eq]
  refine (le_of_sub _ _ (under (ro G.laws) (onBytes G (toldB G C false))) (fun _ => 0) (fun _ => ind_le_one _) (fun _ => zero_le) A _
    ((first T, {}), fun _ => none) fun B hB s => ?_).trans_eq (by rw [mean_const, zero_add])
  rw [← onNamer_eq (φ := fun r => ind (Lost F G.P r.2.1.1)), mean_const]
  refine ((rare_apart (i := false) hγ nofun (h.sub s) hB).use (byteRun_noDraw G C false hB) (byteRun_noDraw G C false hB) (φ' := fun _ => 0) (fun _ => ind_le_one _)
    fun ω e => (ind_neg ?_).le).trans_eq (by rw [mean_const])
  obtain ⟨tr, base⟩ := (not_not.1 e).2.base
  exact (base _ fun _ _ => rfl).not_lost

end KeyMoves.Bytes
