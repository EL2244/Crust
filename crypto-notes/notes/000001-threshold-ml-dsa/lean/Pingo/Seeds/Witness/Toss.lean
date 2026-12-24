import Pingo.Seeds.Proof.Agreed
import Pingo.Seeds.Witness.Sharing

/-! # The toss: the game can be played, the bound is reached, and the exception is needed -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Toss
open scoped ENNReal

variable {F : Type} {T f : ℕ} [Field F]

/-- Makes the calls of a list in order. -/
def script : List (Call Unit Unit Unit F T f) → Prog (Call Unit Unit Unit F T f) (fun _ => Option F) Unit
  | [] => .ret ()
  | x :: l => .ask x fun _ => script l

lemma run_script (π : Places T F) (D : Names Unit T f) (t : Unit → F) (l : List (Call Unit Unit Unit F T f)) :
    run π D t (script l) = .pure (l.foldl (fun g x => (step π D t g x).2) Log.empty) := by
  unfold run
  generalize (Log.empty : Log Unit Unit Unit F T f) = g
  induction l generalizing g with
  | nil => exact PMF.pure_map _ _
  | cons x l ih => rw [script, lawWith, PMF.pure_bind, ih, List.foldl_cons]

/-- Three signers, with `U* = {0}` and the corrupt places `C`. -/
def three (C : Finset (Fin 3)) (h : C ⊆ {0}) : Names Unit 3 1 := ⟨fun _ => C, fun _ => ⟨{0}, rfl⟩, fun _ => h⟩

/-- The true coefficients, when all pieces that are handed out are zero. -/
def truth (π : Places 3 F) (t : Unit → F) : Fin 2 → F := coeffs (f := 1) π (update 0 ⟨{0}, rfl⟩ (t ()))

lemma truth_passes (π : Places 3 F) (t : Unit → F) (j : Fin 3) :
    Passes (f := 1) π (truth π t) j (π.point (f := 1) (update 0 ⟨{0}, rfl⟩ (t ())) j) := (Proof.fixes 3 1 F π _).1 j

/-- **The game can be played.** With one corrupt signer among three, both honest signers send their points and get the true
coefficients. There is no hit, and both hold one `tr`. -/
theorem toss_played (π : Places 3 F) (t : Unit → F) : ∃ g, run π (three {0} subset_rfl) t (script [.list () () 0,
      .send 1 () (), .send 2 () (), .deliver 1 () (truth π t), .deliver 2 () (truth π t)]) = .pure g ∧
    ¬ g.hit ∧ ∀ j ∉ ({0} : Finset (Fin 3)), g.ready () j = some ((), (), truth π t) := by
  refine ⟨_, run_script .., ?_, fun j hj => ?_⟩
  · simp [step, Log.empty, three, pieces, truth_passes, hitAfter, Opened]
    exact ⟨fun h => absurd (by simp) (h () 2 (by decide)), fun h => absurd (by simp) (h () 2 (by decide))⟩
  · fin_cases j <;> simp_all [step, Log.empty, three, pieces, truth_passes]

/-- **Control: the exception for a hit is needed.** With no corrupt signer, the signer in `U*` gets the true coefficients
before the opening. In the end all hold one `tr`, and the name is not live. -/
theorem hit_needed (π : Places 3 F) (t : Unit → F) : ∃ g, run π (three ∅ (empty_subset _)) t (script [.list () () 0,
      .send 0 () (), .deliver 0 () (truth π t), .send 1 () (), .send 2 () (), .deliver 1 () (truth π t),
      .deliver 2 () (truth π t)]) = .pure g ∧
    g.hit ∧ (∀ j, g.ready () j = some ((), (), truth π t)) ∧ ¬ Live g () := by
  refine ⟨_, run_script .., ?_, fun j => ?_, ?_⟩
  · simp [step, Log.empty, three, pieces, truth_passes, hitAfter, Opened, IsTrue]
    exact .inl ⟨fun _ x h => by simp [h], rfl⟩
  · fin_cases j <;> simp [step, Log.empty, three, pieces, truth_passes]
  · simp [Live, step, Log.empty, three, pieces, truth_passes]

/-- **The bound is reached.** One call under `turn` with a guess `x` of the hidden piece hits with the mass of `x`. -/
theorem guess_hits {B : Type} [Fintype B] [Nonempty B] (π : Places T F) (D : Names Unit T f) (fe : B → F) (x : F) :
    hitChance π D fe (script [.list () () 0, .turn () (coeffs π (update 0 (D.star ()) x))]) = piece fe x := by
  have e : ∀ y : F, coeffs π (update 0 (D.star ()) x) = coeffs π (update 0 (D.star ()) y) ↔ y = x := fun y =>
    ⟨fun h => by
      have := congrFun h 0
      rw [Proof.coeffs_zero, Proof.coeffs_zero, Proof.value_update, Proof.value_update] at this
      exact (add_left_cancel this).symm, fun h => h ▸ rfl⟩
  rw [hitChance, ← mean_ind_true, mean_bind, Proof.piece_apply]
  refine Eq.trans (congrArg _ (funext fun s => ?_)) 
    (@mean_unif_congr _ _ (_) (_) _ _ (Equiv.funUnique Unit B) fun b => ind (fe b = x))
  simp [run_script, step, Log.empty, hitAfter, Opened, IsTrue, pieces, e]

/-- At the prime of the check, the guess 0 hits with chance `2⁻²⁵⁴` or more. -/
theorem zero_mass : 1 / 2 ^ 254 ≤ piece reduced 0 := by
  have h : ∀ s : Bits, ind (s = ⟨0, by norm_num⟩) + ind (s = ⟨prime, by norm_num⟩) ≤ ind (reduced s = 0) := fun s => by
    by_cases a : s = ⟨0, by norm_num⟩
    · rw [ind_pos a, ind_neg (by rw [a]; simp [Fin.ext_iff]), ind_pos (by rw [a]; simp [reduced]), add_zero]
    · by_cases b : s = ⟨prime, by norm_num⟩
      · rw [ind_neg a, ind_pos b, ind_pos (by rw [b]; exact ZMod.natCast_self _), zero_add]
      · rw [ind_neg a, ind_neg b, zero_add]
        exact zero_le
  rw [Proof.piece_apply]
  refine le_trans (le_of_eq ?_) (mean_mono _ fun s _ => h s)
  rw [mean_add, mean_ind_eq, mean_ind_eq, unif_apply, unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← two_mul,
    pow_succ' 2 254, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
    one_div]

end Pingo.Seeds.Witness
