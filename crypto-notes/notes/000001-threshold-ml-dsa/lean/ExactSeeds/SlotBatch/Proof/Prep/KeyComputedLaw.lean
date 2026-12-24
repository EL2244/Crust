import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedLines
import ExactSeeds.Prep.Proof.ComputedRaw
/-! # The hidden stream of key generation is uniform -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open ExactSeeds.Proof
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators
open ExactSeeds.Prep.Proof (unif_map_affine)
open scoped ENNReal

set_option synthInstance.maxSize 1024

variable {D : Design}
/-- The values that a run draws. -/
abbrev Raw (c g : ℕ) := (Fin c → Fq) × (Fin g → Fq) × (Fin (g * 5) → Fp) × (Fin 32 → Fin 8 → Bit)
def Raw.res {c g : ℕ} (w : Raw c g) : Residues c g := ⟨w.1, w.2.1, w.2.2.1, w.2.2.2⟩
theorem mean_draw {c g : ℕ} (φ : Residues c g → ℝ≥0∞) : mean (draw c g) φ = mean (unif (Raw c g)) fun w => φ w.res := by
  simp only [draw, mean_bind', mean_pure', mean_unif_prod, Raw.res]
theorem residue_add (a b : Raw D.c D.g) (F : Family) (l : ℕ) :
    residue D (a + b).res F l = residue D a.res F l + residue D b.res F l := by
  cases F <;> simp only [residue] <;> split_ifs
  exacts [map_add .., (add_zero _).symm, map_add .., (add_zero _).symm]
theorem residue_zero (F : Family) (l : ℕ) : residue D (0 : Raw D.c D.g).res F l = 0 := by
  have := residue_add (0 : Raw D.c D.g) 0 F l
  rwa [add_zero, left_eq_add] at this

instance : AddCommGroup D.setting.Stream := inferInstanceAs (AddCommGroup (D.Src × D.Masks))
abbrev Source (D : Design) := Raw D.c D.g × Rest D
instance : AddCommGroup (Source D) := inferInstance
instance : Fintype (Source D) := inferInstance

variable (y : D.Order) (t : D.setting.Sets → Option D.setting.Stream)
def made (ω : Source D) : D.setting.Stream := build y t ω.1.res ω.2
theorem made_add (a b : Source D) : made y t (a + b) + made y t 0 = made y t a + made y t b := by
  refine Prod.ext (Prod.ext (funext fun c => ?_) (Prod.ext (funext fun l => ?_) (funext fun l => funext fun i => ?_))) (add_zero _)
  · let T (ω : Source D) := goal ω.1.res ω.2 c.1 c.2.1
    let V (ω : Source D) (d : D.ι) := value y t ω.2.2.1.1 (c.1, c.2.1, d)
    have hT : T (a + b) = T a + T b := funext fun i => by
      simp only [T, goal, Pi.add_apply]
      split_ifs
      exacts [residue_add .., rfl]
    have hT₀ : T 0 = 0 := funext fun i => by
      simp only [T, goal]
      split_ifs
      exacts [residue_zero .., rfl]
    have hV : V (a + b) = V a + V b - V 0 := funext fun d => by
      simp only [V, value, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply]
      split_ifs <;> ring
    show (made y t (a + b)).1.1 c + (made y t 0).1.1 c = (made y t a).1.1 c + (made y t b).1.1 c
    simp only [made, build_column]
    show (a.2.2.1.1 c + b.2.2.1.1 c + (inverse y c.1 *ᵥ (T (a + b) - code c.1 *ᵥ V (a + b))) c.2.2) +
      (0 + (inverse y c.1 *ᵥ (T 0 - code c.1 *ᵥ V 0)) c.2.2) =
      (a.2.2.1.1 c + (inverse y c.1 *ᵥ (T a - code c.1 *ᵥ V a)) c.2.2) +
      (b.2.2.1.1 c + (inverse y c.1 *ᵥ (T b - code c.1 *ᵥ V b)) c.2.2)
    simp only [hT, hT₀, hV, mulVec_sub, mulVec_add, mulVec_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  all_goals
    simp only [made, build, Raw.res, Pi.add_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    ring
theorem made_onto : Surjective (made y t) := fun s => by
  let rows (F : Family) (a : Fin D.n) := code F *ᵥ fun d => value y t s.1.1 (F, a, d)
  let lined (F : Family) (l : ℕ) := if h : l / D.M < D.n then rows F ⟨_, h⟩ l else 0
  let w : Raw D.c D.g := (fun l => s.1.2.1 l + part t none (·.1.2.1 l), fun l => D.toQ.symm (lined .wide l),
    fun l => D.toP.symm (lined .small l), fun i e => s.1.2.2 i e + part t none (·.1.2.2 i e))
  have res (F : Family) (l : ℕ) (hl : l < D.count F) : residue D w.res F l = lined F l := by
    cases F
    · exact (dif_pos hl).trans (D.toQ.apply_symm_apply _)
    · exact (dif_pos hl).trans (D.toP.apply_symm_apply _)
  refine ⟨(w, rows, s), Prod.ext (Prod.ext (funext fun c => ?_) (Prod.ext (funext fun l => add_sub_cancel_right ..)
    (funext fun l => funext fun i => add_sub_cancel_right ..))) rfl⟩
  have : goal w.res (rows, s) c.1 c.2.1 = rows c.1 c.2.1 := funext fun i => by
    unfold goal
    split_ifs with h
    · have e : (D.M * c.2.1 + i.val) / D.M = c.2.1 := by
        rw [Nat.mul_add_div (NeZero.pos _), Nat.div_eq_of_lt (ZMod.val_lt i), add_zero]
      rw [res _ _ h]
      simp only [lined, e, dif_pos c.2.1.2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        ZMod.natCast_zmod_val]
    · rfl
  refine (build_column ..).trans ?_
  show s.1.1 c + (inverse y c.1 *ᵥ (_ - rows c.1 c.2.1)) c.2.2 = s.1.1 c
  rw [this, sub_self, mulVec_zero, Pi.zero_apply, add_zero]

/-- Uniform residues and a uniform rest give a uniform stream. -/
theorem streams_law : unif D.setting.Stream = (do pure (build y t (← draw D.c D.g) (← unif (Rest D)))) := ext_mean fun φ => by
  have two {A B : Type} {_ : Fintype A} {_ : Nonempty A} {_ : Fintype B} {_ : Nonempty B} {i : Fintype (A × B)}
      {_ : Nonempty (A × B)} (ψ : A × B → ℝ≥0∞) :
      mean (unif (A × B)) ψ = mean (unif A) fun a => mean (unif B) fun b => ψ (a, b) := by
    obtain rfl : i = instFintypeProd _ _ := Subsingleton.elim _ _
    exact mean_unif_prod _
  rw [← unif_map_affine (made y t) (made_add y t) (made_onto y t), mean_map]
  simp only [mean_bind', mean_pure', mean_draw]
  exact two _
end ExactSeeds.SlotBatch.Prep.Key.Values
