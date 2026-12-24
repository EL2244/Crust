import Refine.Seed.Proof.SessionTop.RareMet
import Refine.Seed.Proof.SessionTop.RareLocal
import Refine.Seed.Proof.SessionTop.Machine
import Seed.Proof.SessionSignedTree

/-! # SessionTop: Rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {T : Posts}
open scoped ENNReal
open _root_.Seed

/-- A bound for each way to draw the table anew bounds the sum over all draws. -/
theorem average {Ω I D : Type} [Fintype Ω] [Fintype I] [Fintype D] [Nonempty D] (put : Ω → (I → D) → Ω)
    (get : Ω → I → D) (h1 : ∀ y h, put (put y h) (get y) = y) (h2 : ∀ y h, get (put y h) = h) (Φ : Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (hc : ∀ y, ∑ h : I → D, Φ (put y h) ≤ c * Fintype.card (I → D)) : ∑ y, Φ y ≤ c * Fintype.card Ω := by
  have e : Function.Involutive fun u : Ω × (I → D) => (put u.1 u.2, get u.1) := fun u => Prod.ext (h1 _ _) (h2 _ _)
  have k := Fintype.sum_bijective _ e.bijective (fun u => Φ (put u.1 u.2)) (fun u => Φ u.1) fun _ => rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at k
  rw [← Finset.mul_sum] at k
  have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hc y
  rw [k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  refine (ENNReal.mul_le_mul_iff_right (a := Fintype.card (I → D)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)).1 (this.trans (le_of_eq ?_))
  ring

variable [Fintype Pr] {x : Secrets (frame st G)} (g : Ghost x)
instance : Nontrivial Dig := ⟨0, fun _ => 1, fun e => by cases congrFun e 0⟩
instance : Fintype (Cell st G) := .ofFinite _
theorem outcome_strip (π b) : outcome vk z T π (strip g) b = outcome vk z T π g b := rfl
theorem asked_strip (c) : asked vk z T (strip g) c = asked vk z T g c := by cases c <;> rfl
theorem answer_strip (real sd s c) : answer vk z T (strip g) real sd s c = answer vk z T g real sd s c := by
  cases c with
  | kem k =>
    cases k with
    | game c =>
      cases c with
      | round => exact (if_pos trivial).trans (if_pos trivial).symm
      | hash a => cases a <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl
theorem strip_moved (cert c) :
    strip (moved vk z T g cert c) = strip (moved vk z T (strip g) (fun _ _ => False) c) := by
  cases c with
  | kem k =>
    cases k with
    | game c =>
      simp only [moved]
      split_ifs with hc
      · rfl
      · cases c with
        | round => exact absurd trivial hc
        | fix => exact absurd trivial hc
        | hash a => cases a <;> rfl
        | _ => rfl
    | _ => rfl
  | round π b =>
    simp only [moved, asked_strip, outcome_strip]
    split <;> rfl
  | fix t b =>
    simp only [moved, if_false]
    split_ifs <;> rfl
  | _ => rfl
theorem met_moved (cert c) (h : (moved vk z T g cert c).met) : g.met ∨ MetAt vk z T (strip g) c := by
  cases c with
  | kem k =>
    cases k with
    | game c =>
      simp only [moved] at h
      split_ifs at h <;> exact .inl h
    | _ => exact .inl h
  | round π b =>
    simp only [moved] at h
    split at h
    · exact .inl h
    · exact h
    · exact h
  | fix t b => exact h
  | _ => exact .inl h

/-- The machine's game on the table h, and the cells that its calls name. -/
def plays (real : Bool) (y : CDraws st G) (h : Cell st G → Dig) (g : Ghost y.1.1) (c : CCall st G) :=
  play (keysOf G y.2.1) (zOf y.1.2 h) (tOf h) g real y.2.1 c
def named (y : CDraws st G) (h : Cell st G → Dig) (g : Ghost y.1.1) (c : CCall st G) :=
  cells (keysOf G y.2.1) (zOf y.1.2 h) (tOf h) g c

variable (real : Bool) (y : CDraws st G)
theorem world_strip (cs) : strip (worldOf y cs).ghost = state (plays real y) {} (valOf y.1.2 y.2.2) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (strip_moved (worldOf y cs).ghost _ c).trans (by rw [ih]; rfl)

theorem inv_state (hs : SetupOk st) (h cs) : Inv (state (plays real y) {} h cs) := by
  induction cs with
  | nil => exact fun π => ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, nofun, nofun, nofun⟩
  | cons c cs ih => exact inv_play hs real _ c ih

theorem met_hit (ok : Ok st G) (ap : Apart st G (keysOf G y.2.1)) (cs)
    (h : ¬ Hit 0 (valOf y.1.2 y.2.2) (seen (plays real y) (named y) {} (valOf y.1.2 y.2.2) cs)) :
    (∀ r ∈ (state (plays real y) {} (valOf y.1.2 y.2.2) cs).signed, Made (keysOf G y.2.1) y.1.2 y.2.2
      (state (plays real y) {} (valOf y.1.2 y.2.2) cs) (seen (plays real y) (named y) {} (valOf y.1.2 y.2.2) cs) r) ∧
    ¬ (worldOf y cs).ghost.met := by
  induction cs with
  | nil => exact ⟨nofun, id⟩
  | cons c cs ih =>
    obtain ⟨k, n⟩ := ih fun k => h (k.mono fun _ => List.mem_append_right _)
    refine ⟨kept_play ok rfl ap (inv_state real y ok.2.1 _ cs) k h real _, fun m => ?_⟩
    rcases met_moved (worldOf y cs).ghost _ c m with m | m
    · exact n m
    · rw [world_strip real] at m
      exact not_met ok rfl ap (inv_state real y ok.2.1 _ cs) k h m

theorem seen_mono {I D Q S : Type} {R : Q → Type} (F : (I → D) → S → (x : Q) → R x × S) (E s h) {xs zs : List Q}
    (e : xs <:+ zs) : ∀ a ∈ seen F E s h xs, a ∈ seen F E s h zs := by
  obtain ⟨l, rfl⟩ := e
  induction l with
  | nil => exact fun _ => id
  | cons c l ih => exact fun a k => List.mem_append_right _ (ih a k)

/-- Up to the mark the code answers as the machine's game does, and the mark needs a hit. -/
theorem couple (ok : Ok st G) {α : Type} (𝒜 : Adversary st G α) :
    Tree.val (fun cs c => (worldOf y cs).reply real c) (fun a cs => if Collides a y (worldOf y cs) then 1 else 0) 𝒜 [] ≤
      Tree.val (fun cs c => (plays real y (valOf y.1.2 y.2.2) (state (plays real y) {} (valOf y.1.2 y.2.2) cs) c).1)
        (fun _ cs => if Hit 0 (valOf y.1.2 y.2.2) (seen (plays real y) (named y) {} (valOf y.1.2 y.2.2) cs) then 1 else 0)
        𝒜 [] := by
  by_cases ap : Apart st G (keysOf G y.2.1)
  swap
  · exact ((Tree.val_congr _ (fun a cs => if_neg fun k => ap k.2) _ _).trans (Tree.val_const _ 0 _ _)).trans_le zero_le
  refine Tree.val_couple _ _ (fun cs => (worldOf y cs).ghost.met ∧ Apart st G (keysOf G y.2.1)) _
    (fun cs => ¬ (worldOf y cs).ghost.met) (fun _ a b => absurd b.1 a) (fun cs c _ => ?_) 𝒜 [] id
  by_cases m : (worldOf y (c :: cs)).ghost.met
  · exact .inr (.inl fun zs e => by_contra fun k =>
      (met_hit real y ok ap (c :: cs) fun w => k (w.mono (seen_mono _ _ _ _ e))).2 m)
  refine .inl ⟨m, ((code_is_machine Pr st G ok y cs ap).1 real c m).trans ?_⟩
  rw [← world_strip real]
  exact ((congrArg (fun s => answer _ _ _ _ real _ ((Option.map _ s).join) c) (asked_strip _ c)).trans
    (answer_strip _ real _ _ c)).symm

end Refine.Seed.SessionTop.Proof.Cells

namespace Refine.Seed.SessionTop.Proof
open Classical Common Refine.Seed Refine.Seed.SessionTop Cells _root_.Seed
open scoped ENNReal

theorem rare_bound : Rare := by
  intro Pr α _ st G ok real 𝒜 q c D ⟨h1, h2, h3⟩
  have k := average (fun (y : CDraws st G) h => (((y.1.1, zOf y.1.2 h), y.2.1, tOf h) : CDraws st G))
    (fun y => valOf y.1.2 y.2.2) (fun _ _ => rfl) (fun y h => valOf_of _ h)
    (fun y => Tree.val (fun cs c => (plays real y (valOf y.1.2 y.2.2) (state (plays real y) {} (valOf y.1.2 y.2.2) cs) c).1)
      (fun _ cs => if Hit 0 (valOf y.1.2 y.2.2) (seen (plays real y) (named y) {} (valOf y.1.2 y.2.2) cs) then 1 else 0)
      𝒜 []) _ fun y => by
      simp only [valOf_of]
      exact birthday 0 (plays real y) (named y) {} Inv (inv_state real y ok.2.1 0 [])
        (fun h g c => inv_play ok.2.1 real _ c) isRound (isBig D) _ _
        (fun g c => dec_play ok.2.1 _ y.1.2 real _ D g c) 𝒜 q c h1 h2 h3
  have hD : Fintype.card Dig = 2 ^ 384 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  rw [cPlay, Tree.chance_list (fun y cs c => (worldOf y cs).reply real c)]
  refine (ENNReal.toReal_mono ?_ (ENNReal.div_le_of_le_mul
    ((Finset.sum_le_sum fun y _ => couple real y ok 𝒜).trans k))).trans ?_
  · exact ENNReal.div_ne_top (by finiteness) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hD, rare]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) (by positivity)
    push_cast
    exact le_add_of_nonneg_right (by norm_num)

end Refine.Seed.SessionTop.Proof
