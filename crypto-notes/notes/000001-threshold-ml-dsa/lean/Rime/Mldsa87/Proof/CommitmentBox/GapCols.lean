import Rime.Mldsa87.Proof.CommitmentBox.GapLaw
import Rime.Mldsa87.Proof.CommitmentBox.GapRoles
open Rime.Lemmas.Binding Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm piPMF_map)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
variable {ρ : Row} {n : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat) (B : Caller ρ n)

theorem entry_unmarked (r : Role ρ) (v : Pack ρ Cn 0) : (entryOf O 0 A r v).2 = false := by
  cases r with
  | shadow D d u ans => simp [entryOf]
  | _ => rfl
theorem value0 (c : Cast ρ n) (hz : c.z = 0) (hf : c.flip = false) (f : Fin n → Dig → Pack ρ Cn 0) :
    ((tapedLaw A B (tapes O A c f)).map fun r => c.flip != (r.1 && decide (c.fin (notes O A c f r.2)))) true =
      ∑ a, table B A (tapes O A c f) a * Lemmas.Binding.ind (c.fin fun θ => (a θ).map fun _ => false) := by
  have e : ∀ a, notes O A c f a = fun θ => (a θ).map fun _ => false := fun a => funext fun θ => by
    simp only [notes]; congr 1; funext mu; rw [hz]; exact entry_unmarked O A _ _
  rw [sum_table]
  simp only [hf, e, Bool.false_bne]
theorem Ex_packs (c : Cast ρ n) (G : (Fin n → Tape ρ) → ℝ≥0∞) :
    Lemmas.Binding.Ex (unif (Fin n → Dig → Pack ρ Cn 0)) (fun f => G (tapes O A c f)) =
                     Lemmas.Binding.Ex (piPMF fun θ => tapeLaw O A 0 c.z (c.roles θ)) G := by
  rw [← pi_unif]
  exact Tok.Ex_pi_map (fun _ => unif (Dig → Pack ρ Cn 0)) (fun θ h => (((c.roles θ).shown O A).1,
    ((c.roles θ).shown O A).2, fun mu => (entryOf O c.z A (c.roles θ) (h mu)).1)) G
theorem Ex_cast0 (μ : Fin n → PMF (Role ρ)) (fin : (Fin n → Option Bool) → Prop) :
    Lemmas.Binding.Ex ((piPMF μ).map fun roles => (⟨roles, 0, fin, false⟩ : Cast ρ n)) (fun c =>
                     Lemmas.Binding.Ex (unif (Fin n → Dig → Pack ρ Cn 0)) fun f =>
                                      ((tapedLaw A B (tapes O A c f)).map fun r => c.flip != (r.1 && decide (c.fin (notes O A c f r.2)))) true) =
    Lemmas.Binding.Ex (piPMF fun θ => (μ θ).bind (tapeLaw O A 0 0)) fun ts => ∑ a, table B A ts a * Lemmas.Binding.ind (fin fun θ => (a θ).map fun _ => false) := by
  rw [Ex_map, ← Tok.Ex_pi_bind]
  refine congrArg _ (funext fun roles => ?_)
  simp only [value0 O A B ⟨roles, 0, fin, false⟩ rfl rfl]
  exact Ex_packs O A ⟨roles, 0, fin, false⟩ fun ts => ∑ a, table B A ts a * Lemmas.Binding.ind (fin fun θ => (a θ).map fun _ => false)

variable (w : Tok.Widths ρ)
local notation "H" => Tok.hop O.gad w (setup O B)
theorem bind_update {α β : Type} (μ : Fin n → PMF α) (θ : Fin n) (p : PMF α) (g : α → PMF β) :
    (fun k => (update μ θ p k).bind g) = update (fun k => (μ k).bind g) θ (p.bind g) := by
  funext k; by_cases h : k = θ
  · subst h; simp
  · simp [update_of_ne h]
theorem mix_bind' {α β : Type} (p : ℝ) (μ ν : PMF α) (g : α → PMF β) :
    (Tok.mix p μ ν).bind g = Tok.mix p (μ.bind g) (ν.bind g) := Lemmas.Tokens.mix_bind p μ ν g
theorem ind_true' : Lemmas.Binding.ind True = 1 := if_pos trivial
theorem run_cols (V₁ V₂ : ℝ) (i : Fin ρ.m) (y : Vec 8 Fq) (G : Cols ρ → ℝ≥0∞) :
    Lemmas.Binding.Ex (columns A V₁ V₂ i y) G = Lat.atColumn (gauss₂ √V₁ √V₂) image (fun _ D => G D) i A y := by
  rw [columns, Ex_map, Lat.atColumn]
theorem gapU (θ : Fin n) (i : Fin ρ.m) (y : Vec 8 Fq) :
    Lat.atColumn (gauss₂ √ρ.vc1 √ρ.vc2) image (fun A => (H).testU A θ) i A y =
      ENNReal.ofReal (odds ((solver O 0 (cols O θ i)).run B (A, y))) := by
  rw [solver_odds, cols, Ex_bind, run_cols]
  simp only [Lat.atColumn]
  refine congrArg₂ _ rfl (funext fun D₀ => ?_)
  generalize update D₀ i y = D
  rw [Ex_cast0, bind_update, mute_eq O A w B 0 D]
  simp only [ind_true', mul_one]
  rw [Tok.Hop.testU, Tok.W]
  refine congrArg₂ _ (congrArg piPMF (congrArg (fun μ => update μ θ _) (funext fun k => ?_))) rfl
  symm
  rw [mix_bind', plain_eq O A w B 0 false]
  split_ifs
  · rw [typeU_eq O A w B 0]; rfl
  · rw [PMF.bind_bind]; simp only [mute_eq O A w B 0]; rfl
theorem ind_never (a : Fin n → Option Dig) (θ : Fin n) (x : ℝ≥0∞) :
    x * Lemmas.Binding.ind ((fun θ => (a θ).map fun _ => false) θ = none) = if (a θ).isSome = false then x else 0 := by
  cases h : a θ <;> simp [h, Lemmas.Binding.ind]
theorem ind_asked (a : Fin n → Option Dig) (θ : Fin n) (x : ℝ≥0∞) :
    x * Lemmas.Binding.ind (((fun θ => (a θ).map fun _ => false) θ).isSome) = if (a θ).isSome = true then x else 0 := by
  cases h : a θ <;> simp [h, Lemmas.Binding.ind]
theorem gapN (b : Bool) (θ : Fin n) (i : Fin ρ.m) (y : Vec 8 Fq) :
    Lat.atColumn (gauss₂ √ρ.vc1 √ρ.vc2) image (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testN A b θ κ D) i A y =
      ENNReal.ofReal (odds ((solver O 0 (never O b θ i)).run B (A, y))) := by
  rw [solver_odds, never, Ex_bind, run_cols]
  simp only [Lat.atColumn]
  refine congrArg₂ _ rfl (funext fun D₀ => ?_)
  generalize update D₀ i y = D
  rw [Ex_bind]
  refine congrArg₂ _ rfl (funext fun κ => ?_)
  rw [Ex_cast0, bind_update, mute_eq O A w B 0]
  simp only [ind_never]
  rw [Tok.Hop.testN, Tok.W]
  refine congrArg₂ _ (congrArg piPMF (congrArg (fun μ => update μ θ _) (funext fun k => ?_))) (funext fun ts => ?_)
  · symm
    rw [mix_bind', plain_eq O A w B 0, typeU_eq O A w B 0]; rfl
  · rfl
theorem gapS (b : Bool) (θ θ' : Fin n) (i : Fin ρ.m) (y : Vec 8 Fq) :
    Lat.atColumn (gauss₂ √w.one.P √w.two.P) image (fun A D => Lemmas.Binding.Ex (sides ρ n) fun κ => (H).testS A b θ θ' κ D) i A y =
      ENNReal.ofReal (odds ((solver O 0 (mates O w b θ θ' i)).run B (A, y))) := by
  rw [solver_odds, mates, Ex_bind, run_cols]
  simp only [Lat.atColumn]
  refine congrArg₂ _ rfl (funext fun D₀ => ?_)
  generalize update D₀ i y = D
  rw [Ex_bind]
  refine congrArg₂ _ rfl (funext fun κ => ?_)
  rw [Tok.Hop.testS, Ex_bind]
  refine congrArg₂ _ rfl (funext fun R => ?_)
  rw [Ex_bind]
  refine congrArg₂ _ rfl (funext fun R' => ?_)
  rw [Ex_cast0, bind_update, bind_update, mute_eq O A w B 0, kind_eq O A w B 0]
  simp only [ind_asked]
  rw [Tok.W]
  refine congrArg₂ _ (congrArg piPMF (congrArg (fun μ => update (update μ θ' _) θ _) (funext fun k => ?_))) (funext fun ts => ?_)
  · symm
    rw [mix_bind', plain_eq O A w B 0, Tok.Hop.others]
    refine congrArg₂ _ ?_ rfl
    by_cases h : k < θ'
    · rw [if_pos h, if_pos (Fin.lt_def.1 h), PMF.bind_bind]
      simp only [mute_eq O A w B 0]; rfl
    · rw [if_neg h, if_neg (fun h' => h (Fin.lt_def.2 h')), typeU_eq O A w B 0]
  · rfl
end Rime.Mldsa87.Tokens.Gapping
