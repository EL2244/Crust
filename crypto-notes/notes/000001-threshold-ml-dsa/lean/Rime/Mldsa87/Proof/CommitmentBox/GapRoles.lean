import Rime.Mldsa87.Proof.CommitmentBox.GapSim
import Rime.Mldsa87.Proof.Commitments.SlopeBase
open Rime.Lemmas.Binding Rime.Lemmas.OneRound Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex Ex_map Ex_bind Ex_const Ex_comm piPMF_map)
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
variable {ρ : Row} {M : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (A : Mat)

theorem pi_unif {K U : Type} [Fintype K] [DecidableEq K] [Fintype U] [Nonempty U] :
    (piPMF fun _ : K => unif U) = unif (K → U) := by
  refine PMF.ext fun f => ?_
  simp [Lemmas.GadgetBinding.piPMF_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
def tapeLaw (M z : ℕ) (r : Role ρ) : PMF (Tape ρ) := (unif (Dig → Pack ρ Cn M)).map fun h =>
  ((r.shown O A).1, (r.shown O A).2, fun mu => (entryOf O z A r (h mu)).1)
theorem tapeLaw_eq (z : ℕ) (r : Role ρ) : tapeLaw O A M z r =
    Tok.tape (r.shown O A).1 (r.shown O A).2 ((unif (Pack ρ Cn M)).map fun v => (entryOf O z A r v).1) := by
  rw [tapeLaw, Tok.tape, ← pi_unif, ← piPMF_map, PMF.map_comp]; rfl
theorem map_fst {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α → γ) :
    (unif (α × β)).map (fun v => g v.1) = (unif α).map g := by
  refine pmf_ext fun F => ?_
  rw [Ex_map, Ex_map, Tok.Ex_unif_prod]
  simp only [Ex_const]
theorem entries_fst (z : ℕ) (r : Role ρ) (g : Mldsa87.Mixes ρ × Dig → Ent ρ) (h : ∀ v, (entryOf (M := M) O z A r v).1 = g v.1) :
    (unif (Pack ρ Cn M)).map (fun v => (entryOf O z A r v).1) = (unif (Mldsa87.Mixes ρ × Dig)).map g := by
  simp only [h]; exact map_fst g

variable {n : ℕ} (w : Tok.Widths ρ) (B : Caller ρ n)
local notation "H" => Tok.hop O.gad w (setup O B)
theorem mute_eq (z : ℕ) (D : Cols ρ) : (muted O A D).bind (tapeLaw O A M z) = (H).mute A D := by
  rw [muted, PMF.bind_map]
  refine congrArg _ (funext fun d => ?_)
  simp only [Function.comp, tapeLaw_eq]
  rw [entries_fst O A z (.mute D d) (·, none) fun v => rfl]
  rfl
theorem typeU_eq (z : ℕ) : (typeU O A).bind (tapeLaw O A M z) = (H).typeU A := by
  rw [typeU, PMF.bind_bind]
  exact congrArg _ (funext fun D => mute_eq O A w B z D)
theorem hD (R : Fin ρ.m → Pair) : (fun a => image A (R a)) = (Tok.scheme ρ O.gad A).D false R := funext fun a => by
  show image A (R a) = image A (R a) + (if false = true then O.gad A a else 0)
  rw [if_neg Bool.false_ne_true, add_zero]
theorem real_eq (z : ℕ) (R : Fin ρ.m → Pair) : (kind O A false R).bind (tapeLaw O A M z) = (H).kind A false R := by
  simp only [kind, Tok.Hop.kind, Tok.Hop.realWith, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map, Tok.mix, Tok.bias]
  refine congrArg _ (funext fun stop => ?_)
  cases stop
  · simp only [Function.comp, tapeLaw_eq, if_false]
    rw [entries_fst O A z _ (fun v => (v, some (x.1, blend R v.1 x.2))) fun v => rfl]
    exact congrArg (fun D => Tok.tape D _ _) (hD O A R)
  · simp only [Function.comp, tapeLaw_eq, if_true]
    rw [entries_fst O A z _ (·, none) fun v => rfl]
    exact congrArg (fun D => Tok.tape D _ _) (hD O A R)
theorem unif_inst {α : Type} (i j : Fintype α) [Nonempty α] : @PMF.uniformOfFintype α i _ = @PMF.uniformOfFintype α j _ := by
  rw [Subsingleton.elim i j]
theorem Ex_fst {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (G : α → ℝ≥0∞) :
    Lemmas.Binding.Ex (unif (α × β)) (fun b => G b.1) = Lemmas.Binding.Ex (unif α) G := by
  rw [Tok.Ex_unif_prod]; simp only [Ex_const]
theorem Ex_snd {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (G : β → ℝ≥0∞) :
    Lemmas.Binding.Ex (unif (α × β)) (fun a => G a.2) = Lemmas.Binding.Ex (unif β) G := by
  rw [Tok.Ex_unif_prod]; simp only [Ex_const]
theorem gadget_entries (z : ℕ) (R : Fin ρ.m → Pair) (d : Tops ρ) :
    (unif (Pack ρ Cn M)).map (fun v => (entryOf O z A (.gadget R d) v).1) =
      (prodPMF ((H).opened A d) (Tok.unif Dig)).map fun p =>
        ((p.1.1, p.2), p.1.2.map fun w => (w.1, ((H).S A).hint R p.1.1 w.2)) := by
  refine pmf_ext fun F => ?_
  rw [Ex_map, Ex_map, Tok.Ex_unif_prod, prodPMF, Ex_bind, Tok.Hop.opened, Ex_map]
  rw [show (fun a : Mldsa87.Mixes ρ × Dig => Lemmas.Binding.Ex (unif ((Fin ρ.K → Cn) × Fin (M + 1) × Pass ρ)) fun b =>
      F (entryOf O z A (.gadget R d) (a, b)).1) = fun a => Lemmas.Binding.Ex (unif (Fin ρ.K → Cn)) fun c =>
        F (entryOf (M := M) O z A (.gadget R d) ((0, a.2), c, 0, ⟨0, by simp [low, le, Rime.B.take, Rime.B.slice]⟩)).1 from
    funext fun a => Ex_fst (fun c => F (entryOf (M := M) O z A (.gadget R d) ((0, a.2), c, 0,
      ⟨0, by simp [low, le, Rime.B.take, Rime.B.slice]⟩)).1)]
  rw [Ex_snd (fun y : Dig => Lemmas.Binding.Ex (unif (Fin ρ.K → Cn)) fun c =>
    F (entryOf (M := M) O z A (.gadget R d) ((0, y), c, 0, ⟨0, by simp [low, le, Rime.B.take, Rime.B.slice]⟩)).1), Ex_comm]
  refine congrArg _ (funext fun c => ?_)
  rw [Ex_map]
  refine congrArg₂ Lemmas.Binding.Ex (unif_inst _ _) (funext fun y => congrArg F ?_)
  rw [show (Tok.hop O.gad w (setup O B)).op A d c = ((Lat.stack fun k => O.one A (d k) (c k)).1,
    (Lat.stack fun k => O.one A (d k) (c k)).2.map fun r => (fun k => (r k).1, fun k => (r k).2)) from rfl]
  simp only [entryOf, Option.map_map]
  rfl
theorem gadget_eq (z : ℕ) (R : Fin ρ.m → Pair) : (kind O A true R).bind (tapeLaw O A M z) = (H).kind A true R := by
  simp only [kind, Tok.Hop.kind, Tok.Hop.gadget, ↓reduceIte, PMF.bind_map]
  refine congrArg _ (funext fun d => ?_)
  simp only [Function.comp, tapeLaw_eq]
  rw [gadget_entries O A w B z R d]
  rfl
theorem kind_eq (z : ℕ) (b : Bool) (R : Fin ρ.m → Pair) : (kind O A b R).bind (tapeLaw O A M z) = (H).kind A b R := by
  cases b
  exacts [real_eq O A w B z R, gadget_eq O A w B z R]
theorem plain_eq (z : ℕ) (b : Bool) : (plain O A b).bind (tapeLaw O A M z) = (H).plain A b := by
  rw [plain, PMF.bind_bind]
  exact congrArg _ (funext fun R => kind_eq O A w B z b R)
end Rime.Mldsa87.Tokens.Gapping
