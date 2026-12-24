import Block.Engine.Proof.BaseFlow
import Block.Engine.Proof.HopCoef
import Moulin.Proof.Engine.RedrawVeilCell
open Common Common.Subgaussian Moulin.Base Moulin.Sampler
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_bind Base.mean_const Base.mean_pure)
export Moulin.Engine (Dist.pmf_true Fq Hop.In_any Hop.Q_pos Hop.even_shift Hop.mean_ext Hop.mean_pi_map
  Redraw.mean_pi_onto Redraw.pi_each Redraw.upto_cast co_poly exists_cellEquiv)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Redraw
open Classical Finset
open scoped ENNReal
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
variable {G : Setup} {ι β : Type} [Fintype ι]

def cellsOf (x : Fin 656 → O) : Spot → Fq := fun v => cell (x v.1) v.2
section
variable {d : Fin 656 → ℕ} (hd : ∀ i, d i = 1)
include hd
theorem div_one (i : Fin 656) : 16384 = 16384 / d i := by rw [hd, Nat.div_one]
theorem co_build (c : Coord d → ℤ) (i : Fin 656) (n : Fin 16384) : co (build c i) n = c ⟨i, n.cast (div_one hd i)⟩ := by
  have e : n.val / d i = n := by rw [hd, Nat.div_one]
  have h : n.val < 16384 / d i := lt_of_lt_of_eq n.2 (div_one hd i)
  rw [build, co_poly, if_pos ⟨by rw [hd]; exact one_dvd _, by rwa [e]⟩, e, nth, dif_pos h]; rfl
theorem cells_build : ∃ f : (Coord d → Fq) →+ (Spot → Fq), Function.Surjective f ∧
    ∀ c : Coord d → ℤ, cellsOf (build c) = f fun k => (c k : Fq) := by
  obtain ⟨e, he⟩ := exists_cellEquiv
  refine ⟨AddMonoidHom.mk' (fun g v => e (fun n => g ⟨v.1, n.cast (div_one hd _)⟩) v.2) fun g g' => ?_, fun t => ?_,
    fun c => ?_⟩
  · funext v
    exact congrFun (e.map_add (fun n => g ⟨v.1, n.cast (div_one hd _)⟩) fun n => g' ⟨v.1, n.cast (div_one hd _)⟩) v.2
  · refine ⟨fun k => e.symm (fun c => t (k.1, c)) (k.2.cast (div_one hd _).symm), funext fun v => ?_⟩
    exact congrFun (e.apply_symm_apply fun c => t (v.1, c)) v.2
  · funext v
    refine (congrFun (he (build c v.1)) v.2).symm.trans ?_
    simp only [co_build hd]; rfl
theorem mean_coset (φ : (Spot → Fq) → ℝ≥0∞) (y : (Coord d → ℤ) → PMF (Coord d → ℤ)) :
    mean (Subgaussian.pi fun _ => upto P) (fun c => mean (y c) fun x => φ (cellsOf (build (c + P • x)))) = mean (unif _) φ := by
  obtain ⟨f, hf, he⟩ := cells_build hd
  have h (c x : Coord d → ℤ) : cellsOf (build (c + P • x)) = f fun k => (c k : Fq) := by
    rw [he]; congr 1; funext k
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero]
  simp only [h, Base.mean_const]
  exact (Hop.mean_pi_map (P' := fun _ => unif Fq) _ (fun _ => (Int.cast : ℤ → Fq)) (fun _ => upto_cast 16476570255360)
    fun v => φ (f v)).trans (mean_pi_onto f hf φ)
end
def hiddenM (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : PartyProg G (Hidden d) := do
  let x ← family fun _ : Coord d => draw l
  let y ← family fun j : Fin μ.length => family fun _ : Coord d => grid (a / √μ[j])
  let χ (j : ℕ) (k : Coord d) : ℝ := x k + nth y j k
  let v := ((a / l.aim.1) ^ 2 + μ.sum)⁻¹
  let coset ← family fun _ : Coord d => below a
  let flat ← family fun k => draw (.around √(v - 3.2 ^ 2) ((v * ∑ j : Fin μ.length, μ[j] * χ j k - coset k) / a))
  pure ⟨a, μ, build (coset + a • flat), χ⟩
theorem hidden_eq (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : hidden (G := G) d a l μ = .lift (hiddenM d a l μ) := rfl
theorem quiet_hiddenM (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) : Quiet (hiddenM (G := G) d a l μ) :=
  .bind (.family fun _ => .draw _) fun _ => .bind (.family fun _ => .family fun _ => .map _ (.draw _)) fun _ =>
    .bind (.family fun _ => .below _) fun _ => .bind (.family fun _ => .draw _) fun _ => .pure _
theorem mean_hidden (l : Dist) (μ : List ℝ) (ψ : (Hidden fun _ : Fin 656 => 1) → (Spot → Fq) → ℝ≥0∞) :
    mean (lawD (G := G) true (hiddenM _ P l μ)) (fun n => ψ { n with known := 0 } (cellsOf n.known)) =
      mean (lawD (G := G) true (hiddenM _ P l μ)) fun n => mean (unif _) (ψ { n with known := 0 }) := by
  simp only [hiddenM, lawD_bind, Base.mean_bind, lawD_pure, Base.mean_pure, Base.mean_const]
  refine Hop.mean_ext _ fun x => Hop.mean_ext _ fun y => ?_
  rw [lawD_eq, Hop.law_family]
  exact mean_coset (fun _ => rfl) _ _
def star (x : Fin 656 → O) : (f : Field G) → O → O | .ct k, y => pos Q (y + x k) | _, y => y
theorem mean_star (x : Fin 656 → O) (φ : (Field G → O) → ℝ≥0∞) :
    mean (lawD (G := G) true flat) (fun u => φ fun f => star x f (u f)) = mean (lawD (G := G) true flat) φ := by
  rw [lawD_eq, Hop.law_flat, Hop.flatLaw, Base.mean_map, Base.mean_map]
  refine Eq.trans (Hop.mean_ext _ fun u => congrArg φ (funext fun f => by cases f <;> rfl))
    (Hop.mean_pi_map _ (star (G := oneSeat) x) (fun f => ?_) fun u => φ fun f => u f.merged)
  cases f
  case ct k => exact Hop.even_shift (one_dvd _) Hop.Q_pos dvd_rfl (Hop.In_any _)
  all_goals exact PMF.map_id _
attribute [local irreducible] Quiet family in
theorem quiet_drawLoose : Quiet (drawLoose (G := G)) :=
  (Quiet.unif _).bind fun _ => (Quiet.family fun _ => .draw _).bind fun _ => .pure _
attribute [local irreducible] drawLoose in
theorem mean_loose (j : Party G) {blk : Bool} (φ : Inputs → ℝ≥0∞) :
    mean (lawD true (drawn j blk)) (fun x => φ x.loose) = mean (lawD (G := G) true drawLoose) φ := by
  simp only [drawn, lawD_bind, Base.mean_bind, lawD_pure, Base.mean_pure, Base.mean_const]
theorem mean_prior (φ : Secrets → ℝ≥0∞) : mean prior φ =
    mean (unif (Spot → Fq)) fun z => mean (lawD (G := G) true drawLoose) fun l => φ (z, l) := by
  have e : lawD (G := G) true (family fun _ : Low => draw (.wide 13 0)) =
      each 1301 fun _ => gauss (spread 13.2 (weights 13 0)) 0 := by
    rw [lawD_eq, Hop.law_family, ← pi_each]
    refine congrArg Subgaussian.pi (funext fun l => ?_)
    rw [← lawD_eq, lawD_draw, Dist.pmf_true]; rfl
  have e' (ψ : Inputs → ℝ≥0∞) : mean (lawD (G := G) true drawLoose) ψ =
      mean (PMF.uniformOfFintype ((Fin 127 → Place → Fq) × (Fin 127 → Low → Common.Fq))) fun c =>
        mean (lawD (G := G) true (family fun _ : Low => draw (.wide 13 0))) fun w => ψ (c.1, c.2, w) := by
    unfold drawLoose
    rw [lawD_bind, Base.mean_bind, lawD_unif]
    refine Hop.mean_ext _ fun c => ?_
    rw [lawD_bind, Base.mean_bind]
    exact Hop.mean_ext _ fun w => by rw [lawD_pure, Base.mean_pure]
  simp only [e', e]
  simp only [prior, bind, pure, Base.mean_bind, Base.mean_pure]
end MoulinBlock.Engine.Redraw
